//! Unproved ready-reader callback adapter, only linked into this experiment.
pub mod receive;
use std::{ffi::c_void, io, pin::Pin, task::{Context, Poll}};
use futures::{AsyncRead, io::Cursor};
use libssz::SszDecode;
use verity_p2p::beacon::{Chunk, MetaData, Protocol, Response, Status};

pub struct Reader<'a> {
    pub cursor: Cursor<&'a [u8]>,
    pub fragment: usize,
    /// Bytes arrive `fragment` at a time, and the stream waits once when it has given out what
    /// arrived. How the receiver splits its reads does not change how often it waits.
    pub waits: bool,
    pub waited: bool,
    pub arrived: usize,
}

impl AsyncRead for Reader<'_> {
    fn poll_read(mut self: Pin<&mut Self>, cx: &mut Context<'_>, out: &mut [u8]) -> Poll<io::Result<usize>> {
        if self.waits && self.arrived == 0 {
            self.waited = !self.waited;
            if self.waited { cx.waker().wake_by_ref(); return Poll::Pending; }
            self.arrived = self.fragment;
        }
        let limit = if self.waits { self.arrived } else { self.fragment };
        let count = limit.min(out.len());
        let read = Pin::new(&mut self.cursor).poll_read(cx, &mut out[..count]);
        if let Poll::Ready(Ok(read)) = read { self.arrived = self.arrived.saturating_sub(read); }
        read
    }
}

/// The enumerations of `message.c`.
#[derive(Clone, Copy)]
pub enum Crc { Table, Parallel, Fold4, Fold8, FoldCopy, FoldWide }

#[derive(Clone, Copy)]
pub enum Decode { Vector, Merged, Shuffled }

/// `lean` buffers are not cleared again before each frame is written over them.
#[derive(Clone, Copy)]
pub struct Native { pub crc: Crc, pub decode: Decode, pub lean: bool }

struct State<'a> {
    reader: Reader<'a>,
    body: Vec<u8>,
    output: Vec<u8>,
    high_body: usize,
    high_output: usize,
    /// Bytes handed out by `extend_lean` that the native side has not yet accepted.
    pending: usize,
}

#[repr(C)]
struct Message {
    opaque: *mut c_void,
    read: unsafe extern "C" fn(*mut c_void, usize) -> *const u8,
    extend: unsafe extern "C" fn(*mut c_void, usize, usize) -> *mut u8,
    cap: usize,
    produced: usize,
    digest: u32,
    context_bytes: u32,
    crc: u32,
    decode: u32,
    decoder: [u64; 32],
}
const _: () = assert!(std::mem::size_of::<Message>() == 312);
const _: () = assert!(std::mem::offset_of!(Message, decoder) == 56);

unsafe extern "C" { fn prototype_message_receive(message: *mut Message) -> u64; }

unsafe extern "C" fn read(opaque: *mut c_void, count: usize) -> *const u8 {
    let state = unsafe { &mut *opaque.cast::<State<'_>>() };
    if count > 76_490 { return std::ptr::null(); }
    state.body.truncate(count);
    let mut done = 0;
    let waker = futures::task::noop_waker();
    let mut cx = Context::from_waker(&waker);
    while done < count {
        let end = count.min(done + 8192);
        if end > state.body.capacity() {
            let capacity = state.body.capacity().saturating_mul(2).max(end).min(count);
            if state.body.try_reserve_exact(capacity - state.body.len()).is_err() { return std::ptr::null(); }
        }
        if end > state.body.len() { state.body.resize(end, 0); }
        match Pin::new(&mut state.reader).poll_read(&mut cx, &mut state.body[done..end]) {
            Poll::Ready(Ok(n)) if n != 0 => done += n,
            _ => return std::ptr::null(),
        }
    }
    state.high_body = state.high_body.max(state.body.capacity());
    state.body.as_ptr()
}

/// `read` without clearing: `body` only grows, and stays initialized from then on.
unsafe extern "C" fn read_lean(opaque: *mut c_void, count: usize) -> *const u8 {
    let state = unsafe { &mut *opaque.cast::<State<'_>>() };
    if count > 76_490 { return std::ptr::null(); }
    let waker = futures::task::noop_waker();
    let mut cx = Context::from_waker(&waker);
    let mut done = 0;
    while done < count {
        let end = count.min(done + 8192);
        if end > state.body.len() {
            if end > state.body.capacity() {
                let capacity = state.body.capacity().saturating_mul(2).max(end).min(count);
                if state.body.try_reserve_exact(capacity - state.body.len()).is_err() { return std::ptr::null(); }
            }
            state.body.resize(end, 0);
        }
        match Pin::new(&mut state.reader).poll_read(&mut cx, &mut state.body[done..end]) {
            Poll::Ready(Ok(n)) if n != 0 => done += n,
            _ => return std::ptr::null(),
        }
    }
    state.body.as_ptr()
}

/// `extend` without clearing. The length covers the frame only when the next one, or the
/// end, shows that the native side accepted it and so wrote every byte of it.
unsafe extern "C" fn extend_lean(opaque: *mut c_void, count: usize, declared: usize) -> *mut u8 {
    let state = unsafe { &mut *opaque.cast::<State<'_>>() };
    unsafe { state.output.set_len(state.output.len() + state.pending) };
    state.pending = 0;
    let start = state.output.len();
    if start > declared || count > declared - start { return std::ptr::null_mut(); }
    let end = start + count;
    if end > state.output.capacity() {
        let capacity = state.output.capacity().saturating_mul(2).max(end).min(declared);
        if state.output.try_reserve_exact(capacity - start).is_err() { return std::ptr::null_mut(); }
    }
    state.pending = count;
    unsafe { state.output.as_mut_ptr().add(start) }
}

unsafe extern "C" fn extend(opaque: *mut c_void, count: usize, declared: usize) -> *mut u8 {
    let state = unsafe { &mut *opaque.cast::<State<'_>>() };
    let start = state.output.len();
    if start > declared || count > declared - start { return std::ptr::null_mut(); }
    let end = start + count;
    if end > state.output.capacity() {
        let capacity = state.output.capacity().saturating_mul(2).max(end).min(declared);
        if state.output.try_reserve_exact(capacity - start).is_err() { return std::ptr::null_mut(); }
    }
    state.output.resize(end, 0);
    state.high_output = state.high_output.max(state.output.capacity());
    unsafe { state.output.as_mut_ptr().add(start) }
}

/// The payload cap and the number of context bytes of one response chunk.
fn shape(protocol: Protocol) -> (usize, usize) {
    match protocol {
        Protocol::Status => (92, 0),
        Protocol::Ping => (8, 0),
        Protocol::MetaDataV4 => (24, 0),
        _ => (10 * 1024 * 1024, 4),
    }
}

unsafe extern "C" {
    pub fn prototype_receive_step(step: *mut receive::Step) -> u64;
    pub fn proved_crc_receive_step(step: *mut receive::Step) -> u64;
    pub fn fast_decode_receive_step(step: *mut receive::Step) -> u64;
    pub fn pieces_2048_receive_step(step: *mut receive::Step) -> u64;
    pub fn pieces_4096_receive_step(step: *mut receive::Step) -> u64;
    pub fn pieces_8192_receive_step(step: *mut receive::Step) -> u64;
    pub fn tail_crc_receive_step(step: *mut receive::Step) -> u64;
    pub fn bench_receive_step(step: *mut receive::Step) -> u64;
    pub fn fold_only_receive_step(step: *mut receive::Step) -> u64;
    pub fn short_tail_receive_step(step: *mut receive::Step) -> u64;
}
pub use receive::Native as Step;

/// As `scratch`, selects the released crate, whatever the step is.
pub const CRATE: usize = usize::MAX - 1;
static CPU: std::sync::LazyLock<Option<snappy_asm::Clmul>> = std::sync::LazyLock::new(snappy_asm::Clmul::detect);

async fn one_message<T: AsyncRead + Unpin>(io: &mut T, cap: usize, step: Step, scratch: usize) -> io::Result<Vec<u8>> {
    if scratch == CRATE { return CPU.unwrap().receive_message(io, cap).await; }
    if scratch != 0 { receive::receive_scratch(io, cap, step, scratch).await } else { receive::receive_message(io, cap, step).await }
}

/// Verity's own response reader with only its framed-payload reader replaced: the same
/// reads of the code and context, and for chunks the same loop to the end of the stream.
pub async fn resumable<T: AsyncRead + Unpin>(io: &mut T, protocol: Protocol, step: Step, scratch: usize) -> io::Result<Response> {
    use futures::AsyncReadExt;
    let (cap, context) = shape(protocol);
    let failed = || io::Error::other("the experiment reads successful responses only");
    if context == 0 {
        let mut code = [0; 1];
        io.read_exact(&mut code).await?;
        if code[0] != 0 { return Err(failed()); }
        let payload = one_message(io, cap, step, scratch).await?;
        return response(protocol, [0; 4], payload);
    }
    let mut chunks = Vec::new();
    loop {
        let mut code = [0; 1];
        if io.read(&mut code).await? == 0 { return Ok(Response::Chunks(chunks)); }
        if code[0] != 0 { return Err(failed()); }
        let mut fork_digest = [0; 4];
        io.read_exact(&mut fork_digest).await?;
        let payload = one_message(io, cap, step, scratch).await?;
        chunks.push(Chunk { fork_digest, payload });
    }
}

/// Builds what the public codec returns for this protocol.
fn response(protocol: Protocol, digest: [u8; 4], mut payload: Vec<u8>) -> io::Result<Response> {
    Ok(match protocol {
        Protocol::Status => Response::Status(Status::from_ssz_bytes(&payload).map_err(io::Error::other)?),
        Protocol::Ping => Response::Pong(u64::from_ssz_bytes(&payload).map_err(io::Error::other)?),
        Protocol::MetaDataV4 => {
            if payload.len() != 24 { return Err(io::Error::other("metadata of the wrong length")); }
            payload.insert(16, 0);
            Response::MetaData(MetaData::from_ssz_bytes(&payload).map_err(io::Error::other)?)
        }
        _ => Response::Chunks(vec![Chunk { fork_digest: digest, payload }]),
    })
}

/// The codec reads once more after a chunk, to find the end of the stream.
pub fn end_probe(bytes: &[u8], consumed: usize, protocol: Protocol) {
    if shape(protocol).1 == 0 { return; }
    let mut reader = Reader { cursor: Cursor::new(&bytes[consumed..]), fragment: 1, waits: false, waited: false, arrived: 0 };
    let waker = futures::task::noop_waker();
    let result = Pin::new(&mut reader).poll_read(&mut Context::from_waker(&waker), &mut [0]);
    assert!(matches!(std::hint::black_box(result), Poll::Ready(Ok(0))));
}

#[target_feature(enable = "sse4.2")]
fn serial_crc(data: &[u8]) -> u32 {
    use core::arch::x86_64::{_mm_crc32_u8, _mm_crc32_u64};
    let (words, tail) = data.as_chunks::<8>();
    let state = words.iter().fold(0xffff_ffff, |crc, word| _mm_crc32_u64(crc, u64::from_le_bytes(*word)));
    let state = !tail.iter().fold(state as u32, |crc, byte| _mm_crc32_u8(crc, *byte));
    state.rotate_right(15).wrapping_add(0xa282_ead8)
}

/// Reference point without native code: the prototype's single pass, over `snap`'s block
/// decoder and the one-chain CRC `snap` uses. It separates the gain of not buffering the
/// frames twice from the gain of the native entry.
pub fn one_pass(bytes: &[u8], protocol: Protocol, fragment: usize) -> io::Result<(Response, usize)> {
    let invalid = || io::Error::from(io::ErrorKind::InvalidData);
    let mut state = State { reader: Reader { cursor: Cursor::new(bytes), fragment, waits: false, waited: false, arrived: 0 },
        body: Vec::new(), output: Vec::new(), high_body: 0, high_output: 0, pending: 0 };
    let opaque = (&raw mut state).cast::<c_void>();
    let take = |count: usize| -> io::Result<&[u8]> {
        let data = unsafe { read(opaque, count) };
        if data.is_null() { Err(invalid()) } else { Ok(unsafe { std::slice::from_raw_parts(data, count) }) }
    };
    let (cap, context) = shape(protocol);
    let prefix = take(1 + context)?;
    if prefix[0] != 0 { return Err(invalid()); }
    let digest = if context == 4 { [prefix[1], prefix[2], prefix[3], prefix[4]] } else { [0; 4] };
    let mut declared = 0u64;
    for index in 0..10 {
        let byte = take(1)?[0];
        if index == 9 && byte > 1 { return Err(invalid()); }
        declared |= u64::from(byte & 127) << (7 * index);
        if byte < 128 { break; }
        if index == 9 { return Err(invalid()); }
    }
    if declared > cap as u64 { return Err(invalid()); }
    let declared = declared as usize;
    let (mut produced, mut total, mut first) = (0, 0, true);
    while first || produced < declared {
        let header = take(4)?;
        let (kind, size) = (header[0], usize::from(header[1]) | usize::from(header[2]) << 8 | usize::from(header[3]) << 16);
        total += 4 + size;
        if (first && kind != 255) || size > 76_490 || total > declared + declared / 6 + 1024 { return Err(invalid()); }
        if (2..128).contains(&kind) { return Err(invalid()); }
        let body = take(size)?;
        first = false;
        if kind == 255 && body != b"sNaPpY" { return Err(invalid()); }
        if kind > 1 { continue; }
        let (expected, input) = body.split_first_chunk::<4>().ok_or_else(invalid)?;
        let count = if kind == 0 { snap::raw::decompress_len(input).map_err(|_| invalid())? } else { input.len() };
        if count > 65_536 || count > declared - produced { return Err(invalid()); }
        let target = unsafe { extend(opaque, count, declared) };
        if target.is_null() { return Err(invalid()); }
        let target = unsafe { std::slice::from_raw_parts_mut(target, count) };
        if kind == 0 {
            snap::raw::Decoder::new().decompress(input, target).map_err(|_| invalid())?;
        } else { target.copy_from_slice(input); }
        if unsafe { serial_crc(target) } != u32::from_le_bytes(*expected) { return Err(invalid()); }
        produced += count;
    }
    let consumed = state.reader.cursor.position() as usize;
    Ok((response(protocol, digest, state.output)?, consumed))
}

pub fn receive(bytes: &[u8], protocol: Protocol, fragment: usize, native: Native) -> io::Result<(Response, usize)> {
    let mut state = State { reader: Reader { cursor: Cursor::new(bytes), fragment, waits: false, waited: false, arrived: 0 },
        body: Vec::new(), output: Vec::new(), high_body: 0, high_output: 0, pending: 0 };
    let (cap, context) = shape(protocol);
    let mut message = Message { opaque: (&raw mut state).cast(),
        read: if native.lean { read_lean } else { read }, extend: if native.lean { extend_lean } else { extend },
        cap, produced: 0, digest: 0, context_bytes: context as u32,
        crc: native.crc as u32, decode: native.decode as u32, decoder: [0; 32] };
    if unsafe { prototype_message_receive(&mut message) } != 0 {
        return Err(io::Error::from(io::ErrorKind::InvalidData));
    }
    std::hint::black_box(&message.decoder);
    unsafe { state.output.set_len(state.output.len() + state.pending) };
    let consumed = state.reader.cursor.position() as usize;
    Ok((response(protocol, message.digest.to_le_bytes(), state.output)?, consumed))
}
