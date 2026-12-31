//! Unproved ready-reader callback adapter, only linked into this experiment.
use std::{ffi::c_void, io, pin::Pin, task::{Context, Poll}};
use futures::{AsyncRead, io::Cursor};
use libssz::SszDecode;
use verity_p2p::beacon::{Chunk, Protocol, Response, Status};

pub struct Reader<'a> {
    pub cursor: Cursor<&'a [u8]>,
    pub fragment: usize,
}

impl AsyncRead for Reader<'_> {
    fn poll_read(mut self: Pin<&mut Self>, cx: &mut Context<'_>, out: &mut [u8]) -> Poll<io::Result<usize>> {
        let count = self.fragment.min(out.len());
        Pin::new(&mut self.cursor).poll_read(cx, &mut out[..count])
    }
}

struct State<'a> {
    reader: Reader<'a>,
    body: Vec<u8>,
    output: Vec<u8>,
    high_body: usize,
    high_output: usize,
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
    hardware: u32,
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

pub fn receive(bytes: &[u8], protocol: Protocol, fragment: usize, hardware: bool) -> io::Result<(Response, usize)> {
    let mut state = State { reader: Reader { cursor: Cursor::new(bytes), fragment },
        body: Vec::new(), output: Vec::new(), high_body: 0, high_output: 0 };
    let is_status = protocol == Protocol::Status;
    let mut message = Message { opaque: (&mut state as *mut State<'_>).cast(), read, extend,
        cap: if is_status { 92 } else { 10 * 1024 * 1024 }, produced: 0, digest: 0,
        context_bytes: if is_status { 0 } else { 4 }, hardware: hardware.into(), decoder: [0; 32] };
    if unsafe { prototype_message_receive(&mut message) } != 0 {
        return Err(io::Error::from(io::ErrorKind::InvalidData));
    }
    std::hint::black_box(&message.decoder);
    let consumed = state.reader.cursor.position() as usize;
    let response = if is_status {
        Response::Status(Status::from_ssz_bytes(&state.output).map_err(io::Error::other)?)
    } else {
        Response::Chunks(vec![Chunk { fork_digest: message.digest.to_le_bytes(), payload: state.output }])
    };
    Ok((response, consumed))
}
