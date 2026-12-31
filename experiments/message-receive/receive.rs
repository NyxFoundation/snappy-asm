//! Unproved adapter around the resumable receive step.
//!
//! Rust owns the stream, the buffers and the waiting. The native step only sees complete
//! units: it says how many bytes it needs next, this module awaits exactly those, and
//! calls it again. No pointer is held across an `await`.
use std::{io, pin::Pin, task::{Context, Poll}};
use futures::{AsyncRead, AsyncReadExt};

/// With `TRACE` set: cycles spent filling the input, growing the output and in the native
/// step, for frame bodies only, and the last addresses of the input and the output.
pub mod trace {
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
    pub static ON: AtomicBool = AtomicBool::new(false);
    pub static CELLS: [AtomicU64; 5] = [const { AtomicU64::new(0) }; 5];

    pub fn now() -> u64 {
        // SAFETY: RDTSC is part of baseline x86-64.
        if ON.load(Relaxed) { unsafe { std::arch::x86_64::_rdtsc() } } else { 0 }
    }

    pub fn body(times: [u64; 4], input: *const u8, output: *const u8) {
        if !ON.load(Relaxed) { return; }
        for i in 0..3 { CELLS[i].fetch_add(times[i + 1] - times[i], Relaxed); }
        CELLS[3].store(input as u64, Relaxed);
        CELLS[4].store(output as u64, Relaxed);
    }
}

/// The most input buffered at once before more has arrived.
const INPUT_STEP: usize = 8192;
/// The largest frame body: a masked CRC and Snappy's worst case for 65,536 bytes.
const MAX_BODY: usize = 76_490;

const DONE: u64 = 0;
const NEED_INPUT: u64 = 1;
const NEED_OUTPUT: u64 = 2;

/// `Step` of `resume.c`. The first eight words are all that lives between calls.
#[repr(C)]
pub struct Step {
    pub phase: u64,
    pub cap: u64,
    pub declared: u64,
    pub index: u64,
    pub produced: u64,
    pub total: u64,
    pub kind: u64,
    pub need: u64,
    pub input: *const u8,
    pub input_size: u64,
    pub output: *mut u8,
    pub capacity: u64,
    pub decoder: [u64; 32],
}
const _: () = assert!(size_of::<Step>() == 352 && std::mem::offset_of!(Step, input) == 64);

/// What the step must guarantee for the unsafe code here to be sound:
///
/// * it reads only `input[..input_size]` and its own state, and never reads
///   `output[produced..]` before writing it;
/// * it writes only `output[produced..capacity]` and its own state;
/// * unless it rejects, every byte of `output[..produced]`, for the new `produced`, has
///   been written, and `produced` has not decreased or passed `capacity`.
pub type Native = unsafe extern "C" fn(*mut Step) -> u64;

/// The state between calls. Plain numbers, so a waiting future is `Send`.
struct Carried([u64; 8]);

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

impl Carried {
    fn new(cap: usize) -> Self {
        Self([0, cap as u64, 0, 0, 0, 0, 0, 1])
    }

    fn need(&self) -> u64 {
        self.0[7]
    }

    /// One native call. `output.len()` is always the number of verified bytes.
    fn step(&mut self, native: Native, input: &[u8], output: &mut Vec<u8>) -> io::Result<u64> {
        let [phase, cap, declared, index, produced, total, kind, need] = self.0;
        debug_assert_eq!(produced, output.len() as u64);
        let mut step = Step {
            phase, cap, declared, index, produced, total, kind, need,
            input: input.as_ptr(), input_size: input.len() as u64,
            output: output.as_mut_ptr(), capacity: output.capacity() as u64, decoder: [0; 32],
        };
        // SAFETY: the pointers cover `input` and the whole allocation of `output`, both
        // borrowed for the call; `Native` states what the callee does with them.
        let status = unsafe { native(&mut step) };
        if status > NEED_OUTPUT {
            return Err(invalid("malformed Snappy message"));
        }
        let verified = step.produced as usize;
        if verified < output.len() || verified > output.capacity() {
            return Err(invalid("native receive broke its contract"));
        }
        // SAFETY: within the capacity, and by the contract every byte up to `verified`
        // has been written. Bytes the step may have written past it stay outside the
        // length, so neither an error nor a later step can expose them.
        unsafe { output.set_len(verified) };
        self.0 = [step.phase, cap, step.declared, step.index, step.produced, step.total, step.kind, step.need];
        Ok(status)
    }
}

/// Awaits `count` bytes at the front of `buffer`. It grows only when it is full, to twice
/// what has arrived or one `INPUT_STEP`, and clears new bytes once; later frames overwrite
/// them.
async fn fill<T: AsyncRead + Unpin>(io: &mut T, buffer: &mut Vec<u8>, count: usize) -> io::Result<()> {
    let mut done = 0;
    while done < count {
        if done == buffer.len() {
            let length = done.saturating_mul(2).max(INPUT_STEP).min(count);
            buffer.try_reserve_exact(length - done).map_err(io::Error::other)?;
            buffer.resize(length, 0);
        }
        let end = buffer.len().min(count);
        let read = io.read(&mut buffer[done..end]).await?;
        if read == 0 {
            return Err(io::ErrorKind::UnexpectedEof.into());
        }
        done += read;
    }
    Ok(())
}

/// Receives one message of at most `cap` bytes and leaves the stream right after it.
pub async fn receive_message<T: AsyncRead + Unpin>(io: &mut T, cap: usize, native: Native) -> io::Result<Vec<u8>> {
    let (mut state, mut input, mut output) = (Carried::new(cap), Vec::new(), Vec::new());
    loop {
        let count = state.need() as usize;
        if count == 0 || count > MAX_BODY {
            return Err(invalid("native receive broke its contract"));
        }
        let start = trace::now();
        fill(io, &mut input, count).await?;
        let filled = trace::now();
        let mut grown = filled;
        let mut status = state.step(native, &input[..count], &mut output)?;
        if status == NEED_OUTPUT {
            let total = state.need() as usize;
            if total <= output.capacity() || total > cap {
                return Err(invalid("native receive broke its contract"));
            }
            // Twice what is verified once this frame is, but never more than declared.
            let declared = state.0[2] as usize;
            let capacity = total.saturating_mul(2).min(declared.max(total));
            output.try_reserve_exact(capacity - output.len()).map_err(io::Error::other)?;
            grown = trace::now();
            status = state.step(native, &input[..count], &mut output)?;
        }
        if count > 64 { trace::body([start, filled, grown, trace::now()], input.as_ptr(), output.as_ptr()); }
        match status {
            DONE => return Ok(output),
            NEED_INPUT => {}
            _ => return Err(invalid("native receive broke its contract")),
        }
    }
}

thread_local! {
    /// Input bytes on their way to the native step. Taken and put back within one poll, so a
    /// waiting stream holds none of it; cleared when it first grows and never again.
    static SCRATCH: std::cell::Cell<Vec<u8>> = const { std::cell::Cell::new(Vec::new()) };
}

/// The most a scratch reader asks the stream for at once. From 2,112 bytes on, glibc copies
/// with `rep movsb` on Zen 3 and 4, which is up to thirty times slower when the target lies 1 to
/// 16 bytes after the source modulo 4096. The stream does the copy, so its source is not known.
pub const SLICE: usize = 2048;

/// `receive_message` without an input buffer of its own. What arrives within one poll goes
/// from the scratch buffer of the thread straight to the step. Only when the stream has to
/// wait in the middle of a unit are its bytes kept, exactly those that have arrived.
pub async fn receive_scratch<T: AsyncRead + Unpin>(io: &mut T, cap: usize, native: Native, slice: usize) -> io::Result<Vec<u8>> {
    let (mut state, mut held, mut output) = (Carried::new(cap), Held::default(), Vec::new());
    std::future::poll_fn(|cx| {
        let mut scratch = SCRATCH.take();
        let result = poll_units(io, cx, &mut state, &mut held, &mut output, &mut scratch, cap, native, slice);
        SCRATCH.set(scratch);
        result
    }).await?;
    Ok(output)
}

/// The bytes of a unit that had to wait: `filled` of them have arrived, and the rest of `bytes`
/// is cleared room, at most as much again or as much as an earlier unit needed.
#[derive(Default)]
struct Held { bytes: Vec<u8>, filled: usize }

impl Held {
    fn keep(&mut self, arrived: &[u8], count: usize) -> io::Result<()> {
        self.grow(arrived.len(), count)?;
        self.bytes[..arrived.len()].copy_from_slice(arrived);
        self.filled = arrived.len();
        Ok(())
    }

    fn room(&mut self, count: usize) -> io::Result<()> {
        if self.filled == self.bytes.len() { self.grow(self.filled, count) } else { Ok(()) }
    }

    /// Room for twice what has arrived, within the unit.
    fn grow(&mut self, arrived: usize, count: usize) -> io::Result<()> {
        let length = arrived.saturating_mul(2).max(SLICE).min(count);
        self.bytes.try_reserve_exact(length - self.bytes.len()).map_err(io::Error::other)?;
        self.bytes.resize(length, 0);
        Ok(())
    }
}

#[allow(clippy::too_many_arguments)]
fn poll_units<T: AsyncRead + Unpin>(
    io: &mut T, cx: &mut Context<'_>, state: &mut Carried, held: &mut Held, output: &mut Vec<u8>,
    scratch: &mut Vec<u8>, cap: usize, native: Native, slice: usize,
) -> Poll<io::Result<()>> {
    loop {
        let count = state.need() as usize;
        if count == 0 || count > MAX_BODY {
            return Poll::Ready(Err(invalid("native receive broke its contract")));
        }
        // Units are collected in the scratch buffer until one has to wait in its middle. From then
        // on `held` is used, and given back when the stream waits between two units.
        if held.bytes.is_empty() {
            if scratch.len() < count { scratch.resize(count, 0); }
            let mut done = 0;
            while done < count {
                match Pin::new(&mut *io).poll_read(cx, &mut scratch[done..count.min(done.saturating_add(slice))]) {
                    Poll::Ready(Ok(0)) => return Poll::Ready(Err(io::ErrorKind::UnexpectedEof.into())),
                    Poll::Ready(Ok(read)) => done += read,
                    Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                    Poll::Pending if done == 0 => return Poll::Pending,
                    Poll::Pending => {
                        held.keep(&scratch[..done], count)?;
                        return Poll::Pending;
                    }
                }
            }
        } else {
            while held.filled < count {
                held.room(count)?;
                let end = count.min(held.bytes.len()).min(held.filled.saturating_add(slice));
                match Pin::new(&mut *io).poll_read(cx, &mut held.bytes[held.filled..end]) {
                    Poll::Ready(Ok(0)) => return Poll::Ready(Err(io::ErrorKind::UnexpectedEof.into())),
                    Poll::Ready(Ok(read)) => held.filled += read,
                    Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                    Poll::Pending => {
                        if held.filled == 0 { *held = Held::default(); }
                        return Poll::Pending;
                    }
                }
            }
        }
        let input = if held.bytes.is_empty() { &scratch[..count] } else { &held.bytes[..count] };
        let status = advance(state, native, input, output, cap)?;
        held.filled = 0;
        if status == DONE { return Poll::Ready(Ok(())); }
    }
}

/// One unit of input, with room made for its output when the step asks for it.
fn advance(state: &mut Carried, native: Native, input: &[u8], output: &mut Vec<u8>, cap: usize) -> io::Result<u64> {
    let mut status = state.step(native, input, output)?;
    if status == NEED_OUTPUT {
        let total = state.need() as usize;
        if total <= output.capacity() || total > cap {
            return Err(invalid("native receive broke its contract"));
        }
        let declared = state.0[2] as usize;
        let capacity = total.saturating_mul(2).min(declared.max(total));
        output.try_reserve_exact(capacity - output.len()).map_err(io::Error::other)?;
        status = state.step(native, input, output)?;
    }
    match status {
        DONE | NEED_INPUT => Ok(status),
        _ => Err(invalid("native receive broke its contract")),
    }
}
