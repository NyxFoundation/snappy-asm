#![cfg(test)]
//! Run with `cargo test` for the model, with `cargo miri test` for undefined behavior, and
//! with `RUSTFLAGS='--cfg linked_step -C link-arg=...'` (resume_tests.py) for the native step.
#[path = "../../receive.rs"]
mod receive;
mod model;

use std::{alloc::{GlobalAlloc, Layout, System}, cell::Cell, future::Future, io, pin::{Pin, pin}, task::{Context, Poll}};
use futures::{AsyncRead, executor::block_on, task::noop_waker};
use receive::{Native, SLICE, receive_message, receive_scratch};

#[cfg(linked_step)]
unsafe extern "C" {
    fn prototype_receive_step(step: *mut receive::Step) -> u64;
    fn fold_only_receive_step(step: *mut receive::Step) -> u64;
    fn nyx_snappy_v1_receive_step(step: *mut receive::Step) -> u64;
    fn pieces_4096_receive_step(step: *mut receive::Step) -> u64;
}

fn steps() -> Vec<Native> {
    #[cfg(linked_step)]
    return vec![model::step, prototype_receive_step, fold_only_receive_step, nyx_snappy_v1_receive_step, pieces_4096_receive_step];
    #[cfg(not(linked_step))]
    vec![model::step]
}

/// The two adapters: an input buffer of its own, and the scratch buffer of the thread.
#[derive(Clone, Copy, PartialEq)]
enum Input { Own, Scratch }

async fn receive_by(input: Input, stream: &mut Stream<'_>, cap: usize, native: Native) -> io::Result<Vec<u8>> {
    match input {
        Input::Own => receive_message(stream, cap, native).await,
        Input::Scratch => receive_scratch(stream, cap, native, SLICE).await,
    }
}

fn ways() -> Vec<(Input, Native)> {
    steps().into_iter().flat_map(|native| [(Input::Own, native), (Input::Scratch, native)]).collect()
}

thread_local! { static LIVE: Cell<usize> = const { Cell::new(0) }; }

/// Counts the live heap bytes of this thread.
struct Counting;
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        LIVE.with(|live| live.set(live.get().wrapping_add(layout.size())));
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        LIVE.with(|live| live.set(live.get().wrapping_sub(layout.size())));
        unsafe { System.dealloc(at, layout) }
    }
}
#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// Bytes arrive `chunk` at a time. When `pending`, the stream waits once each time it has given
/// out what arrived, which need not be where a unit ends. It stops for good at `stall`.
struct Stream<'a> { data: &'a [u8], at: usize, chunk: usize, pending: bool, ready: bool, arrived: usize, stall: usize }

impl<'a> Stream<'a> {
    fn new(data: &'a [u8], chunk: usize, pending: bool) -> Self {
        Self { data, at: 0, chunk, pending, ready: false, arrived: 0, stall: usize::MAX }
    }
}

impl AsyncRead for Stream<'_> {
    fn poll_read(mut self: Pin<&mut Self>, cx: &mut Context<'_>, out: &mut [u8]) -> Poll<io::Result<usize>> {
        if self.at == self.stall { return Poll::Pending; }
        if self.arrived == 0 {
            if self.pending && !self.ready {
                self.ready = true;
                cx.waker().wake_by_ref();
                return Poll::Pending;
            }
            self.ready = false;
            self.arrived = self.chunk;
        }
        let count = out.len().min(self.arrived).min(self.data.len() - self.at).min(self.stall - self.at);
        self.arrived -= count;
        out[..count].copy_from_slice(&self.data[self.at..self.at + count]);
        self.at += count;
        Poll::Ready(Ok(count))
    }
}

fn varint(mut value: usize) -> Vec<u8> {
    let mut out = Vec::new();
    while value >= 128 { out.push(value as u8 | 128); value >>= 7; }
    out.push(value as u8);
    out
}

fn message(data: &[u8]) -> Vec<u8> {
    let mut out = varint(data.len());
    if data.is_empty() { out.extend(b"\xff\x06\0\0sNaPpY"); return out; }
    let mut encoder = snap::write::FrameEncoder::new(Vec::new());
    io::Write::write_all(&mut encoder, data).unwrap();
    out.extend(encoder.into_inner().unwrap());
    out
}

/// Half repetitive, half not, so both kinds of data frame occur.
fn sample(size: usize) -> Vec<u8> {
    let mut state = 0x9368_c753_a1u64;
    (0..size).map(|index| {
        state ^= state << 13; state ^= state >> 7; state ^= state << 17;
        if index % 131_072 < 65_536 { (index / 40) as u8 } else { state as u8 }
    }).collect()
}

fn sizes() -> &'static [usize] {
    if cfg!(miri) { &[0, 1, 92, 700, 66_000] } else { &[0, 1, 92, 700, 65_536, 65_537, 131_072, 300_000] }
}

#[test]
fn should_return_the_message_and_leave_the_next_when_reads_are_split_and_pending() {
    for &size in sizes() {
        let data = sample(size);
        let mut wire = message(&data);
        let end = wire.len();
        wire.extend(b"NEXT");
        for (input, native) in ways() {
            for (chunk, pending) in [(usize::MAX, false), (4096, true), (70_001, true), (if cfg!(miri) { 997 } else { 1 }, true)] {
                let mut stream = Stream::new(&wire, chunk, pending);
                assert_eq!(block_on(receive_by(input, &mut stream, 1 << 20, native)).unwrap(), data);
                assert_eq!(stream.at, end);
            }
        }
    }
}

#[test]
fn should_reject_when_the_stream_ends_early_or_a_byte_changes() {
    let data = sample(700);
    let wire = message(&data);
    for (input, native) in ways() {
        for cut in (0..wire.len()).step_by(if cfg!(miri) { 37 } else { 1 }) {
            assert!(block_on(receive_by(input, &mut Stream::new(&wire[..cut], 100, true), 1 << 20, native)).is_err());
            let mut bad = wire.clone();
            bad[cut] ^= 0x10;
            if let Ok(value) = block_on(receive_by(input, &mut Stream::new(&bad, 100, true), 1 << 20, native)) {
                assert_eq!(value, data, "a changed byte gave other data");
            }
        }
    }
}

#[test]
fn should_refuse_before_allocating_when_the_length_exceeds_the_cap() {
    let wire = message(&sample(700));
    for (input, native) in ways() {
        let mut stream = Stream::new(&wire, usize::MAX, false);
        assert!(block_on(receive_by(input, &mut stream, 699, native)).is_err());
        assert_eq!(stream.at, 2, "nothing after the length was read");
        for bytes in [&[0x80; 10][..], &[255, 255, 255, 255, 255, 255, 255, 255, 255, 2]] {
            assert!(block_on(receive_by(input, &mut Stream::new(bytes, 1, false), usize::MAX, native)).is_err());
        }
    }
}

/// The memory a peer can hold by stopping: one frame body as far as it arrived, at most
/// doubled, and the verified output, at most doubled.
#[test]
fn should_hold_only_what_arrived_when_the_peer_stalls_anywhere() {
    for (input, native) in ways() {
        let size = if cfg!(miri) { 66_000 } else { 300_000 };
        let wire = message(&sample(size));
        // The thread keeps its scratch buffer; it is not the peer's to hold.
        block_on(receive_by(input, &mut Stream::new(&wire, usize::MAX, false), 1 << 20, native)).unwrap();
        let stalls = (0..wire.len()).step_by(if cfg!(miri) { 4_001 } else { 101 });
        for (stall, pending) in stalls.flat_map(|stall| [(stall, false), (stall, true)]) {
            let chunk = if pending { 4096 } else { usize::MAX };
            let mut stream = Stream { stall, ..Stream::new(&wire, chunk, pending) };
            let waker = noop_waker();
            let before = LIVE.with(Cell::get);
            let mut future = Box::pin(receive_by(input, &mut stream, 1 << 20, native));
            // More polls than there are reads, so that the stream stands at `stall`.
            for _ in 0..if pending { stall + 2 } else { 1 } {
                assert!(pin!(future.as_mut()).poll(&mut Context::from_waker(&waker)).is_pending());
            }
            let held = LIVE.with(Cell::get) - before - size_of_val(&*future);
            let verified = verified_before(&wire, stall);
            let bound = match input {
                Input::Own => (2 * stall).clamp(8192, 76_490),
                Input::Scratch => match waiting(&wire, stall) {
                    0 => 0,
                    arrived => (2 * arrived).max(SLICE).max(if pending { largest_before(&wire, stall) } else { 0 }),
                },
            };
            assert!(held <= bound + (2 * verified).min(size), "{held} bytes held at {stall}, {verified} verified");
            drop(future);
            assert_eq!(LIVE.with(Cell::get), before, "cancelling leaked");
        }
    }
}

/// The output bytes of the frames that are complete within the first `end` bytes.
fn verified_before(wire: &[u8], end: usize) -> usize {
    let mut at = wire.iter().position(|byte| *byte < 128).unwrap() + 1;
    let mut total = 0;
    while at + 4 <= wire.len() {
        let size = usize::from(wire[at + 1]) | usize::from(wire[at + 2]) << 8 | usize::from(wire[at + 3]) << 16;
        if at + 4 + size > end { break; }
        total += match wire[at] {
            0 => snap::raw::decompress_len(&wire[at + 8..at + 4 + size]).unwrap(),
            1 => size - 4,
            _ => 0,
        };
        at += 4 + size;
    }
    total
}

/// The largest frame body that is complete within the first `end` bytes.
fn largest_before(wire: &[u8], end: usize) -> usize {
    let (mut at, mut largest) = (wire.iter().position(|byte| *byte < 128).unwrap() + 1, 0);
    while at + 4 <= wire.len() {
        let size = usize::from(wire[at + 1]) | usize::from(wire[at + 2]) << 8 | usize::from(wire[at + 3]) << 16;
        at += 4 + size;
        if at > end { break; }
        largest = largest.max(size);
    }
    largest
}

/// The bytes of the unit that `end` cuts.
fn waiting(wire: &[u8], end: usize) -> usize {
    let mut at = wire.iter().position(|byte| *byte < 128).unwrap() + 1;
    if end <= at { return 0; }
    loop {
        let size = usize::from(wire[at + 1]) | usize::from(wire[at + 2]) << 8 | usize::from(wire[at + 3]) << 16;
        for unit in [4, size] {
            if end < at + unit { return end - at; }
            at += unit;
        }
        if at >= wire.len() { return 0; }
    }
}

/// A reader that itself receives while it is polled finds the scratch buffer taken, and must
/// not see or change the bytes of the outer message.
#[test]
fn should_keep_messages_apart_when_a_read_receives_another() {
    struct Nested<'a> { inner: Stream<'a>, other: &'a [u8], expected: &'a [u8], native: Native }
    impl AsyncRead for Nested<'_> {
        fn poll_read(mut self: Pin<&mut Self>, cx: &mut Context<'_>, out: &mut [u8]) -> Poll<io::Result<usize>> {
            let mut stream = Stream::new(self.other, 97, true);
            let mut other = pin!(receive_scratch(&mut stream, 1 << 20, self.native, SLICE));
            // `block_on` refuses to run inside another one.
            let other = loop {
                if let Poll::Ready(done) = other.as_mut().poll(cx) { break done.unwrap(); }
            };
            assert_eq!(other, self.expected);
            Pin::new(&mut self.inner).poll_read(cx, out)
        }
    }
    let (data, expected) = (sample(5000), sample(300));
    let (wire, other) = (message(&data), message(&expected));
    for native in steps() {
        let mut stream = Nested { inner: Stream::new(&wire, 1000, true), other: &other, expected: &expected, native };
        assert_eq!(block_on(receive_scratch(&mut stream, 1 << 20, native, SLICE)).unwrap(), data);
    }
}

#[test]
fn should_be_send_while_waiting() {
    fn send<T: Send>(_: T) {}
    let mut stream = Stream::new(&[], 1, false);
    send(receive_message(&mut stream, 1, model::step));
    send(receive_scratch(&mut stream, 1, model::step, SLICE));
}
