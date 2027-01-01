#![allow(unsafe_code)]
//! `receive_message` over streams that split, wait, stop, end and lie.

use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
    future::Future,
    io,
    pin::{Pin, pin},
    task::{Context, Poll},
};

use futures::{AsyncRead, executor::block_on, task::noop_waker};
use snappy_asm::Clmul;

fn cpu() -> Clmul {
    Clmul::detect().expect("the tests need a CPU with PCLMULQDQ")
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
struct Stream<'a> {
    data: &'a [u8],
    at: usize,
    chunk: usize,
    pending: bool,
    ready: bool,
    arrived: usize,
    stall: usize,
}

impl<'a> Stream<'a> {
    fn new(data: &'a [u8], chunk: usize, pending: bool) -> Self {
        Self {
            data,
            at: 0,
            chunk,
            pending,
            ready: false,
            arrived: 0,
            stall: usize::MAX,
        }
    }
}

impl AsyncRead for Stream<'_> {
    fn poll_read(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        out: &mut [u8],
    ) -> Poll<io::Result<usize>> {
        if self.at == self.stall {
            return Poll::Pending;
        }
        if self.arrived == 0 {
            if self.pending && !self.ready {
                self.ready = true;
                cx.waker().wake_by_ref();
                return Poll::Pending;
            }
            self.ready = false;
            self.arrived = self.chunk;
        }
        let count = out
            .len()
            .min(self.arrived)
            .min(self.data.len() - self.at)
            .min(self.stall - self.at);
        self.arrived -= count;
        out[..count].copy_from_slice(&self.data[self.at..self.at + count]);
        self.at += count;
        Poll::Ready(Ok(count))
    }
}

fn varint(mut value: usize) -> Vec<u8> {
    let mut out = Vec::new();
    while value >= 128 {
        out.push(value as u8 | 128);
        value >>= 7;
    }
    out.push(value as u8);
    out
}

fn message(data: &[u8]) -> Vec<u8> {
    let mut out = varint(data.len());
    if data.is_empty() {
        out.extend(b"\xff\x06\0\0sNaPpY");
        return out;
    }
    let mut encoder = snap::write::FrameEncoder::new(Vec::new());
    io::Write::write_all(&mut encoder, data).unwrap();
    out.extend(encoder.into_inner().unwrap());
    out
}

/// Half repetitive, half not, so both kinds of data frame occur.
fn sample(size: usize) -> Vec<u8> {
    let mut state = 0x93_68c7_53a1_u64;
    (0..size)
        .map(|index| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            if index % 131_072 < 65_536 {
                (index / 40) as u8
            } else {
                state as u8
            }
        })
        .collect()
}

fn sizes() -> &'static [usize] {
    &[0, 1, 92, 700, 65_536, 65_537, 131_072, 300_000]
}

#[test]
fn should_return_the_message_and_leave_the_next_when_reads_are_split_and_pending() {
    for &size in sizes() {
        let data = sample(size);
        let mut wire = message(&data);
        let end = wire.len();
        wire.extend(b"NEXT");
        for (chunk, pending) in [(usize::MAX, false), (4096, true), (70_001, true), (1, true)] {
            let mut stream = Stream::new(&wire, chunk, pending);
            assert_eq!(
                block_on(cpu().receive_message(&mut stream, 1 << 20)).unwrap(),
                data
            );
            assert_eq!(stream.at, end);
        }
    }
}

#[test]
fn should_reject_when_the_stream_ends_early_or_a_byte_changes() {
    let data = sample(700);
    let wire = message(&data);
    for cut in 0..wire.len() {
        let mut stream = Stream::new(&wire[..cut], 100, true);
        let error = block_on(cpu().receive_message(&mut stream, 1 << 20)).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::UnexpectedEof);
        let mut bad = wire.clone();
        bad[cut] ^= 0x10;
        if let Ok(value) =
            block_on(cpu().receive_message(&mut Stream::new(&bad, 100, true), 1 << 20))
        {
            assert_eq!(value, data, "a changed byte gave other data");
        }
    }
}

#[test]
fn should_refuse_before_allocating_when_the_length_exceeds_the_cap() {
    let wire = message(&sample(700));
    let mut stream = Stream::new(&wire, usize::MAX, false);
    let error = block_on(cpu().receive_message(&mut stream, 699)).unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    assert_eq!(stream.at, 2, "nothing after the length was read");
    // Ten bytes are the most a length has, and 2^63 is more than any `Vec` holds.
    for bytes in [
        &[0x80; 10][..],
        &[255, 255, 255, 255, 255, 255, 255, 255, 255, 2],
        &[255, 255, 255, 255, 255, 255, 255, 255, 255, 1],
    ] {
        let error = block_on(cpu().receive_message(&mut Stream::new(bytes, 1, false), usize::MAX))
            .unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    }
}

/// The memory a peer can hold by stopping: what arrived of one unit, at most doubled, or what
/// an earlier one took, and the verified output, at most doubled.
#[test]
fn should_hold_only_what_arrived_when_the_peer_stalls_anywhere() {
    let size = 300_000;
    let wire = message(&sample(size));
    // The thread keeps its shared buffer; it is not the peer's to hold.
    block_on(cpu().receive_message(&mut Stream::new(&wire, usize::MAX, false), 1 << 20)).unwrap();
    let stalls = (0..wire.len()).step_by(101);
    for (stall, pending) in stalls.flat_map(|stall| [(stall, false), (stall, true)]) {
        let chunk = if pending { 4096 } else { usize::MAX };
        let mut stream = Stream {
            stall,
            ..Stream::new(&wire, chunk, pending)
        };
        let waker = noop_waker();
        let before = LIVE.with(Cell::get);
        let mut future = Box::pin(cpu().receive_message(&mut stream, 1 << 20));
        // More polls than there are reads, so that the stream stands at `stall`.
        for _ in 0..if pending { stall + 2 } else { 1 } {
            assert!(
                pin!(future.as_mut())
                    .poll(&mut Context::from_waker(&waker))
                    .is_pending()
            );
        }
        let held = LIVE.with(Cell::get) - before - size_of_val(&*future);
        let verified = verified_before(&wire, stall);
        let bound = match waiting(&wire, stall) {
            0 => 0,
            arrived => (2 * arrived).max(2048).max(if pending {
                largest_before(&wire, stall)
            } else {
                0
            }),
        };
        assert!(
            held <= bound + (2 * verified).min(size),
            "{held} bytes held at {stall}, {verified} verified"
        );
        drop(future);
        assert_eq!(LIVE.with(Cell::get), before, "cancelling leaked");
    }
}

/// Between two units nothing is held, also when the unit before had to wait.
#[test]
fn should_hold_nothing_when_the_peer_stalls_between_two_frames() {
    let skipped = [&[0xfe, 0x88, 0x13, 0][..], &[0; 5000]].concat();
    let mut wire = varint(70_000);
    wire.extend(b"\xff\x06\0\0sNaPpY");
    wire.extend(&skipped);
    let first = wire.len();
    wire.extend(&skipped);
    let second = wire.len();
    wire.push(0);
    // The thread keeps its shared buffer, which this makes as large as a unit here needs.
    block_on(cpu().receive_message(&mut &message(&sample(131_072))[..], 1 << 20)).unwrap();
    for stall in [first, second] {
        let mut stream = Stream {
            stall,
            ..Stream::new(&wire, 1000, true)
        };
        let waker = noop_waker();
        let before = LIVE.with(Cell::get);
        let mut future = Box::pin(cpu().receive_message(&mut stream, 1 << 20));
        for _ in 0..30 {
            let poll = pin!(future.as_mut()).poll(&mut Context::from_waker(&waker));
            assert!(poll.is_pending());
        }
        let held = LIVE.with(Cell::get) - before - size_of_val(&*future);
        assert_eq!(held, 0, "at {stall}");
        drop(future);
        assert_eq!(stream.at, stall);
    }
}

/// A stream that claims more than it was asked for is refused, whichever buffer it read into.
#[test]
fn should_refuse_when_a_stream_claims_more_than_it_was_asked_for() {
    /// Gives `honest` bytes of `inner`, waits once, and then claims one byte too many.
    struct Boasting<'a> {
        inner: &'a [u8],
        honest: usize,
        waited: bool,
    }
    impl AsyncRead for Boasting<'_> {
        fn poll_read(
            mut self: Pin<&mut Self>,
            cx: &mut Context<'_>,
            out: &mut [u8],
        ) -> Poll<io::Result<usize>> {
            let count = out.len().min(self.honest);
            if count != 0 {
                let (given, left) = self.inner.split_at(count);
                out[..count].copy_from_slice(given);
                self.inner = left;
                self.honest -= count;
                return Poll::Ready(Ok(count));
            }
            if !std::mem::replace(&mut self.waited, true) {
                cx.waker().wake_by_ref();
                return Poll::Pending;
            }
            Poll::Ready(Ok(out.len() + 1))
        }
    }
    let wire = message(&sample(300));
    for honest in 0..wire.len() {
        for waited in [false, true] {
            let mut stream = Boasting {
                inner: &wire,
                honest,
                waited,
            };
            let error = block_on(cpu().receive_message(&mut stream, 300)).unwrap_err();
            assert_eq!(error.kind(), io::ErrorKind::Other, "after {honest}");
        }
    }
}

/// The output bytes of the frames that are complete within the first `end` bytes.
fn verified_before(wire: &[u8], end: usize) -> usize {
    let mut at = wire.iter().position(|byte| *byte < 128).unwrap() + 1;
    let mut total = 0;
    while at + 4 <= wire.len() {
        let size = usize::from(wire[at + 1])
            | usize::from(wire[at + 2]) << 8
            | usize::from(wire[at + 3]) << 16;
        if at + 4 + size > end {
            break;
        }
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
        let size = usize::from(wire[at + 1])
            | usize::from(wire[at + 2]) << 8
            | usize::from(wire[at + 3]) << 16;
        at += 4 + size;
        if at > end {
            break;
        }
        largest = largest.max(size);
    }
    largest
}

/// The bytes of the unit that `end` cuts.
fn waiting(wire: &[u8], end: usize) -> usize {
    let mut at = wire.iter().position(|byte| *byte < 128).unwrap() + 1;
    if end <= at {
        return 0;
    }
    loop {
        let size = usize::from(wire[at + 1])
            | usize::from(wire[at + 2]) << 8
            | usize::from(wire[at + 3]) << 16;
        for unit in [4, size] {
            if end < at + unit {
                return end - at;
            }
            at += unit;
        }
        if at >= wire.len() {
            return 0;
        }
    }
}

/// A reader that itself receives while it is polled finds the scratch buffer taken, and must
/// not see or change the bytes of the outer message.
#[test]
fn should_keep_messages_apart_when_a_read_receives_another() {
    struct Nested<'a> {
        inner: Stream<'a>,
        other: &'a [u8],
        expected: &'a [u8],
    }
    impl AsyncRead for Nested<'_> {
        fn poll_read(
            mut self: Pin<&mut Self>,
            cx: &mut Context<'_>,
            out: &mut [u8],
        ) -> Poll<io::Result<usize>> {
            let mut stream = Stream::new(self.other, 97, true);
            let mut other = pin!(cpu().receive_message(&mut stream, 1 << 20));
            // `block_on` refuses to run inside another one.
            let other = loop {
                if let Poll::Ready(done) = other.as_mut().poll(cx) {
                    break done.unwrap();
                }
            };
            assert_eq!(other, self.expected);
            Pin::new(&mut self.inner).poll_read(cx, out)
        }
    }
    let (data, expected) = (sample(5000), sample(300));
    let (wire, other) = (message(&data), message(&expected));
    let mut stream = Nested {
        inner: Stream::new(&wire, 1000, true),
        other: &other,
        expected: &expected,
    };
    assert_eq!(
        block_on(cpu().receive_message(&mut stream, 1 << 20)).unwrap(),
        data
    );
}

#[test]
fn should_be_send_while_waiting() {
    fn send<T: Send>(_: T) {}
    let mut stream = Stream::new(&[], 1, false);
    send(cpu().receive_message(&mut stream, 1));
}

/// Errors of the stream pass through, and the message can be refused for what it says.
#[test]
fn should_refuse_each_rule_when_it_is_broken() {
    let frame = |kind: u8, body: &[u8]| {
        let mut out = vec![kind];
        out.extend(&(body.len() as u32).to_le_bytes()[..3]);
        out.extend(body);
        out
    };
    let identifier = frame(0xff, b"sNaPpY");
    let data = |bytes: &[u8]| {
        let mut body = snappy_asm::masked_crc32c(bytes)
            .unwrap()
            .to_le_bytes()
            .to_vec();
        body.extend(bytes);
        frame(1, &body)
    };
    let wire =
        |declared: usize, frames: &[&[u8]]| [&varint(declared), &frames.concat()[..]].concat();
    let accepted = [
        wire(3, &[&identifier, &data(b"abc")]),
        wire(
            3,
            &[
                &identifier,
                &data(b""),
                &identifier,
                &frame(0x80, b"skip"),
                &frame(0xfe, b""),
                &data(b"abc"),
            ],
        ),
    ];
    for bytes in &accepted {
        assert_eq!(
            block_on(cpu().receive_message(&mut &bytes[..], 3)).unwrap(),
            b"abc"
        );
    }
    let long = vec![0; 76_491];
    let refused = [
        wire(3, &[&data(b"abc")]),
        wire(3, &[&frame(0xff, b"sNaPpX"), &data(b"abc")]),
        wire(3, &[&frame(0xff, b"sNaPpYY"), &data(b"abc")]),
        wire(3, &[&identifier, &frame(2, b"abc"), &data(b"abc")]),
        wire(3, &[&identifier, &frame(1, b"abc")]),
        wire(3, &[&identifier, &data(b"abcd")]),
        wire(3, &[&identifier, &frame(0x80, &[0; 1100]), &data(b"abc")]),
        wire(1 << 20, &[&identifier, &frame(0x80, &long)]),
        wire(1 << 20, &[&identifier, &data(&long[..65_537])]),
    ];
    for (at, bytes) in refused.iter().enumerate() {
        let error = block_on(cpu().receive_message(&mut &bytes[..], 1 << 20)).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::InvalidData, "message {at}");
    }
}

/// The length is known before a byte of a frame is read, and a caller may go another way then.
#[test]
fn should_show_the_length_before_any_frame_when_asked() {
    // The thread keeps its shared buffer; it does not belong to a message.
    block_on(cpu().receive_message(&mut &message(b"x")[..], 1)).unwrap();
    for size in [0, 1, 300, 70_000] {
        let data = sample(size);
        let wire = message(&data);
        let prefix = varint(size).len();
        for (chunk, pending) in [(usize::MAX, false), (1, true)] {
            let mut stream = Stream::new(&wire, chunk, pending);
            let before = LIVE.with(Cell::get);
            let incoming = block_on(cpu().receive_length(&mut stream, size)).unwrap();
            assert_eq!(incoming.length(), size);
            assert_eq!(stream.at, prefix, "nothing after the length was read");
            assert_eq!(
                LIVE.with(Cell::get),
                before,
                "a declared length allocates nothing"
            );
            assert_eq!(
                block_on(incoming.receive(&mut stream, wire.len() - prefix)).unwrap(),
                data
            );
            assert_eq!(stream.at, wire.len());
        }
    }
    let mut stream = Stream::new(&[0x80, 1], usize::MAX, false);
    let error = block_on(cpu().receive_length(&mut stream, 127))
        .err()
        .unwrap();
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
}

/// The caller's limit for all frames together, at it and one below, with and without a frame
/// that is skipped.
#[test]
fn should_refuse_at_the_header_when_the_frames_exceed_the_limit_of_the_caller() {
    for size in [1, 300, 65_536, 70_000] {
        let data = sample(size);
        let wire = message(&data);
        let prefix = varint(size).len();
        let specified = 32 + size + size / 6;
        let skipped = (specified - (wire.len() - prefix)).min(60_000);
        let mut padding = vec![0xfe];
        padding.extend(&(skipped as u32 - 4).to_le_bytes()[..3]);
        padding.resize(skipped, 0);
        let padded = [&wire[..prefix + 10], &padding, &wire[prefix + 10..]].concat();
        for wire in [wire, padded] {
            let frames = wire.len() - prefix;
            assert!(frames <= specified);
            let receive = |limit| {
                let mut stream = Stream::new(&wire, 1000, true);
                let incoming = block_on(cpu().receive_length(&mut stream, size)).unwrap();
                let received = block_on(incoming.receive(&mut stream, limit));
                (received, stream.at)
            };
            for limit in [frames, specified, usize::MAX] {
                let (received, at) = receive(limit);
                assert_eq!((received.unwrap(), at), (data.clone(), wire.len()));
            }
            // The last frame goes over the limit, and only its header has been read.
            let (refused, at) = receive(frames - 1);
            assert_eq!(refused.unwrap_err().kind(), io::ErrorKind::InvalidData);
            let (mut last, mut next) = (prefix, prefix);
            while next < wire.len() {
                last = next;
                next += 4
                    + usize::from(wire[next + 1])
                    + (usize::from(wire[next + 2]) << 8)
                    + (usize::from(wire[next + 3]) << 16);
            }
            assert_eq!(at, last + 4);
        }
    }
}

/// The reader without the step accepts the same messages and stops at the same byte.
#[test]
fn should_agree_with_the_frame_reader_when_any_byte_changes() {
    let wire = message(&sample(300));
    let prefix = varint(300).len();
    let limits = snappy_asm::FrameLimits {
        max_output: 300,
        max_compressed: 300 + 300 / 6 + 1024,
    };
    let padded = [&wire[prefix..], b"NEXT"].concat();
    for at in 0..wire.len() - prefix {
        for change in [0, 1, 2, 0x10, 0x80, 0xff] {
            let mut frames = padded.clone();
            frames[at] ^= change;
            let mut expected = futures::io::Cursor::new(&frames);
            let other = block_on(snappy_asm::read_framed(&mut expected, 300, limits));
            let whole = [&wire[..prefix], &frames].concat();
            let mut stream = Stream::new(&whole, usize::MAX, false);
            match block_on(cpu().receive_message(&mut stream, 300)) {
                Ok(data) => {
                    assert_eq!(data, other.unwrap());
                    assert_eq!(stream.at - prefix, expected.position() as usize);
                }
                Err(_) => assert!(other.is_err(), "byte {at} changed by {change}"),
            }
        }
    }
}
