//! The adapter's own unsafe code, on the model of the step. Run with
//! `cargo miri test --lib receive`, and with `RUSTFLAGS='--cfg snappy_broken_step'` to see
//! Miri refuse a step that claims bytes it has not written.

use std::{
    io,
    pin::Pin,
    task::{Context, Poll},
};

use futures::{AsyncRead, executor::block_on};

use crate::{Clmul, malformed};

/// Gives `chunk` bytes and then waits once.
struct Stream<'a> {
    data: &'a [u8],
    chunk: usize,
    arrived: usize,
}

impl AsyncRead for Stream<'_> {
    fn poll_read(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        out: &mut [u8],
    ) -> Poll<io::Result<usize>> {
        if self.arrived == 0 {
            self.arrived = self.chunk;
            cx.waker().wake_by_ref();
            return Poll::Pending;
        }
        let count = out.len().min(self.arrived).min(self.data.len());
        let (given, left) = self.data.split_at(count);
        out[..count].copy_from_slice(given);
        self.arrived -= count;
        self.data = left;
        Poll::Ready(Ok(count))
    }
}

/// Half repetitive, half not, so both kinds of data frame occur.
fn message(size: usize) -> (Vec<u8>, Vec<u8>) {
    let mut state = 0x93_68c7_53a1_u64;
    let data: Vec<u8> = (0..size)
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
        .collect();
    let (mut wire, mut left) = (Vec::new(), size);
    while left >= 128 {
        wire.push(left as u8 | 128);
        left >>= 7;
    }
    wire.push(left as u8);
    let mut encoder = snap::write::FrameEncoder::new(wire);
    io::Write::write_all(&mut encoder, &data).unwrap();
    (data, encoder.into_inner().unwrap())
}

#[test]
fn should_receive_when_the_stream_waits_anywhere() {
    for (size, chunk) in [
        (1, 1),
        (92, 5),
        (700, 100),
        (66_000, 4096),
        (66_000, usize::MAX),
    ] {
        let (data, wire) = message(size);
        let mut stream = Stream {
            data: &wire,
            chunk,
            arrived: 0,
        };
        let received = block_on(Clmul(()).receive_message(&mut stream, 1 << 20)).unwrap();
        assert_eq!(received, data);
        assert!(stream.data.is_empty());
    }
}

#[test]
fn should_reject_when_bytes_change_or_end() {
    let (data, wire) = message(300);
    for cut in (0..wire.len()).step_by(7) {
        let mut stream = Stream {
            data: &wire[..cut],
            chunk: 50,
            arrived: 0,
        };
        assert!(block_on(Clmul(()).receive_message(&mut stream, 1 << 20)).is_err());
        let mut bad = wire.clone();
        bad[cut] ^= 0x10;
        let mut stream = Stream {
            data: &bad,
            chunk: 50,
            arrived: 0,
        };
        match block_on(Clmul(()).receive_message(&mut stream, 1 << 20)) {
            Ok(received) => assert_eq!(received, data),
            Err(error) => assert!(
                error.kind() == malformed("").kind()
                    || error.kind() == io::ErrorKind::UnexpectedEof
            ),
        }
    }
}
