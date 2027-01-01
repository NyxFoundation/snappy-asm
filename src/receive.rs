//! Receives one message, a length and the Snappy frames that carry that many bytes.
//!
//! The length comes first, and the caller can look at it before any frame is read
//! ([`Clmul::receive_length`]).
//!
//! The proved step says how many bytes it needs next. This module gets them from the
//! stream, makes room for the output and calls the step again. Between two calls there are
//! only numbers, so a waiting future is `Send` and dropping it is the way to cancel.

use std::{
    cell::Cell,
    io,
    pin::Pin,
    task::{Context, Poll, ready},
};

use futures::AsyncRead;

use crate::{Clmul, ffi, malformed};

#[cfg(all(test, miri))]
mod miri;
#[cfg(all(test, miri))]
#[allow(unsafe_code)]
pub(crate) mod model;

/// The largest unit a step asks for: a frame body of 65,536 bytes at Snappy's worst case.
const MAX_UNIT: usize = 76_490;

/// The most the stream is asked for at once. From 2,112 bytes on, glibc copies with
/// `rep movsb` on Zen 3 and 4, which is up to thirty times slower when the target lies 1 to
/// 16 bytes after the source modulo 4096. The stream copies, so its source is not known.
const SLICE: usize = 2048;

thread_local! {
    /// Input on its way to the step. It is taken and put back within one poll, so a waiting
    /// stream holds none of it. It is cleared when it grows and never again.
    static SHARED: Cell<Vec<u8>> = const { Cell::new(Vec::new()) };
}

/// Where the next read into a buffer of `length` bytes ends, when `filled` of the `need`
/// bytes of a unit are in it. The buffer may be longer than the unit, and bytes after the
/// unit may belong to the next message.
const fn read_end(need: usize, filled: usize, length: usize) -> usize {
    let most = if need < length { need } else { length };
    if most - filled > SLICE {
        filled + SLICE
    } else {
        most
    }
}

/// The length a full buffer grows to: twice what has arrived, within the unit.
const fn grown(need: usize, filled: usize) -> usize {
    let length = if filled < SLICE / 2 {
        SLICE
    } else {
        filled * 2
    };
    if length < need { length } else { need }
}

/// Room for an output that must hold `total` bytes now and `declared` in the end.
const fn output_room(total: usize, declared: usize) -> usize {
    if total < declared / 2 {
        total * 2
    } else {
        declared
    }
}

/// The bytes of a unit that had to wait.
#[derive(Default)]
struct Held {
    bytes: Vec<u8>,
    filled: usize,
}

impl Held {
    /// Cleared room in `bytes` beyond `filled`.
    fn grow(&mut self, need: usize) -> io::Result<()> {
        let length = grown(need, self.filled);
        self.bytes
            .try_reserve_exact(length - self.bytes.len())
            .map_err(|_| out_of_memory())?;
        self.bytes.resize(length, 0);
        Ok(())
    }

    fn keep(&mut self, arrived: &[u8], need: usize) -> io::Result<()> {
        self.filled = arrived.len();
        self.grow(need)?;
        self.bytes[..arrived.len()].copy_from_slice(arrived);
        Ok(())
    }
}

fn out_of_memory() -> io::Error {
    io::Error::new(
        io::ErrorKind::OutOfMemory,
        "Snappy message allocation failed",
    )
}

fn broken() -> io::Error {
    io::Error::other("invalid Snappy receive result")
}

/// How far to receive.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Until {
    Length,
    End,
}

/// The message being received.
struct Receiver {
    cpu: Clmul,
    state: ffi::ReceiveState,
    held: Held,
    output: Vec<u8>,
    /// The most bytes all frames together may have. The step has a limit of its own.
    max_compressed: usize,
}

impl Receiver {
    async fn run<T: AsyncRead + Unpin>(&mut self, io: &mut T, until: Until) -> io::Result<()> {
        std::future::poll_fn(|cx| {
            let mut shared = SHARED.take();
            let result = self.poll(io, cx, &mut shared, until);
            SHARED.set(shared);
            result
        })
        .await
    }

    /// Polls the stream until it waits or has been read far enough.
    fn poll<T: AsyncRead + Unpin>(
        &mut self,
        io: &mut T,
        cx: &mut Context<'_>,
        shared: &mut Vec<u8>,
        until: Until,
    ) -> Poll<io::Result<()>> {
        loop {
            if until == Until::Length && self.state.length().is_some() {
                return Poll::Ready(Ok(()));
            }
            let need = self.state.need();
            if need == 0 || need > MAX_UNIT {
                return Poll::Ready(Err(broken()));
            }
            // Units go through the shared buffer until one has to wait in its middle. From then
            // on they go through `held`, until the stream waits between two units.
            let done = if self.held.bytes.is_empty() {
                ready!(self.fill_shared(io, cx, shared, need))?;
                self.advance(&shared[..need])?
            } else {
                ready!(self.fill_held(io, cx, need))?;
                let bytes = std::mem::take(&mut self.held.bytes);
                let done = self.advance(&bytes[..need])?;
                self.held = Held { bytes, filled: 0 };
                done
            };
            if done {
                return Poll::Ready(Ok(()));
            }
        }
    }

    fn fill_shared<T: AsyncRead + Unpin>(
        &mut self,
        io: &mut T,
        cx: &mut Context<'_>,
        shared: &mut Vec<u8>,
        need: usize,
    ) -> Poll<io::Result<()>> {
        if shared.len() < need {
            shared
                .try_reserve_exact(need - shared.len())
                .map_err(|_| out_of_memory())?;
            shared.resize(need, 0);
        }
        let mut filled = 0;
        while filled < need {
            let end = read_end(need, filled, shared.len());
            match poll_some(io, cx, &mut shared[filled..end]) {
                Poll::Ready(read) => filled += read?,
                Poll::Pending => {
                    if filled != 0 {
                        self.held.keep(&shared[..filled], need)?;
                    }
                    return Poll::Pending;
                }
            }
        }
        Poll::Ready(Ok(()))
    }

    fn fill_held<T: AsyncRead + Unpin>(
        &mut self,
        io: &mut T,
        cx: &mut Context<'_>,
        need: usize,
    ) -> Poll<io::Result<()>> {
        let held = &mut self.held;
        while held.filled < need {
            if held.filled == held.bytes.len() {
                held.grow(need)?;
            }
            let end = read_end(need, held.filled, held.bytes.len());
            match poll_some(io, cx, &mut held.bytes[held.filled..end]) {
                Poll::Ready(read) => held.filled += read?,
                Poll::Pending => {
                    if held.filled == 0 {
                        *held = Held::default();
                    }
                    return Poll::Pending;
                }
            }
        }
        Poll::Ready(Ok(()))
    }

    /// One unit of input. Says whether it completed the message.
    fn advance(&mut self, input: &[u8]) -> io::Result<bool> {
        let mut reply = self.state.step(self.cpu, input, &mut self.output);
        if let ffi::Reply::Room(total) = reply {
            let declared = self.state.length().unwrap_or(0);
            if total <= self.output.capacity() || total > declared {
                return Err(broken());
            }
            self.output
                .try_reserve_exact(output_room(total, declared) - self.output.len())
                .map_err(|_| out_of_memory())?;
            reply = self.state.step(self.cpu, input, &mut self.output);
        }
        match reply {
            // The body of the frame that goes over the limit has not been asked for yet.
            ffi::Reply::Input if self.state.frames() > self.max_compressed as u64 => {
                Err(malformed("Snappy frames exceed their limit"))
            }
            ffi::Reply::Input => Ok(false),
            ffi::Reply::Done => Ok(true),
            ffi::Reply::Rejected => Err(malformed("malformed Snappy message")),
            ffi::Reply::Room(_) | ffi::Reply::Broken => Err(broken()),
        }
    }
}

/// At least one byte, or the error that the stream has ended.
fn poll_some<T: AsyncRead + Unpin>(
    io: &mut T,
    cx: &mut Context<'_>,
    buffer: &mut [u8],
) -> Poll<io::Result<usize>> {
    let read = ready!(Pin::new(io).poll_read(cx, buffer))?;
    Poll::Ready(if read == 0 {
        Err(io::ErrorKind::UnexpectedEof.into())
    } else if read > buffer.len() {
        Err(io::Error::other("a stream read more than it was asked for"))
    } else {
        Ok(read)
    })
}

/// A message whose length has been read and whose frames are still in the stream.
#[must_use = "the frames of the message are still in the stream"]
pub struct Incoming(Receiver);

impl Incoming {
    /// The length the message declares. It is within the cap.
    #[must_use]
    pub fn length(&self) -> usize {
        self.0.state.length().unwrap_or(0)
    }

    /// Reads the frames and leaves the stream on the byte after them.
    ///
    /// The frames may have `max_compressed` bytes together, their headers and the stream
    /// identifier included, and never more than `n + n / 6 + 1024` for a length of `n`.
    /// consensus-specs allows `32 + n + n / 6`. A frame over the limit is refused at its header.
    ///
    /// A message of length 0 still has the ten bytes of its stream identifier. A caller that
    /// wants to treat it in another way looks at [`length`](Self::length) first. On an error,
    /// or when the future is dropped, discard the stream.
    pub async fn receive<T: AsyncRead + Unpin>(
        mut self,
        io: &mut T,
        max_compressed: usize,
    ) -> io::Result<Vec<u8>> {
        self.0.max_compressed = max_compressed;
        self.0.run(io, Until::End).await?;
        Ok(self.0.output)
    }
}

impl Clmul {
    /// Reads one length-prefixed, framed message of at most `cap` bytes and leaves the
    /// stream on the byte after it.
    ///
    /// The frames may have `n + n / 6 + 1024` bytes together for a length of `n`; see
    /// [`Incoming::receive`] for a lower limit. Every checksum is verified, and nothing is allocated for a length that has only been
    /// declared. On an error, or when the future is dropped, discard the stream.
    pub async fn receive_message<T: AsyncRead + Unpin>(
        self,
        io: &mut T,
        cap: usize,
    ) -> io::Result<Vec<u8>> {
        let incoming = self.receive_length(io, cap).await?;
        incoming.receive(io, usize::MAX).await
    }

    /// Reads only the length of a message of at most `cap` bytes, and no byte after it.
    ///
    /// Rejects a length above the cap. On an error, or when the future is dropped, discard
    /// the stream.
    pub async fn receive_length<T: AsyncRead + Unpin>(
        self,
        io: &mut T,
        cap: usize,
    ) -> io::Result<Incoming> {
        let mut receiver = Receiver {
            cpu: self,
            state: ffi::ReceiveState::new(cap),
            held: Held::default(),
            output: Vec::new(),
            max_compressed: usize::MAX,
        };
        receiver.run(io, Until::Length).await?;
        Ok(Incoming(receiver))
    }
}

#[cfg(all(test, not(miri)))]
mod tests {
    use futures::{executor::block_on, io::Cursor};

    use super::*;

    fn received(cap: usize, wire: &[u8]) -> (Receiver, bool) {
        let mut receiver = Receiver {
            cpu: Clmul::detect().unwrap(),
            state: ffi::ReceiveState::new(cap),
            held: Held::default(),
            output: Vec::new(),
            max_compressed: usize::MAX,
        };
        let complete = block_on(receiver.run(&mut Cursor::new(wire), Until::End)).is_ok();
        (receiver, complete)
    }

    #[test]
    fn should_take_no_further_step_when_the_message_is_complete_or_refused() {
        for (wire, complete) in [
            (&b"\0\xff\x06\0\0sNaPpY"[..], true),
            (b"\0\xff\x06\0\0sNaPpy", false),
            (b"\x01", false),
        ] {
            let (mut receiver, was) = received(0, wire);
            assert_eq!((was, receiver.state.need()), (complete, 0));
            let mut next = Cursor::new(&b"next"[..]);
            assert!(block_on(receiver.run(&mut next, Until::End)).is_err());
            assert_eq!(next.position(), 0);
        }
    }
}

#[cfg(kani)]
mod harnesses {
    use super::*;

    /// A read asks for bytes of this unit only, for at most `SLICE`, and for at least one.
    fn check_read(end: impl Fn(usize, usize, usize) -> usize) {
        let need: usize = kani::any();
        let length: usize = kani::any();
        let filled: usize = kani::any();
        kani::assume(filled < need && filled < length);
        let end = end(need, filled, length);
        assert!(end <= need, "a read past the unit");
        assert!(end <= length && end - filled <= SLICE);
        assert!(end > filled, "no progress");
    }

    #[kani::proof]
    fn a_read_stays_inside_the_unit_and_makes_progress() {
        check_read(read_end);
    }

    /// The prototype read on to the end of a buffer that an earlier, longer unit had left.
    #[kani::proof]
    #[kani::should_panic]
    fn a_read_to_the_end_of_a_longer_buffer_is_caught() {
        check_read(|_, filled, length| length.min(filled.saturating_add(SLICE)));
    }

    /// Whatever the stream gives, a unit is filled by exactly its own bytes.
    #[kani::proof]
    #[kani::unwind(6)]
    fn a_unit_takes_exactly_its_bytes_from_the_stream() {
        let need: usize = kani::any();
        kani::assume(need != 0 && need <= MAX_UNIT);
        let mut length: usize = kani::any();
        kani::assume(length <= MAX_UNIT);
        let (mut filled, mut taken) = (0, 0);
        for _ in 0..5 {
            if filled == need {
                break;
            }
            if filled == length {
                length = grown(need, filled);
            }
            let asked = read_end(need, filled, length) - filled;
            let read: usize = kani::any();
            kani::assume(read != 0 && read <= asked);
            filled += read;
            taken += read;
            assert!(taken <= need && filled <= length);
        }
        assert!(taken == filled && (filled == need || filled >= 5));
    }

    #[kani::proof]
    fn a_full_buffer_grows_within_the_unit_and_by_at_most_what_arrived() {
        let need: usize = kani::any();
        let filled: usize = kani::any();
        kani::assume(filled < need && need <= MAX_UNIT);
        let length = grown(need, filled);
        assert!(length > filled && length <= need);
        assert!(length <= SLICE || length <= 2 * filled);
    }

    #[kani::proof]
    fn output_room_covers_the_request_and_stays_within_the_message() {
        let total: usize = kani::any();
        let declared: usize = kani::any();
        kani::assume(total != 0 && total <= declared);
        let room = output_room(total, declared);
        assert!(room >= total && room <= declared);
        assert!(room / 2 <= total);
    }
}
