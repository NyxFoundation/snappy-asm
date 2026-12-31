---
title: Complete message receive contract proposal
last_updated: 2026-12-31
tags:
  - networking
  - framing
  - design
---

# Complete message receive contract proposal

The unit is one req/resp message: a `u64` varint length and the Snappy frames that carry
that many bytes. Response codes, fork digests, SSZ and libp2p stay outside. This is the
contract the resumable prototype follows (`experiments/message-receive/resume.c` and
`receive.rs`); no part of it is proved or shipped.

## A step, not a callback

Kraken cannot model native code that calls back into Rust. The native entry is therefore
one step. It gets exactly the bytes it asked for, consumes all of them, and returns:

| Result | Meaning | What Rust does |
| --- | --- | --- |
| `NEED_INPUT` | `need` more bytes are certain to belong to this message | awaits exactly `need` bytes, calls again |
| `NEED_OUTPUT` | the output must hold `need` bytes in total | grows it, calls again with the same input |
| `DONE` | the output holds the whole message | returns it |
| `REJECTED` | malformed, over a limit, or wrong checksum | drops everything |

A step never waits, allocates or keeps a pointer, so it is an ordinary procedure over the
memory it is given. Rust calls it once for each byte of the length, for each frame header
and for each frame body.

## State between calls

Eight 64-bit words, with no pointer: the phase (length, header or body), the cap, the
declared length read so far, the index of the length byte, the verified output size, the
compressed bytes accepted, the kind of the current frame, and `need`. Rust starts it as
`need = 1` with everything else zero except the cap. A future that waits holds these
words and the two buffers, and is `Send`. One state serves one stream; dropping the
future discards it.

`need` is 1, 4 or a frame body size. The step asks for it only when the message must
contain those bytes, so the stream is never read past the message. The adapter refuses a
`need` of zero or above 76,490 before it reads, and an output size above the cap before
it allocates.

## Limits, in the order they are checked

1. A length of more than ten bytes or above 64 bits, then one above the cap: before any
   output exists.
2. The first frame must be the stream identifier, also for an empty message. Kinds 2 to
   127 are refused; other identifiers, padding and skippable frames are allowed.
3. A body above 76,490 bytes, or compressed bytes above `n + n/6 + 1024` for the declared
   `n`: on the header, before the body is read.
4. A decoded frame above 65,536 bytes or above what is left of the declared length:
   before output is requested.
5. The block itself, then its masked CRC. The verified size grows only after both.

The message ends with the frame that reaches the declared length.

## Memory a stopped peer can hold

- **Input:** one frame body. The buffer starts at 8 KiB, or the body size if smaller, and
  doubles only when it is full. It never exceeds the larger of 8 KiB, twice what arrived
  of this body, and the largest earlier body; 76,490 bytes at most.
- **Output:** twice the verified bytes, never more than declared. Declaring a length
  reserves nothing.

A test stops a 300,000-byte message at every 101st byte and compares the live heap with
these bounds, then cancels and checks that nothing is left. Snappy can expand a frame
about 21 times, so output is bounded by about 43 times the bytes received. One message is
bounded by its cap; the number of streams at once is still the caller's limit to set.

## Output memory that has not been written

The output is not cleared first. Rust never reads unwritten bytes because:

- the length of the `Vec` is always the verified size, and only a step that did not
  reject can raise it;
- the native contract says every byte below the new verified size has been written, and
  that the step never reads output before writing it. The proof has to establish both;
- the adapter checks that the size did not shrink or pass the capacity;
- the decoder may write past the produced bytes, up to the declared length. Those bytes
  stay beyond the `Vec` length. On an error the buffer is dropped, so they are never
  returned.

Miri cannot run native code. It runs the adapter against a Rust model of the step that
fills everything it may touch with other bytes first, and finds nothing. As a control,
a model that claims bytes it never wrote is reported as reading uninitialized memory.

## CPU selection

The step uses PCLMULQDQ. Rust checks for it once, and a value that only that check can
create is required to call the entry. Without the feature Verity keeps its Rust receive,
because the table checksum is slower than it on most blocks.

## Ownership

Snappy blocks, frames and checksums belong to snappy-asm; the `u64` length and the whole
step to p2p-asm, which imports the proofs. Both need the same Kraken revision.

## Still required before integration

The proof of the step, repeated malformed-input and fragment tests on the final code,
memory with 40 connections of 100 streams, and TCP and QUIC against other nodes.
