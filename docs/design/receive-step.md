---
title: Receiving one message
last_updated: 2027-01-01
tags:
  - design
  - framing
  - verification
---

# Receiving one message

Design of part 4: one req/resp message, a `u64` length and the Snappy frames that carry that
many bytes, received by one proved step that can stop and go on. Response codes, fork digests,
SSZ and libp2p stay outside. The prototype in `experiments/message-receive` has this shape. No
part of it is proved.

## What changes from the measured prototype

| Change | Reason |
| --- | --- |
| Input goes through one buffer per thread instead of one per message | Nothing is cleared per message, and a stopped peer holds less |
| The checksum entries stop using the 16 KiB table | Its misses, not the receive loop, made one message slow on EPYC 9V45 |

### The table was the cause on EPYC 9V45

`copy_crc32c_clmul` and `masked_crc32c_clmul` finish the last `length % 128` bytes through 16
tables of 1 KiB, sixteen scattered reads for every 16 bytes. When the table is not in the cache
this dominates. Time in nanoseconds, Ryzen 9 PRO 8945HS:

| Bytes | Copying entry, table cached | Copying entry, table evicted | No table, cached | No table, evicted |
| ---: | ---: | ---: | ---: | ---: |
| 92 | 37 | 1,112 | 16 | 251 |
| 127 | 51 | 1,373 | 19 | 191 |
| 1,904 | 124 | 1,583 | 104 | 331 |
| 16,492 | 878 | 2,224 | 864 | 1,092 |

The earlier explanation, that the receive loop was slow, was wrong. The placement test that
supported it kept the table in the cache.

The new end needs no table: whole 16-byte pieces go on through one lane, then one quadword and
one shorter piece are each reduced with the multiplications that already reduce the lane. The
last 1 to 7 bytes come from the last eight of the input, or one by one when it is shorter, so
nothing outside it is read.
This also answers the review of the checksum: 127 bytes take 19 ns instead of 45.

## The step

Rust owns the stream, the memory and the waiting. The native entry is a procedure over the memory
it is given: it never waits, allocates, calls out or keeps a pointer. It gets exactly the bytes it
asked for and consumes all of them.

| Result | Meaning | What Rust does |
| --- | --- | --- |
| `NEED_INPUT` | `need` more bytes certainly belong to this message | calls again with exactly those |
| `NEED_OUTPUT` | the output must hold `need` bytes in total | makes room, calls again with the same input |
| `DONE` | the output holds the message | returns it |
| `REJECTED` | malformed, over a limit, or a wrong checksum | drops everything |

**State between calls.** Eight 64-bit words without a pointer: phase (length, header, body), cap,
declared length so far, index of the length byte, verified output bytes, accepted compressed
bytes, kind of the current frame, `need`. It starts as `need = 1`, the cap, and zeros. One state
serves one message; dropping it is the only way to cancel.

**Limits, in the order they are checked:**

1. The length: at most ten bytes and 64 bits, then at most the cap. No output exists yet.
2. On each frame header, before its body is asked for: the first frame is the stream identifier;
   kinds 2 to 127 are refused; the body is at most 76,490 bytes; compressed bytes stay within
   `n + n/6 + 1024` for a declared `n`; an identifier has 6 bytes and a data frame at least 4.
3. On the body, before output is asked for: the frame decodes to at most 65,536 bytes and to at
   most what is left of the declared length.
4. The block, then its masked CRC. The verified size grows only after both.

Verity's reader accepts the same messages. It checks later: the frame size and every checksum only
after the whole message has arrived. It also allocates the size a frame header claims, up to
the limit for the whole message, before a byte of that frame arrives.

**Errors.** After `REJECTED` the state must not be used again, and the output is dropped. Output
bytes from the verified size on are unspecified then; bytes from the end of the frame's room on
are unchanged. Nothing is returned to the caller but the error.

**The next message.** `need` is 1, 4 or the size of a body whose header was accepted. The step asks
only for bytes the current message must contain, so the stream is never read past its end.

**Memory a stopped peer holds.** For input, the bytes of the current unit that have arrived, at
most doubled, and nothing while no unit is cut. For output, twice the verified bytes and never more
than declared. A declared length reserves nothing. The shared buffer of 76,490 bytes belongs to the
runtime thread, not to a stream.

## The adapter

The buffer of the thread is taken at the start of a poll and put back at its end, so no future
holds it across a wait. What arrives within one poll goes from it to the step. When the stream has
to wait in the middle of a unit, the bytes that arrived are copied out, and the unit is completed
there. The buffer is cleared when it first grows; afterwards it holds old input, which only the
transport's `poll_read` could look at.

Output is not cleared. That is sound because the `Vec` length is always the verified size, and the
proof has to show two things: every byte below the new verified size has been written, and the step
never reads output before writing it. The tests stop a message at every 101st byte and compare the
live heap with the bounds above, nest one receive inside another's `poll_read`, and run under Miri
with a model of the step; a model that claims bytes it did not write is caught.

## Results

RESULTS

## Which repository

| | Everything in snappy-asm | Length and step in p2p-asm |
| --- | --- | --- |
| Releases for one change | one | two, in order |
| Kraken and Lean | one pin | both pins move together, always |
| Rust crate, contract lock, audits, C and Rust link checks | exist | to be built there; p2p-asm has no Rust crate |
| Verity's dependencies | the one it already takes (drafts #104 and #105) | a second one |
| Fit | the `u64` length prefix is not Snappy | matches what the repositories are for |

Moving p2p-asm to Lean 4.37 and Kraken `731afe19` was tried on its `master`. The parts on RV64 and
Waggle build unchanged, with all five dependencies at their pinned revisions. The x86-64 part needs
the same mechanical edit as snappy-asm did: 171 files, 351 lines added and 27 removed, mostly
`open Kraken.X64`. All proofs then pass and the five emitted files are identical. Its native tests
and the two open varint pull requests (#17, #18) were not tried.

**Recommendation: everything in snappy-asm**, as one entry `nyx_snappy_v1_receive_step`. The cost of
moving p2p-asm is small, but it would come back with every Kraken update, and the crate and audits
would exist twice. The specification of the length stays a separate file without a Snappy term, so
that it can move later. p2p-asm's varint decoder reads a complete buffer; the step reads one byte
at a time, so its proof could not be reused in either case.

## Rust interface and Verity

```rust
impl Clmul {
    /// Reads one length-prefixed, framed message of at most `cap` bytes and leaves the stream
    /// on the byte after it. On an error or when dropped, discard the stream.
    pub async fn receive_message<T: AsyncRead + Unpin>(self, io: &mut T, cap: usize)
        -> io::Result<Vec<u8>>;
}
```

It is a method of `Clmul`, so it cannot be called on a CPU without PCLMULQDQ. Verity keeps its
Rust reader for that case and for other architectures.

In Verity one function changes, `read_chunk_payload_with_total` in `reqresp/codec.rs`. Requests,
responses and error chunks of both the lean and the beacon codec go through it, and its text is
identical on `orb-devnet-1` and `pq-devnet-5`:

```rust
static CPU: LazyLock<Option<Clmul>> = LazyLock::new(Clmul::detect);
if let Some(cpu) = *CPU {
    return cpu.receive_message(io, max_chunk.min(remaining_total)).await;
}
```

Only the text of one error changes: the two caps can no longer be told apart. The crate brings no
dependency but `futures`. Compression, gossip and Waggle are not touched.

## Proof

| Part | Content |
| --- | --- |
| 4a. Checksum without a table | One 16-byte lane to the end, a quadword and a partial piece, all by the existing reduction. The two entries keep their results and lose the table from their contract |
| 4b. The step as a function | `step : State × input → State × result`, and a declarative `message` for a whole message. Iterating the step over any stream gives `message`, consumes exactly its bytes and stays within the limits |
| 4c. The program | The step in assembly, followed by the decoder and the two checksum programs, which it calls. Kraken's `Eventually.append_left` and `append_right` lift their existing theorems into the longer program |
| 4d. The entry and the crate | Contract, constructed call, lock, mutations, native and Miri tests, `receive_message` |

Each part is a pull request of its own. 4a ships an improvement by itself.

The stack is used for the first time: the step pushes one register and calls. The contract says how
many bytes it needs, and the rest of the stack is unchanged.

**Risks.** The assembly of the step is measured again before its proof is finished, since only its C
form has been timed. The proof about iteration (4b) is new in kind here; it is about lists and
numbers only and does not touch the machine. The adapter's loop stays tested Rust: the theorem
covers every step and their composition, and assumes that the adapter passes exactly the bytes it
was asked for.
