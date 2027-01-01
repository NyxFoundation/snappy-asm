---
title: Receiving one message
last_updated: 2027-01-01
tags:
  - design
  - framing
  - verification
---

# Receiving one message

One req/resp message, a `u64` length and the Snappy frames that carry that many bytes, received by
one proved step that can stop and go on. Response codes, fork digests, SSZ and libp2p stay outside.
What the step does is specified and proved as a function ([below](#the-step-as-a-function)), and a
program does it ([below](#the-program)). The Rust interface is not there yet. Measurements in
[Results](#results) come from a prototype in C on the branch `measure/proved-receive`, those of the
program from `measure/receive-crc-tail`.

## What changes from the measured prototype

| Change | Reason |
| --- | --- |
| Input goes through one buffer per thread; a message gets room of its own only when it has to wait | Nothing is cleared for a message that arrives at once, and a stopped peer holds no more than before |
| The stream is asked for at most 2 KiB at once | A larger copy can be thirty times slower on Zen 3 and 4 |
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

### Copies from 2,112 bytes on

glibc copies 2,112 bytes and more with `rep movsb` on Zen 3 and 4. That instruction is slow when the
target lies 1 to 16 bytes after the source modulo 4096. Measured on the CI hosts, 16 KiB then take
5.6 us instead of 0.18 on EPYC 7763 and 4.6 us instead of 0.16 on EPYC 9V74; EPYC 9V45 and Intel are
not affected. A buffer that never moves meets the same placement every time. In the first runs with
the shared buffer some messages were received at 0.59 to 0.9 times the speed of the Rust reader on
those two CPUs, always the same ones for a given build. The copy happens inside the stream's
`poll_read`, so its source is not known. Asking for at most 2,048 bytes at once keeps every copy
below the limit. Today's reader can meet the same placement, at random.

### Tried and left out

Receiving an uncompressed frame in pieces, each copied and summed as it arrives, would need only a
few KiB of the shared buffer. It is slightly faster when the input is in the cache and slower when
it is not (lowest ratio 1.4 to 1.5 instead of 1.7), and it puts a running checksum into the state.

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

**Memory a stopped peer holds.** For input, nothing when the stream stopped between two units. When
it stopped inside one, the larger of 2 KiB, twice what arrived of this unit, and the largest earlier
frame body of the same message; 76,490 bytes at most. For output, twice the verified bytes and never
more than declared. A declared length reserves nothing. The shared buffer of 76,490 bytes belongs to
the runtime thread, not to a stream.

## The adapter

The buffer of the thread is taken at the start of a poll and put back at its end, so no future
holds it across a wait. The stream is asked for at most 2,048 bytes at once. A unit that arrives
within one poll goes from the buffer to the step. When the stream has to wait inside a unit, the
bytes that arrived move to room of the message's own, and the rest is read there directly. That
room serves the following units too, and is given back when the stream waits between two units.
The thread's buffer is cleared when it first grows; afterwards it holds old input, which only the
transport's `poll_read` could look at.

How much to ask for is decided by a few lines of Rust outside the theorem, and they matter: one
version of the prototype read past a short unit that followed a long one. The benchmark caught it
and the tests did not, because their stream waited at every read. They now use packets that end
anywhere. In the crate this decision becomes a pure function with a Kani proof that it never asks
for more than the unit still needs.

Output is not cleared. That is sound because the `Vec` length is always the verified size, and the
proof has to show two things: every byte below the new verified size has been written, and the step
never reads output before writing it. The tests stop a message at every 101st byte and compare the
live heap with the bounds above, nest one receive inside another's `poll_read`, and run under Miri
with a model of the step; a model that claims bytes it did not write is caught.

## Results

Time of Verity's Rust receiver divided by the prototype's, one message at a time. Each visit of a
message times one receiver and the next visit the other, so both meet it with equal caches. "Cold"
leaves the input out of the cache, "warm" reads it first, and "waits" is cold with a stream that
runs dry after every 4 KiB. Entries are the lowest 95% bound over all messages; the condition is 1.
"Before" is the form measured last: proved checksum with its table, proved decoder, and an input
buffer per message.

| CPU, messages | Cold: before | Cold: new | Warm: before | Warm: new | Waits: before | Waits: new |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| EPYC 9V45, 1,992 generated | 0.997 | 1.336 | 1.006 | 1.474 | 1.070 | 1.144 |
| EPYC 9V74, generated | 0.985 | 1.389 | 1.410 | 1.622 | 1.290 | 1.262 |
| EPYC 7763, generated | 1.126 | 1.721 | 1.318 | 1.844 | 1.240 | 1.333 |
| Xeon 6973P-C, 6975P-C, 8573C, generated | 1.775 | 1.787 | 1.867 | 1.872 | 1.746 | 1.746 |
| Ryzen 9 PRO 8945HS, 1,003 captured | 1.329 | 1.445 | 1.399 | 1.578 | 1.366 | 1.341 |

- The message that stood out, a 16,680-byte column in one uncompressed chunk, went from 1.02-1.64 to
  1.43-1.88 cold and from 1.03-1.74 to 1.51-2.05 warm on EPYC 9V45.
- Messages of up to 128 bytes take 254 ns instead of 361 on EPYC (median, cold) and 236 instead of
  330 on Xeon. Rust takes 1,984 and 2,630. Most of this comes from the shared buffer. Separating
  the end of the checksum saves up to about 25 ns of it when the table is cached.
- With waits the gain is small, because most units then need room of their own. On EPYC 9V74 the
  lowest bound is slightly below the old one.
- On both kinds of message the gain with waits is small or none, and every lowest bound stays above
  1. Captured messages read warm with waits: 1.086 before, 1.420 new.
- Lowest bounds move between runs on the shared 8945HS. In one later run, with the host's CPUs full
  for a time, the same C prototype had 1.177 with waits instead of 1.341.
- The checksum without a table and the step are C here; the decoder is the proved program. One of the
  two sets of cold and warm runs in CI was timed before the last change to the adapter, which only
  affects streams that wait.

Runs: [cold](https://github.com/NyxFoundation/snappy-asm/actions/runs/53016900429) and
[earlier](https://github.com/NyxFoundation/snappy-asm/actions/runs/53006571980),
[warm](https://github.com/NyxFoundation/snappy-asm/actions/runs/53016909347) and
[earlier](https://github.com/NyxFoundation/snappy-asm/actions/runs/53006581197),
[waits](https://github.com/NyxFoundation/snappy-asm/actions/runs/53016882576) and
[EPYC 9V45](https://github.com/NyxFoundation/snappy-asm/actions/runs/53016891403).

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

## The step as a function

`lean/SnappyAsm/Spec/Receive` holds the specification, without machine or memory:

| File | Content |
| --- | --- |
| `Message` | Which bytes are a message: a grammar with no order of reading, no state and no buffer |
| `Step` | `step`, from a state and a unit of input to a reply, and `run`, which repeats it over a stream |
| `Contract` | The final statements below |

| Theorem | Claim, for every stream and every cap below 2^63 |
| --- | --- |
| `receive_done` | A run ends with some data and a rest exactly when the stream is a message with that data, followed by that rest |
| `receive_waiting` | While a run waits, the bytes it still asks for belong to every message that starts like the stream, so the next message is never touched |
| `receive_rejected` | What is refused neither starts a message nor has one at its start |
| `receive_limits` | While a run waits, its unit is incomplete and at most 76,490 bytes long, and the output is no longer than declared. A unit is never empty, so every step makes progress |
| `receive_calls` | Whatever room the caller gives each step, and however often it repeats one for want of room, the outcome is that of `receive` |
| `receive_length` | Once the length is read, and before any frame, the state holds the length of the message |
| `receive_step` | One call from a valid state: it stays valid, and the output grows by exactly the new bytes, which fit the room that was given. The declared length stays. A message ends complete. The room asked for is more than was given, no more than the message, at most 65,536 bytes more than is verified, and enough |

`receive` runs the step with room for the whole message. The caller does not: it makes room as frames
arrive. `receive_calls` says that this makes no difference, and `receive_step` says what each call may
be relied on for.

### Differences from other rules

| Point | Here | Elsewhere |
| --- | --- | --- |
| All frames together | At most `n + n/6 + 1024` bytes, as in leanSpec and Verity | consensus-specs: a reader must not read more than `32 + n + n/6`. What a normal writer sends is within both; the difference takes frames that are skipped |
| A skipped frame | At most 76,490 bytes, as `snap` | The framing format allows 16 MiB |
| A message of length 0 | Its stream identifier is required, as in leanSpec and Verity | `snap` in Rust and `snappy` in Go write nothing for empty data, so a peer that uses them as they are sends the length alone. This reader then waits, or refuses what follows |
| Leading zeros in the length | Accepted, as in Verity | consensus-specs recommends the shortest form to writers |
| Bytes after a request | Left in the stream | consensus-specs calls such a request invalid. That is for the caller to check |

The rule for length 0 stays as it is, so that adopting this reader changes nothing in Verity. The crate
will read the length first and let the caller look at it before the frames (`receive_length`), so the
rule can change there without a new proof.

### What checks it

The audit states the seven contracts again in its own words, applies them to a constructed message
in a compressed and an uncompressed frame, and rejects them when they are deleted or weakened. The
constructed message fails to be one when the grammar is made empty. The contract lock covers the grammar:
a message that may go on after it is complete, a checksum that says nothing, a caller that never has
too little room, and a grammar without any message are all noticed.

The limits are the same constants in the grammar and in the step, so no proof notices a wrong value.
`receive_check.py` does. It compares the executable specification with a reader written from the
framing rules on 4,728 short streams (whole, cut, changed, followed by another message, over the cap)
and on 39 at the limits: frames of 65,535 to 65,537 bytes, bodies of 76,489 to 76,491, all frames
together one below, at and one above their limit, and messages of several full frames. Each limit
moved by one, up or down, fails the comparison. 84 more streams come from `snap`'s frame writer, with
the answers of Verity's reader, among them messages of two and three frames.

## The program

`nyx_snappy_v1_receive_step` (`asm/x86-64/SnappyAsm/X64/Receive`) is 206 directives for the step
itself, followed by the two checksum programs and the decoder, which it calls. Their theorems are
about them alone; Kraken's `Eventually.append_left` and `append_right` carry them into the longer
program, and `call_exec` makes a call with its return one rule.

The context has 44 words:

| Words | Content |
| --- | --- |
| 0-7 | The state: phase, cap, declared length, index of the length byte, verified output, frame bytes so far, kind of the frame, bytes needed next |
| 8-11 | For this call: input, its size, output, its capacity |
| 12-43 | Scratch space, the context of the programs it calls |

`receiveStep_spec` holds for every valid state, every unit of the size the state asks for, and every
output that has room for the verified bytes, whatever it contains behind them:

- It ends and returns as System V wants, with 0 to 3 for done, more input, more room and refused.
- The reply is the one of `Spec.Receive.step` for that state, that input and that capacity. For more
  input the context holds the next state and its need, and the new bytes follow the verified ones.
  When room is missing, state and output are as before.
- The input, the verified output and the output from the end of the message on are unchanged, and so
  is all other memory but the context and 16 bytes of stack below the return address.

The reply does not depend on what the output holds behind the verified bytes, so that may be
uninitialized memory.

The audit states this contract again in its own words, and applies it to the compressed frame of the
constructed message. `receive_check.py --cc` runs the released assembly on all the streams above. The
input is read-only next to an inaccessible page, the output ends at one, its room changes at random
and is sometimes still too small, and saved registers, stack and flags are checked at every call. 16
mutations of the assembly are noticed.

### Measured before the proof

The program inside the whole receive path, one message at a time, against Verity's Rust receiver.
Lowest 95% bound over all messages:

| CPU, messages | Cold | Warm | Waits |
| --- | ---: | ---: | ---: |
| EPYC 9V45, 1,992 generated | 1.292 | 1.404 | 1.157 |
| EPYC 9V74, generated | 1.405 | 1.717 | 1.296 |
| EPYC 7763, generated | 1.711 | 1.825 | 1.286 |
| Xeon 6973P-C, 6975P-C, 8370C, 8573C, generated | 1.823 | 1.908 | 1.724 |
| Ryzen 9 PRO 8945HS, 1,003 captured | 1.443 | 1.547 | 1.390 |

On EPYC 9V45 a second machine gave 1.185 with waits, beside 1.186 for the C prototype in the same run.

Runs: [cold](https://github.com/NyxFoundation/snappy-asm/actions/runs/53070498350),
[warm](https://github.com/NyxFoundation/snappy-asm/actions/runs/53070501158),
[waits](https://github.com/NyxFoundation/snappy-asm/actions/runs/53070503808),
[waits on EPYC 9V45](https://github.com/NyxFoundation/snappy-asm/actions/runs/53081042489).

## What is left

The crate: `receive_message` with the adapter above, its tests, and Miri on a model of the step.

The adapter's loop stays Rust. The theorems cover every step and their composition, and assume that
the adapter passes exactly the bytes it was asked for. Kani covers the size of each read, tests and
Miri the rest.
