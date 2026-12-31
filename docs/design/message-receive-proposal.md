---
title: Complete message receive contract proposal
last_updated: 2026-12-31
tags:
  - networking
  - framing
  - design
---

# Complete message receive contract proposal

No production implementation is started. The owner selected a complete req/resp message
as the integration unit: length prefix, Snappy frames, CRC and decompression.
The public Rust adapter should expose one async `receive_message` operation;
libp2p versions, SSZ decoding and protocol-specific response/context headers
remain outside the shared crate. Both Verity branches can use the same crate.

Recommended ownership: keep Snappy block/CRC primitives and the reusable frame
adapter in snappy-asm; place the protocol-level u64-prefix/message composition in
p2p-asm, importing pinned SnappyAsm proofs and linking its Cargo git dependency.
The existing varint proofs can be reused internally without a Rust FFI crossing
for each integer. Both proof dependencies must agree on the Kraken/toolchain pin,
and the consumer must compare the complete linked entry and all imported code
against their proved outputs. This is a proposed boundary, not a change to either
repository's current public API; no second assembly/checksum copy is needed.

## Input, progress and ownership

The native engine should own the parsing state for all four layers. Each call
accepts a borrowed byte span and initialized state, and returns consumed bytes
plus exactly one of Done, NeedInput, NeedOutput, or Error. No primitive-level
FFI calls are exposed in the receive loop. On a complete input span with enough
output storage, one native call handles the complete message.

Partial input requires resumption. Rust retains unconsumed bytes and allocation
ownership, and supplies additional spans to the same engine. NeedInput must
report the exact current-state read bound, so Rust can avoid reading the next
section from AsyncRead. No input pointer may survive its borrow. NeedOutput
reports the validated required capacity and bounded progress; it is not a
successful partial result. Errors are terminal and return no output to callers.
Cancellation discards state and buffers; concurrent use of one state is invalid.

**A literal single FFI invocation for every fragmented network message is not
compatible with a resumable engine and external async I/O/allocation unless
callbacks are introduced.** The recommendation is one public message operation
and one native entry resumed only at input/allocation boundaries, rather than
per integer/tag/CRC. If exactly one FFI call is required even across suspension,
the owner must select a callback/coroutine contract before implementation; that
would substantially enlarge the Rust/native proof boundary. This proposal does
not silently equate these two meanings of one call.

## Validation, allocation and limits

- Accept the existing u64 length-prefix language, including bounded nonminimal
  encodings. Reject overflow or a declaration above the protocol cap before any
  output allocation. Header state is fixed-size, fully initialized storage.
- Require the stream identifier, including for zero output; preserve repeated
  identifiers, skippable and unskippable behavior from the reviewed frame
  contract. Validate every data block's masked CRC and its 65,536-byte output
  maximum. Preserve exact success bytes and consumed positions.
- Bound cumulative compressed bytes, each body and decoded output independently.
  Keep current adapter body restrictions unless a separately reviewed contract
  change is approved. Validate block length before requesting scratch space.
- Never reserve/zero the entire declared message on seeing its identifier or
  a body length on seeing its header. Retain only actually received compressed
  bytes, growing in bounded increments. Decode only a complete data frame;
  one block of scratch is bounded by 65,536 bytes. Commit its output only after
  length and CRC validation. No allocation request can exceed validated caps.
- A stalled identifier/header therefore retains only small fixed state and
  received bytes. A stall after valid compressed frames retains their verified
  output. A per-message cap cannot bound the product with concurrent streams:
  the caller also needs a connection/global allocation budget or stream limit.
  The existing decision to handle concurrency separately is not replaced by a
  claim that this adapter alone solves that memory bound.
- A successful message ends at the first complete frame reaching its declared
  output. Return the exact consumed count, preserve the next section, and reject
  underproduction on EOF, overproduction, CRC failure and truncated required
  data. Any speculative word copy stays within the current declared block;
  error-state scratch is never returned or exposed as valid data.

## Evidence required before integration

Use the existing Rust path as the success/consumption/message-ID oracle, keeping
intentional rejection/allocation timing changes explicit. Repeat malformed-input
fuzzing, exact/over-limit tests, all fragmentation boundaries, input/output guard
pages, identifier/body stalls, highly compressed prefix stalls, and 40-connection
by 100-stream memory measurements. Exercise real TCP/QUIC and old/new-node
interoperability on both branches before adoption, with no libp2p version change.

Whole-receive timings include I/O adaptation, caps, allocation, decoding, CRC
and final validation, with varied message pools and CPU-specific intervals.
Raw decoder or checksum gains are not additive predictions of whole-path speed.
Integration remains blocked until the complete receive path matches or exceeds
the Rust baseline across the tested CPU/workload set. Proof work should follow
only a promising prototype and the owner's decision at this measurement stop.
