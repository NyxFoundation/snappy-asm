---
title: Rust crate integration contract
last_updated: 2027-01-01
tags:
  - rust
  - snappy
  - verification
---

# Rust crate integration contract

The root Cargo package `snappy-asm` supplies safe FFI, bounded asynchronous frame
reading, allocation and result validation independently of libp2p and Verity.
It depends on `futures`; compression is intentionally not provided. Consumers
pin the Git commit using Cargo's `git` and `rev` dependency fields and retain
Cargo.lock. The generated assembly under `asm/x86-64/generated` is the only
assembly source: there is no Rust-specific copy, upstream download, or duplicate
checksum manifest. Normal builds need Rust 1.97.1, a C assembler/compiler and
the Linux GNU x86-64 target, but no Lean, Lake or Kraken installation. Unsupported
targets fail in build.rs, before `Clmul::detect` could say anything: a consumer that builds for others
declares the dependency and its use for this target only, as [receive-step.md](receive-step.md) shows.
Docker consumers on other architectures must select
`--platform linux/amd64`.

The library uses compatible dependency ranges (`futures = "0.3"`,
`cc = "1.4.4"`); Cargo.lock and `--locked` pin this repository's CI resolution.
Consumers can resolve compatible versions required by their own workspace.

## Provenance and migration

`src`, Rust integration tests, `native_image` and `receive_bench` originated in
NyxFoundation/verity `crates/verity-snappy-sys` at
`1a21456c39d2886b5e4d17778fc9a38ceaa074ff` (#104). The frame reader includes the
reviewed incremental output and body allocation fixes. The shared corpus module
and downloader came from that revision's `scripts/fixtures/snappy_corpus.rs`
and `scripts/check-snappy-corpus.py`. Package paths, build paths and crate imports
change here; the runtime decoding algorithm and full context initialization do
not. Tests preserve the prior Rust reader as a differential oracle only.

Future Verity integration can remove its local crate/vendor/checksum checks,
depend on this package at one exact revision, and retain the public-path,
interoperability and protocol-cap tests in Verity. Both `orb-devnet-1` and
`pq-devnet-5` can use the same dependency without a libp2p upgrade. No Verity code
is changed by this migration. Its #104 and #105 remain open drafts on hold:
restart only when full receive measurements match or exceed Rust `snap` on every
CPU. Earlier 0.4 throughput / 25 ns allowances do not meet this new condition.

Current performance is slower than `snap` on representative large compressed
inputs: four CI samples at `9be1db9` on EPYC 7763 and Xeon 6973P-C show
0.5515–0.5595 times snap's framed throughput and 0.5321–0.5587 times its raw
throughput for 64 KiB `alice29.txt` blocks (Rust 1.97.1, 64 varied blocks,
alternating measurements and minimum times). Some small inputs are faster;
these results do not establish parity on any complete workload set. Prefer
Rust `snap` when speed matters; Verity adoption remains on hold.

## Receiving a whole message

`Clmul::receive_message` reads a length and its frames through the proved receive step. Its contract,
the adapter and the premises of the theorem are in [receive-step.md](receive-step.md). It accepts the
messages `read_framed` accepts after the same length, with `max_compressed` at `n + n/6 + 1024`, and
checks every frame before the next is read. `read_framed` stays for callers on a CPU without
PCLMULQDQ; it does not use the step.

## Frame contract

The baseline is Verity #100 (`16f84f7e10fd636fef4fbb554cb819afdc24a408`),
with `snap` 1.1.2. `read_framed(reader, declared, FrameLimits { max_output,
max_compressed })` reads a declared-length section, not an EOF-terminated file.

| Boundary | Behavior |
| --- | --- |
| First frame | Require `ff`, length 6, `sNaPpY` |
| Repeated identifier | Accept while more output is needed |
| Declared zero | Consume exactly the ten-byte identifier, then stop |
| Empty/truncated required input | `UnexpectedEof`; preserve other I/O errors |
| Type 00 | CRC plus raw block; check decoded length before allocation |
| Type 01 | CRC plus uncompressed data |
| Each data block | At most 65,536 decoded bytes |
| Types 02–7f | Reject unsupported chunks before reading the body |
| Types 80–fe | Consume and skip, including nonzero padding |
| Each body | At most 76,490 bytes, retaining snap's existing buffer restriction |
| CRC | Check masked CRC-32C of the whole decoded block, including empty blocks |
| Caps | Reject output/cumulative wire excess before allocation or body read |
| Completion | Stop at the first frame reaching exactly declared output; never read the next section |
| Zero-output frames | Allowed while output remains, bounded by cumulative wire cap |
| Errors | Return no partial output; caller discards the stream |
| Cancellation | Resuming a partially consumed frame is unsupported |

The raw APIs query the u32 length before allocating, reject empty input and
trailing raw bytes, and accept nonminimal headers up to five bytes. Raw `[0]`
is a valid zero-length block. Errors are stable short messages, not internal
addresses or paths. There is no fallback to Rust decoding.

Intentional differences from the old collector are earlier invalid-header and
CRC rejection, earlier consumption stop on errors, and allocation timing.
Output grows only after complete data frames arrive and pass length checks;
decode and CRC finish without an await. Bodies grow with actual input, in at
most 8 KiB increments, instead of allocating the whole declared body. Identifier
only stalls allocate no output. Verified output is retained between frames:
highly compressible frames followed by a stall can still retain substantial
memory across many streams. Global concurrency limits remain the caller's
responsibility. Success bytes and consumed positions match the baseline.

## Proof and test boundary

Lean/Kraken proves only the native entries (all inputs, termination, exact
results/rejection, memory ownership and SysV state). Rust framing, allocator,
FFI address establishment, compiler, assembler/linker and CPU are outside those
machine proofs. Kani checks ten pure harnesses for results, accounting and read sizes; it does not execute
native assembly or prove asynchronous framing. The context remains fully
initialized. Rust's live input/output borrows and stack allocation establish
disjointness; the linked table must match the proved read-only table at the
RIP-relative address. CI checks the actual Cargo image for all 16 KiB, read-only
placement, address, no runtime relocation and a one-byte mutation. It also
compares every linked Rust FFI instruction body byte-for-byte with a separate
shared image assembled directly from `git show HEAD` sources, including entry
alignment. The reference does not trust files that build.rs may have rewritten.
A negative test copies the crate into a temporary directory and rewrites its
build.rs to insert `nop` before each `ret`; the executable still runs, but the
instruction comparison must reject it under GCC and Clang.

CI preserves the producer's proof/audit/kernel/generated-source checks and
adds GCC/Clang crate tests, differential mutations, fragmented/error I/O tests,
allocation regressions, ten Kani harnesses, Miri on the receive adapter, an 80% line coverage floor and a
separate rev-pinned Git consumer whose PATH rejects Lean/Lake/elan. That consumer
tests raw limits, framed decoding and exact next-section positioning. Only the
producer block benchmark detects the known byte-copy regression; consumer
receive timings alone are insufficient evidence of copy performance.

The cross-repository performance investigation is a separate, manual-only
`measurements.yml` workflow. Its explicit bash shell enables `pipefail`, so a
failed measurement script cannot be hidden by `tee`. Regular Rust CI checks
that behavior using the real script with missing binaries. The existing native
correctness and performance gates remain on pull requests.
