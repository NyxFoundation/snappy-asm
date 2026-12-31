---
title: Receive speed feasibility experiments
last_updated: 2026-12-31
tags:
  - performance
  - experiments
  - snappy
---

# Receive speed feasibility experiments

This records the earlier raw-component investigation. The owner subsequently
selected actual Verity req/resp messages for acceptance; text files are now
reference measurements. The earlier all-raw-class 0.98 interval target below
is retained as historical evidence, not the current integration condition.
See [the complete receive experiment](real-message-receive-measurement.md).

The owner replaced the incremental-integer integration strategy with one
complete-message receive operation. Verity stays on Rust `snap` until the entire
receive path has no regression. Producer integer proofs remain useful, but
Verity #99/#100 are open drafts on hold because per-call FFI and validation costs
erase their benefit. Verity #104/#105 remain on hold too.

This experiment is a decision point **before new machine proofs**. Nothing under
`experiments/receive-speed` is a production backend, Cargo build input, Lean
Program, or proved optimization. No change is made to distributed assembly,
the pinned Kraken semantics, or Verity source. The architecture remains the
goldilocks-asm proof/emitter pattern. No asm-snappy implementation is used.

## Candidates and boundaries

`decode.c` derives original experiments from this repository's existing decoder
contract. The normal 256-byte context remains fully initialized in every call.
No uninitialized-context experiment is used. Candidate switches isolate:

| Candidate | Change |
| --- | --- |
| proved | Current distributed assembly, unchanged |
| strict | C scheduling, word tails, short-period word construction; exact output frame |
| wild | Bounded word/SSE2 overcopy within the declared output |
| table | Compact tag fields instead of copy-kind branches |
| fast | Process tags together while at least five input bytes and 72 output bytes remain |
| fast_table | Combine that loop with tag-field lookup |
| rep | Use baseline `rep movsb` for literals of at least 64 bytes |
| period | Reuse a short-copy period after a preceding complete copy of at least 16 bytes, and handle the initial literal separately |
| vector | Seed a short period with bounded words, then extend with 16-byte SSE2 copies |

All candidates must have the same acceptance, rejection status, completed
prefix, and successful output as the existing machine implementation. Wild
variants may alter bytes after the completed prefix only within the declared
output length, as authorized by the owner. Capacity beyond that length remains
unchanged. Error outputs must be discarded. The rep candidate needs the normal
SysV direction-flag-clear condition; the current Kraken models `movs` and DF.

The C compiler is a rapid scheduling tool, not a proof-producing compiler.
Any chosen candidate still needs a Lean Program, memory/termination/ABI proofs,
emitter correspondence, instruction inventory, non-vacuity and mutation audits.
The current x64 definitions contain the scalar operations, SSE2 moves and
string operations used here. This is feasibility evidence, not a refinement
claim about compiler output.

`crc.c` compares slicing-by-8/16/32 schedules, one SSE4.2 CRC chain and three
independent chains combined through a zero-byte advance table. The hardware
probes are invoked only after a runtime SSE4.2 feature check. They do not add
`crc32` to Kraken. Their design obligations are in
[the CRC extension proposal](crc32-extension-proposal.md).

## Reproduction and statistics

```sh
python3 experiments/receive-speed/run.py /tmp/receive-speed-evidence
```

The runner pins one allowed CPU, records CPU/compiler/commit/object hashes,
uses Rust 1.97.1 and the existing checksum-verified snap 1.1.2 oracle, and fetches
the existing pinned Google corpus. It exercises all 33 existing raw classes:
11 real files at 4/64 KiB, signature-heavy synthetic SSZ blocks and votes,
46 KiB columns, incompressible inputs from 16 bytes to 64 KiB, and periods 1/3/7.
Each class contains 64 distinct blocks. Synthetic data is not consensus vectors.

Initial local screening retains all variants' results. The first repeated
collection keeps proved, fast_table, rep and period rather than selecting a
winner per input. A second collection adds the vector candidate against the
unchanged proved baseline; both collections and their failures are retained.
Each of two runs retains 160 paired samples after 12 warmups, alternating
the native/snap order. There is no retry-until-pass or minimum-only selection.
Every sample traverses all 64 blocks; output is allocated before timing.
The raw measurement includes the initialized native context and FFI call, but
excludes frame parsing, CRC, allocation and network scheduling. It does not
establish whole-message parity.

The reported ratio is snap time divided by candidate time. The 95% interval is
a deterministic percentile bootstrap of the paired geometric-mean ratio:
adjacent groups of eight samples are resampled 4,000 times to retain short-term
timing correlation. The central 95% spread of individual ratios is also retained.
Every input class, CPU and run must have interval lower bound at least 0.98.
Intervals describe each measured environment, not every possible CPU and not
a simultaneous confidence guarantee over all classes. Any failure is reported.

Validation precedes measurement: systematic offsets/lengths/capacities, 48,000
mutations and random malformed inputs against the unchanged proved decoder,
plus 57,204 calls with read-only input and inaccessible pages at both ends of
input/output. CRC checks cover 16 alignments, all lengths 0–1023 and larger
boundary lengths against snap. The collector also rejects external implementation
calls and checks the object-code opcode inventory: decoder instructions belong
to the pinned model's existing operations, and CRC32 is isolated to the hardware
probe. Opcode eligibility is not an operand/encoding/refinement proof. These are
tests, not all-input proofs.

The `Manual receive speed prototypes` workflow runs measurements only on
workflow_dispatch. A pull-request event registers the workflow and prints a
notice; its measurement matrix is explicitly skipped on that event. This
preserves #4's decision to keep costly investigations off ordinary PR checks.
Existing proof and performance regression gates remain unchanged.
