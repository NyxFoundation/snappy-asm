---
title: CRC32 instruction extension proposal
last_updated: 2026-12-31
tags:
  - crc32c
  - kraken
  - design
---

# CRC32 instruction extension proposal

Fallback only: Kraken `0ed346cb` has `pclmulqdq`, and
[folding with it](clmul-receive-plan.md) meets the speed condition without a new
instruction.

This is a proposal before any change to Kraken. Only unproved C performance
probes exist. No upstream issue, pull request or message has been sent.

## Specification and trusted boundary

Use Intel SDM Volume 2A, order 253666-093US, September 2026, CRC32 pages
3-205–3-207, as the primary architectural definition:
[official versioned PDF](https://cdrdv2-public.intel.com/929353/253666-093-sdm-vol-2a.pdf#page=323).
The instruction accumulates reflected Castagnoli CRC from the low 32 bits of
its destination; the result is 32 bits, with zero upper bits for a 64-bit
destination. Source widths are 8/16/32/64 in the documented legal combinations.
Flags are unchanged. It requires CPUID leaf 1 ECX bit 20 and faults if absent.
Initial/final complementation and Snappy masking are separate algorithm steps.

The pinned Kraken `58b530af382b0739e72531ff0a153f284b792873`
contains no CRC32 constructor, semantics or parser support. Adding a constructor
and mathematical transition expands the architectural model trusted by machine
proofs. Kernel checking cannot prove that this model matches silicon; official
specification review and independent hardware tests remain external evidence.

## Required work before a proved backend

1. Add typed legal source/destination forms to `X64/Syntax.lean`, parser and
   AT&T/Intel printers. Initially exercise byte and quadword forms used by the
   backend, while rejecting illegal forms explicitly. No silent default case.
2. Define an independent bit-vector accumulator in `X64/Semantics.lean`, preserving
   flags and all unrelated state, using the existing register and memory access
   operations. Document the SSE4.2 execution-domain requirement in the call
   contract; the current State has no CPU-feature model. A new feature/fault model
   would be a separate larger change, not an implicit claim in the theorem.
3. Prove equivalence of that accumulator to the existing reflected byte-step
   CRC-32C specification, then prove multi-byte accumulation, zero extension,
   memory preservation and the Snappy initial/final/mask composition. Prove the
   three-chain combine tables implement appending 256 zero bytes; table generation
   in this experiment is only a tested calculation, not the future proof.
4. Add WP rules and prove loop totality, exact checksum, bounds, SysV return and
   table ownership. Repeat exact theorem-type, concrete-state/non-vacuity,
   kernel replay, deterministic emission and linked-code/data audits.

For hardware correspondence, compare a simple independent bit-at-a-time model
against GCC and Clang assembled register and memory forms on Intel and AMD.
Include all 256 byte inputs with fixed and random accumulator seeds, basis bits
for each width, zero/ones and random data, low/high destination halves, unaligned
memory, guard pages, and flags/other-register canaries. Test encoding bytes
against disassembly and illegal-form rejection. Full buffer tests must include
known CRC vectors, 0–7-byte tails and all multi-chain boundaries. Deliberately
change a polynomial bit, byte order, zero extension and a linked table byte and
require the corresponding tests/audits to fail. This is not an exhaustive
silicon proof; it supplements the reviewed architectural model.

## CPU selection and maintenance recommendation

Keep the existing fully implemented table backend as an explicit software
backend. Detect SSE4.2 once in Rust and select the hardware entry only when
supported; never speculatively execute it on another CPU. Force each dispatch
branch in tests. SIMD OS state is not used by the scalar CRC instruction, but
the feature check remains mandatory. An unsupported CPU must use the software
implementation, and its receive-path performance must still pass before Verity
adopts the library. No claim of that parity is made by this experiment.

For development, carry an isolated Nyx-owned Kraken branch at an exact commit,
with a small reviewable instruction patch and separate model tests. Prefer
eventual upstream maintenance after explicit owner authorization; no upstream
submission is authorized now. The consumer must retain the exact fork pin until
the same reviewed change is available upstream. Do not mix unrelated instruction
changes into the pin update.

The scalar instruction is a contained model extension; a full proved three-chain
backend is a larger step because it also needs combine-table, loop and memory
proofs. Hardware speed alone is insufficient for adoption: raw decoding and
whole-message receive must independently meet their performance conditions.
