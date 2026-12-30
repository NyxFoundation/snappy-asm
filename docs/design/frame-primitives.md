---
title: Frame primitives ABI and verification contract
last_updated: 2026-12-31
tags:
  - snappy
  - kraken
  - abi
  - verification
---

# Frame primitives ABI and verification contract

## Delivered unit

Three scalar x86-64 Linux ELF leaves implement u24 little-endian read/write
and Snappy's masked CRC-32C. Every finite byte list representable by a u64
length is covered by the CRC theorem; the input need not be a valid Snappy
stream. These are primitives, not a frame parser or block codec.

Call the symbols in `include/nyx_snappy.h` with a pointer in RDI to a context
of 32 initialized u64 words (256 bytes, eight-byte alignment). Offsets are
zero-based word indices. Only words 10, 11 and 12 may change. RAX equals the
status in word 10. Other words and all unrelated memory are preserved.

| Symbol suffix (prefix `nyx_snappy_v1_`) | Inputs | Results in words 10/11/12 |
| --- | --- | --- |
| `read_u24_le` | 10: pointer to exactly three readable bytes | `0 / value / 3` |
| `write_u24_le` | 10: any u64 value; 11: pointer to three writable bytes | below 2^24: `0 / 3 / 0`; otherwise `1 / 0 / 0` |
| `masked_crc32c` | 10: input pointer; 11: byte length | `0 / zero-extended masked CRC / original length` |

The reader accepts all 2^24 byte triples. The writer rejects every value
above `0xffffff` and leaves all three output bytes unchanged on rejection.
Successful writes are exactly three bytes. CRC uses reflected Castagnoli
`0x82f63b78`, initial/final XOR `0xffffffff`, then rotate-right 15 and addition
of `0xa282ead8` modulo 2^32. Empty input returns `0xa282ead8` and never
dereferences its input pointer; null is allowed in that case.

The caller owns valid addressable buffers of the stated sizes. Context,
input/output and return cell must be disjoint. No concurrent mutation is
allowed. Physical spans must not wrap the address space. Even an overflowing
writer call requires the three-byte output span; a short buffer is a caller
error, not a checked wire-data error. The leaves do not allocate, retain
pointers or use stack scratch. Standard SysV entry alignment and cleared DF
are required. There is no fallback implementation.

## Proof coverage

| Theorem | Claim |
| --- | --- |
| `Frame.U24.readU24_spec` | Total machine refinement for every three-byte input; exact value, result words, unchanged input/frame and SysV return |
| `Frame.U24.writeU24_spec` | Total refinement for every u64; exact output or explicit rejection, preserved output on error, frame/context and SysV return |
| `Frame.Crc.maskedCrc32c_spec` | Total refinement for every stated input length; exact masked CRC and count, unchanged input/frame and SysV return |
| `Frame.context_preserved` | All context words except 10–12 remain unchanged |
| `Spec.readU24_bound`, `Spec.u24_roundtrip` | u24 range and successful encode/decode identity |

Machine theorem names have prefix `SnappyAsm.X64`; pure theorems have prefix
`SnappyAsm`. The proofs use Kraken's inductive `Eventually` and finite-list
induction, so they include termination rather than only a conditional return
claim. No successful decoding assumption is used. Memory predicates keep
the input and arbitrary disjoint frame exactly unchanged; the return cell
becomes owned stack memory as prescribed by `SysV.Ret`.

Assumptions are valid `WellFormedLayout` for the concrete `Program`, the
specified memory ownership, and SysV call state. The standard logical axioms
`propext`, `Quot.sound` and `Classical.choice` are the only permitted proof
dependencies. The audit examines all imported `SnappyAsm` declarations,
including private definitions/instances, and rejects new axioms and admissions.
Arithmetic uses kernel-checked lemmas; no native-evaluation proof axioms are
accepted. Five negative controls test the audit itself.

Kraken models the integer callee-saved registers, stack and DF; its SysV model
does not cover MXCSR or x87 control words. Hardware probes check those as well
as RBX/RBP/R12–R15, RSP and DF. This additional evidence is testing, not a
formal extension of the machine model.

## Released assembly and evidence

`EmitMain.lean` prints the exact three `Program` definitions used in the
theorems through pinned Kraken `toATT`, adding only ELF metadata. The release
files in `asm/x86-64/generated` and the header have committed SHA-256 hashes.
`scripts/check_generated.py` emits twice and compares both outputs byte for
byte with the committed files and manifest. This detects stale/tampered
artifacts; it is not a formal proof of the printer or assembler.

CI builds every final theorem, audits declarations and negative controls,
checks pins and generated artifacts, and assembles/tests with both GCC and
Clang. Each compiler runs all 16,777,216 u24 values in both directions,
10,192 full-u64 boundary/random writer cases, 78 guard-page/ABI cases, and
1,342 CRC comparisons against executable Lean. The 1,341 nonempty CRC inputs
also match the checksum extracted from `snap` 1.1.2's actual frame encoder.
Empty CRC has an explicit known-answer check. The corpus includes 65,536-byte
blocks, all single bytes, deterministic random data, zeroes and `0xff` data.
Eight native mutations must fail (read/write overrun, overflow, polynomial,
mask, CRC overread, context and callee-saved clobber). Guard pages surround
context and buffers at both ends; CRC input is read-only.

The trusted base remains Lean's kernel, Kraken's ISA/memory/layout model,
the protocol specification, printer, assembler/linker, loader and hardware.
Native testing supplies evidence for the unproved artifact/toolchain bridge.
CRC is an error-detection checksum, not authentication. No cryptographic
security or performance claim is made.

## Provenance and integration boundary

Architecture follows only NyxFoundation/goldilocks-asm at
`bc925c1a35a77a0c6babf1a7dde0df4e81d3f900`. Generic machine-step/ownership
helpers and the ABI probe were adapted from NyxFoundation/p2p-asm work at
`377ebb03a302ef91289a1075ccac13d18e0af80b`; the initial u24 development was
saved locally as `de01373` before moving to this repository. No bitminetech
asm-snappy source or proof is used. New CRC programs and proofs are Nyx work.

No Verity receive path or p2p-asm/codec-asm dependency is changed by this unit.
Rust remains responsible for async I/O, allocations and limits. Verity's
compression remains Rust per the owner's decision; adopting a future asm
compressor requires separate authorization. Next units follow the
[implementation plan](plan.md), with malformed block rejection and exact
framed-stream consumption made explicit before integration.
