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
input/output and return cell must be disjoint. CRC additionally owns the exact
16,384-byte table at the address of the table label in the same `Program`;
that span is disjoint from the context, input, return cell and arbitrary frame. No concurrent mutation is
allowed. Physical spans must not wrap the address space. Even an overflowing
writer call requires the three-byte output span; a short buffer is a caller
error, not a checked wire-data error. The leaves do not allocate, retain
pointers or use stack scratch. Standard SysV entry alignment and cleared DF
are required. There is no fallback implementation.

The added table premise is an intentional change from the bit-at-a-time
contract. The functional claim is unchanged: every stated input length,
including zero, terminates with `Spec.maskedCrc32c`. Slicing-by-16 uses two
independent eight-byte accumulators, with a byte tail. `Spec.slicing16_correct`
proves the word calculation equals sixteen specification byte steps for every
CRC and both words. Each of the 4,096 table entries is defined by the same
`crcBits` operation; serialization and bounded dword loads are proved, rather
than assumed from a hand-maintained constant table. No CPU feature is required.

Ordinary C/Rust callers allocate the context and input in stack/heap storage;
the linker places this internal hidden table in a nonwritable, nonmergeable
`.text` span. C string literals in `.rodata` also cannot overlap that span.
A Rust adapter can keep its context private and take an ordinary input slice.
These ordinary allocations satisfy the extra disjointness condition. C casts,
unsafe Rust, custom linker scripts or deliberately constructed slices into
code/table storage must satisfy the full contract explicitly. Read-only
aliasing of input with the table is outside this separation contract.

## Proof coverage

| Theorem | Claim |
| --- | --- |
| `Frame.U24.readU24_spec` | Total machine refinement for every three-byte input; exact value, result words, unchanged input/frame and SysV return |
| `Frame.U24.writeU24_spec` | Total refinement for every u64; exact output or explicit rejection, preserved output on error, frame/context and SysV return |
| `Frame.Crc.maskedCrc32c_spec` | Total refinement for every stated input length; exact masked CRC and count, unchanged input/table/frame and SysV return |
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
dependencies. The audit examines every library `SnappyAsm` declaration,
including private definitions/instances, and rejects new axioms and admissions.
CI rejects library Lean files absent from the imported environment and Lean
sources outside the library roots or the explicit emitter/oracle/audit
entrypoints. The audit independently states the three complete public machine
contracts, so deleting a theorem or adding an impossible assumption fails.
Arithmetic uses kernel-checked lemmas; no native-evaluation proof axioms are
accepted. Seventeen negative controls cover five admission/axiom forms, deletion
and weakening of all three final theorems, an unimported module, an
unclassified source file, empty SysV call and caller-frame predicates, an
uncertified emitter entry, and a false theorem inserted with kernel checking
disabled. `Exports.entries` is definitionally equal to the ordered list of
certified names and Programs. Each certificate applies the corresponding
final theorem to an independently spelled full contract parameterized by that
same Program; adding an unproved entry cannot silently expand the release.
The audit also applies every final theorem to a concrete constructed machine
state with nonempty input. This witnesses satisfiable ownership, layout and
return-cell premises, including the CRC table. The model witness uses a valid
synthetic instruction layout; it does not replace the native layout checks.
The empty-predicate controls recompile these constructions against the changed
definitions, so cached witness proofs cannot hide vacuity. Other mutated
modules compile successfully in isolated artifact overlays before the audit
must reject them; the original cache is never overwritten.

CI also runs Lean 4.37.0's `leanchecker` over every current `SnappyAsm` module,
both executables and the complete audit (including its concrete applications).
It replays exported and private declarations through the same Lean kernel;
it is not an independent kernel implementation. Dependencies remain pinned
and trusted. The negative control first passes the ordinary axiom audit, then
fails kernel replay. Replay uses one worker thread to bound peak memory, and
an isolated cache containing only artifacts with current source files excludes
stale experiments without deleting a developer's build cache.
The complete positive replay took 27.2 seconds on the shared Ryzen host;
it runs on every PR in the existing proof job, before native checks.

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
artifacts; it is not a formal proof of the printer or assembler. The expected
`.s` inventory comes from the emitter's entrypoint registry (`emit --list`),
not from the generated directory. Missing and extra release files fail.
The git source inventory also rejects unregistered `.s`, `.S` and `.asm`
files anywhere in the repository, except the explicit ABI test assembly.
Five inventory controls cover missing/extra releases and all three hidden
assembly-source forms.

The table label and data directives are part of that same `Program`. ELF
metadata marks it hidden and gives it the computed length; RIP-relative LEA
addresses it without a dynamic relocation. The function symbol ends at the
table and the table remains in `.text`. `check_table_image.py` extracts all
16 KiB from both GCC and Clang C PIE/shared objects and Rust static-linked PIE
executables built with fat LTO, compares them with
`emit --crc-table`, checks section/segment write permissions and absence of
runtime relocations into or referring to our code/table, and checks the LEA
address. It repeats byte comparison after loading, exercises the CRC in both
link modes, requires writes to fault, and rejects a one-byte corruption of
each of the six linked images. Ordinary runtime startup/libc relocations
outside this image are allowed.

**Trust premise outside Lean:** the assembler/linker/loader install exactly
those table bytes at the address assigned to that label, with the intended
mapping. Kraken's data directives do not initialize data memory, and its
access events do not model OS page permissions. The tests above provide
concrete evidence for this premise; they do not prove the toolchain or loader.

CI builds every final theorem, audits declarations and negative controls,
checks pins and generated artifacts, and assembles/tests with both GCC and
Clang. Each compiler runs all 16,777,216 u24 values in both directions,
10,192 full-u64 boundary/random writer cases, 78 guard-page/ABI cases, and
1,347 CRC comparisons against executable Lean. The 1,346 nonempty CRC inputs
also match the checksum extracted from `snap` 1.1.2's actual frame encoder.
Explicit known answers include empty input, `123456789`, and all five
[RFC 3720 B.4 vectors](https://www.rfc-editor.org/rfc/rfc3720#appendix-B.4),
including the 48-byte iSCSI PDU. The corpus includes 65,536-byte
blocks, all single bytes, deterministic random data, zeroes and `0xff` data.
Eight native mutations must fail (read/write overrun, overflow, slice index,
mask, CRC overread, context and callee-saved clobber). Guard pages surround
context and buffers at both ends; CRC input is read-only.
The public header is compiled strictly as C11 and C++11/14/17/20 with both
compilers. CI actions are pinned to commit SHAs and Rust to 1.97.1; repository
branch-protection settings are unchanged.

The trusted base remains Lean's kernel, Kraken's ISA/memory/layout model,
the protocol specification, printer, assembler/linker, loader and hardware.
Native testing supplies evidence for the unproved artifact/toolchain bridge.
CRC is an error-detection checksum, not authentication. No cryptographic
security claim is made. Reproducible performance checks are documented in
[CRC performance](crc-performance.md). On the measured Ryzen 9 PRO 8945HS,
released assembly achieved 3,115–3,163 MB/s versus the same pinned `snap`
software path's 4,212–4,264 MB/s (73–75%). These are workload/host measurements,
not a proof of throughput on every machine.

## Provenance and integration boundary

Architecture follows only NyxFoundation/goldilocks-asm at public commit
[`bc925c1a35a77a0c6babf1a7dde0df4e81d3f900`](https://github.com/NyxFoundation/goldilocks-asm/tree/bc925c1a35a77a0c6babf1a7dde0df4e81d3f900).
The following files are copied from that commit, with namespace/import paths
renamed from `GoldilocksAsm` to `SnappyAsm.X64`:

| Source under `GoldilocksAsm/` | Destination under `asm/x86-64/SnappyAsm/X64/` | Other change |
| --- | --- | --- |
| `Common/Program.lean` | `Common/Program.lean` | None |
| `Common/Machine/Steps.lean` | `Common/Machine/Steps.lean` | Expose `jcc_step` for composition |
| `Common/Machine/Qwords.lean` | `Common/Machine/Qwords.lean` | None |
| `Common/Machine/StatusFlags.lean` | `Common/Machine/StatusFlags.lean` | None |

The intermediate source was NyxFoundation/p2p-asm at public commit
[`377ebb03a302ef91289a1075ccac13d18e0af80b`](https://github.com/NyxFoundation/p2p-asm/tree/377ebb03a302ef91289a1075ccac13d18e0af80b).
The additional `Common/Machine/Bytes.lean`, `Common/Machine/Arithmetic.lean`
and `Common/Machine/Bits.lean` were adapted from its corresponding common
helpers. `Common/Context.lean` extracts `writeResults` from
`asm/x86-64/Libp2pAsm/X64/Varint/Return.lean`. `tests/x86-64/abi.s` adapts
`tests/x86-64/varint_abi.s` (the probe now accepts a function pointer).
Both source repositories use MIT with Nyx Foundation copyright. New u24 and
CRC programs/proofs were developed for this delivery. No bitminetech
asm-snappy source or proof is used.
Unused common helper lemmas remain to preserve the documented upstream
correspondence; none substitutes for a public entrypoint's complete proof.

No Verity receive path or p2p-asm/codec-asm dependency is changed by this unit.
Rust remains responsible for async I/O, allocations and limits. Verity's
compression remains Rust per the owner's decision; adopting a future asm
compressor requires separate authorization. Next units follow the
[implementation plan](plan.md), with malformed block rejection and exact
framed-stream consumption made explicit before integration.
