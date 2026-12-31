---
title: Raw Snappy block ABI and verification contract
last_updated: 2026-12-31
tags:
  - snappy
  - contract
  - verification
---

# Raw Snappy block ABI and verification contract

The owner approved this contract on 2026-12-31. Implementation stacks on
snappy-asm #2 at `86a0a08b587882f64c01b9575b3694ab49b391b5`.
Consumer integration is a later unit; this contract does not itself change
either Verity receive path.

## Format and reference evidence

The normative format description is Google's
[`format_description.txt`](https://github.com/google/snappy/blob/946606459314e55d029c85f9a8c46f8809467f0f/format_description.txt)
at `946606459314e55d029c85f9a8c46f8809467f0f`. It explicitly describes itself
as an informal description; this PR supplies an executable, precise
specification of its acceptance and rejection rules. The document specifies
wire encodings and backreference restrictions, not an API's error-buffer
contents or allocation policy.

Reference implementations are `snap` 1.1.2 (crate SHA-256
`199905e6153d6405f9728fe44daace35f8f837bbf830bb6e85fbd5828709a886`)
and Google Snappy built from that exact commit. They are test oracles, not
architecture or proof sources. The architecture reference remains
goldilocks-asm; no bitminetech asm-snappy code or proof is used.

Local source inspection and 39 directed native cases confirm:

| Case | snap 1.1.2 | Google Snappy |
| --- | --- | --- |
| Empty input, length-only query | Accepts length zero | Rejects |
| Empty input, full decode | Rejects | Rejects |
| Empty block encoded as `00` | Accepts | Accepts |
| Nonminimal length varint, at most five bytes | Accepts | Accepts |
| Six-byte varint or fifth-byte value above 15 | Rejects | Rejects |
| Nonminimal extended literal lengths, one through four bytes | Accepts | Accepts |
| Zero/out-of-range backreference, truncated tags/lengths | Rejects | Rejects |
| Overlapping copies, including period three | Correct repeated output | Same output |
| Copy-4 offset 32,769 | Accepts | Accepts |
| Declared length mismatch or trailing bytes | Rejects | Rejects |
| Insufficient output capacity | Rejects before modifying output | Same |
| Truncated literal `02 04 41` | Rejects, output unchanged | Rejects after writing `41` |
| Invalid copy after a short literal with room for a fast store | May write beyond the completed literal within declared output | Different partial writes |

For the last row the exact input is
`40 00 41 01 00 00 01 02 03 04 05 06 07 08 09 0a 0b 0c 0d 0e 0f`,
with capacity 80 and the output initialized to `aa`. snap modifies bytes
0–15 before rejecting offset zero; Google modifies only byte 0. Neither
reference promises a portable exact failure buffer. Differential tests must
compare successful bytes and acceptance, not require identical error buffers.
The directed cases are committed in `tests/x86-64/block_cases.py`. The native
suite compares 85,164 cases against both references, checks the completed tags
and the untouched bytes against an independent byte model, and compares 2,573
cases with the executable Lean specification. `block_check.py` deliberately ignores the
references' unspecified error buffers.

## API and acceptance rules

Two allocation-free entries use the existing 32-word family context and SysV
ABI. Context, input, output and caller-owned frame are disjoint. Every span is
valid for its advertised length; null/unused zero-length pointers are allowed
when no byte is accessed. Rust owns allocation and resource limits.

1. `block_length`: input pointer/length in context words 10/11; output status,
   declared length and header width in words 10/11/12. On invalid header,
   return status 1 and zero result words. The function reads at most five
   bytes, never validates tags, never allocates and never writes input.
2. `decompress_block`: input pointer/length in words 10/11 and output
   pointer/capacity in words 12/13. Return status, produced bytes and committed
   input length in words 10/11/12. Preserve other context words. Status 0 is
   success, 1 is malformed input and 2 is insufficient capacity. RAX equals
   status. Only success commits input length; rejection returns zero there.

The length preamble contains one through five little-endian base-128 groups,
with value at most `0xffffffff`. A fifth byte with continuation set or data
above 15 is invalid. Accept nonminimal encodings within that bound. Empty
input is invalid even for the length-only entry; `00` is the valid empty
block. This deliberately avoids snap's length-query-only empty-input special
case while preserving full-decode acceptance.

Decode the four tag forms exactly:

- Literal: upper six tag bits below 60 encode length minus one directly;
  otherwise they select one through four little-endian bytes of length minus
  one. Accept nonminimal widths. Compute the added one in a wide integer;
  `0xffffffff + 1` is 2^32 and cannot fit any valid declared output length.
- Copy-1: length 4–11, offset from the tag's top three bits and the next byte.
- Copy-2/4: length 1–64, little-endian 16-/32-bit offset after the tag.
- Every offset must be positive and at most the number of bytes already
  produced. Copy sequentially from the evolving output, giving periodic
  repetition when length exceeds offset. Do not impose a 32 KiB offset cap.

After a valid header, check declared length against capacity before examining
or writing any tag. Malformed header therefore takes precedence over capacity;
insufficient capacity takes precedence over malformed body data. Each tag
must fit both the remaining input fields/payload and declared output space.
At the end require both complete input consumption and output length exactly
equal to the declared length. There is no concatenated-block or prefix-success
mode. The framing adapter supplies an exact raw-block span, so the raw entry
does not read into the following req/resp chunk.

## Rejection-buffer policy

A rejected block keeps the output of its completed tags at the front of the buffer, and
their length is returned as produced bytes with a zero committed input length. The bytes
between them and the declared length are unspecified: the decoder may have written past a
tag there. Every byte from the declared length on keeps its entry value, whatever the
result. A bad header or insufficient capacity leaves the whole output unchanged and
reports zero produced bytes. If EOF reveals that the declared length was too large, or
trailing bytes follow a complete output, the block is rejected in the same way.

Success leaves no room between the two: the produced bytes are the declared length, so
the whole buffer is determined (`DecodedOutput.exact`).

The caller must discard output on every rejection. The safe Rust API returns only an error
then, never a buffer or partial bytes.

The first releases kept every byte after the completed tags. The owner allowed this
relaxation on 2026-12-31 if writing past a tag made decoding substantially faster. It does:
[block-performance.md](block-performance.md#fast-path) has the numbers before and after.
Comparisons with the two references cover acceptance and successful bytes, not the
contents of a rejected buffer.

## Proof, delivery and performance obligations

Prove total termination and exact results for every input byte list satisfying
only memory/layout/ABI assumptions, including every rejection path. Preserve
input, output tail, arbitrary disjoint caller memory, unaffected context and
SysV state. No successful-decoding precondition, `sorry`, new axiom or native
evaluation axiom is permitted. The final types, concrete nonempty calls,
certified export registry, source/release inventory and kernel replay all
extend the existing mandatory audits.

Keep the internal proof stages visible: bounded preamble/tag parsing, literal
and overlapping-copy loops, then total block composition. All are part of the
new block unit; no unimplemented production entry or Rust fallback is shipped.
The length-only entry proves cap inspection can precede output allocation.
Emit the proved Programs deterministically, compare all artifacts/hashes, and
run GCC/Clang differential, mutation, guard-page and SysV tests in CI.

The owner revised the speed acceptance contract on 2026-12-31. For decoded
blocks of at least 4,096 bytes, require at least 0.4 of pinned snap 1.1.2's raw
decompression throughput on the same host and inputs. For smaller blocks,
require native minus snap latency of at most 50 ns per call, recording the
signed difference rather than gating on a ratio. Both include the ABI and
full context-initialization overhead; partial initialization is not adopted.
Use alternating 400-pair measurements with reversed starting order as in the
CRC gate. Each sample visits 64 distinct blocks sequentially four times;
repeating one block is not an acceptance test. Test pinned Google text, lists
and binaries at 4 KiB and 64 KiB, synthetic signature-heavy SSZ-shaped blocks,
votes and 46 KiB columns, incompressible sizes, and short-period repetitions.
These synthetic SSZ inputs are not consensus vectors or captured network data.
Check output equality before timing and require each class/round to meet its
size-selected criterion. The former all-size 0.5 gate and its failed Intel /
marginal EPYC 9V74 runs remain documented, not reclassified as old successes.
The pinned original byte-tail artifact `dcfb327` is a negative speed control:
at least one of its varied text conditions must still fail the revised gate.
Retry only a failing round once and retain both attempts. Report a persistent
failure with its cause before accepting any lower performance level.
No hardware-independent speed theorem is claimed; malformed-input throughput
has no new acceptance gate.

The later Rust crate and framing adapter must be independent of libp2p and
branch-specific code, reusable on both Verity `orb-devnet-1` and `pq-devnet-5`.
Both retain Rust compression. Framed stream identifiers, skippable chunks,
CRC checks, aggregate/block caps and exact next-chunk stopping remain a
separate integration unit. Compression begins only after its ratio and
proof-scope contract is agreed.

Varied-corpus measurements, methodology, rejected candidates and the
short-offset before/after comparison are in
[block-performance.md](block-performance.md).

## Implementation and proof provenance

The canonical machine contracts are
`SnappyAsm.X64.Block.Length.blockLength_spec` and
`SnappyAsm.X64.Block.decompressBlock_spec`. They quantify over every owned
input/output list, context and well-formed instruction layout, including empty
input, malformed encodings and insufficient capacity. The decoder's result is
`SnappyAsm.Spec.Block.decode`. The output buffer satisfies `DecodedOutput`: it starts with
the completed tags and is unchanged from the declared length on. After success it equals
`outputBuffer`, the decoded bytes followed by the old rest. Only ordinary memory/layout/SysV
premises occur; neither theorem assumes a valid compressed block or a successful return.
The decoder's caller also owns the linked table of tag bytes, as for the CRC entries.

### Fast path

Every tag starts at the label `loop`. When at least 80 input bytes and 80 bytes of declared
output are left, a 2 KiB table gives the tag's length, the part of its offset it holds and
a mask for the bytes after it. Three kinds of tags are then taken whole:

| Tag | Work |
| --- | --- |
| Literal up to 60 bytes, or a copy at least 16 bytes back | Source and next tag are chosen by two conditional moves; 32 bytes are copied, or 64 when the tag is longer than 32 |
| Copy one byte back | The last byte is written 64 times |
| Literal with a one-byte length, given 288 bytes on both sides | 128 bytes are copied, or 256 when it is longer than 128 |

Every other tag, and every tag near an end of the block, goes to the path below, which
writes exactly its bytes and rejects what is invalid. The fast path never rejects.

It uses RBX and R12 to R15 besides the caller-saved registers. They wait in XMM1 to XMM5
while the block is decoded, so no stack is used, and come back on both ways out
(`Park.lean`). `tagFields_literal`, `tagFields_copy` and `other_tag` relate the table to
`readTag` for all 256 tag bytes. `chunks_exec` proves the copying of any run of bytes in
steps of sixteen; the literal, the pattern copied from the output and the repeated byte are
instances. `fast_round` puts the kinds together, and `body_loop` runs either path for each
tag, by induction over the remaining input.

### Path for single tags

Literal copying uses eight unaligned 16-byte SSE2 moves per 128-byte group,
then scalar words. Final spans of 8–15 bytes use overlapping first/last 8-byte
moves; spans of 4–7 use first/last 4-byte moves, and spans of 2–3 use
first/last 2-byte moves. Zero or one remaining byte finishes directly, without
re-entering a byte loop. All reads and writes stay within the current tag.
`movdqu` uses baseline x86-64 SSE2 and caller-save XMM0, with no extra memory
alignment or CPU feature predicate. The System V ABI's caller-save rule is
specified in the [AMD64 ABI](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/master/x86-64-ABI/low-level-sys-info.tex).
The internal `wordSaved`, `copySaved`, `bodySaved`, and `abiSaved` projections
erase the vector registers in use. Other leaves retain their stronger internal vector-preservation projections.
`VectorMemory` proves the legacy SSE2 load/store steps directly from Kraken;
`Overlap` proves the two-store coverage and backreference suffix identity.
Backreferences use 8-byte loads only when their effective offset is at least
8. For offsets 2–7, eight sequential bytes seed a larger period that is a
multiple of the original offset; the periodic-copy theorem proves equality
with the original evolving-output specification. Offset 1 broadcasts the last
byte to a word. Every one of these writes exactly its validated tag length, including
the tail.

The five-byte preamble machinery under `Block/Length/` adapts Nyx's own
`asm/x86-64/Libp2pAsm/X64/Varint/` at public p2p-asm commit
[`348a46ccd65e8f9c8113d1f89df7f54d0b882027`](https://github.com/NyxFoundation/p2p-asm/tree/348a46ccd65e8f9c8113d1f89df7f54d0b882027).
Adapted files are `Program.lean`, `VarintArithmetic.lean`, `VarintStep.lean`,
`VarintProof.lean`, `Initialize.lean`, `Frame.lean`, `Return.lean`,
`Epilogue.lean`, `Model.lean`, `Body.lean`, `Correctness.lean`, and `Bounds.lean`.
They change namespaces and replace ten-byte/u64 limits with five-byte/u32
limits. The new `CoreLayout.lean` records the shared header instructions so
the same proved loop applies to both released Programs. The standalone
header and complete decoder still have separately audited final contracts.
Other raw-block specifications and proofs were written for this unit.
The initial goldilocks-asm/common-step provenance remains in
[frame-primitives.md](frame-primitives.md#provenance-and-integration-boundary).

The model/printer/assembler/linker/loader trust boundary is that of the CRC entries,
including the premise that the linked table holds the emitted bytes. There
is no instruction extension beyond SSE2 and no proof axiom.

### Definitions under the contracts

A final theorem can promise less without its text changing, when a definition it names gets
weaker. `scripts/contracts.lock` therefore holds a hash of every declaration of this repository
that a final statement or an audited contract reaches, for all seven entries: specifications,
programs, `ProcSpec`, `writable` and everything they use. `Audit.lean` collects them from the
elaborated theorems, and `check_contract_lock.py` fails when one is changed, added or removed.
The definitions of Kraken and Lean are fixed by the revisions in the same file. After a
deliberate change, `check_contract_lock.py --write` renews the file, and its difference shows a
reviewer which definitions moved.

The check is itself checked. Each of the 194 declarations is weakened in turn, a proposition to
`True` for example, and the comparison has to name it. For every entry, one definition is also
weakened in its source and compiled; four of these seven pass the rest of the audit.

All repository definitions have to live in modules named `SnappyAsm`; `check_audit.py` refuses
Lean files elsewhere, which the lock would not cover. The lock guards against mistakes. A change
made to deceive it, for example a definition that shadows a function `Audit.lean` calls, is not
excluded, because Lean code can run anything while it is checked. That is left to review.

### The assembly is the proved program

The emitter is compiled Lean, and `implemented_by`, `extern` or `csimp` can exchange what runs
without changing what a definition means. So the emitter is not trusted. `scripts/Emitted.lean`
reads each committed `.s` back, and the kernel computes that its lines are the printed directives
of the program in the proved registry, table bytes included. The kernel does not know compiled
code. What stays trusted is Kraken's printer as the meaning of a directive, and the assembler.
`check_emitted.py` runs this for all seven files, and changes operands, table bytes, lines and
names to see them rejected. One control prints another program behind `implemented_by`.

Kernel replay independently checks all owned compiled declarations and the
freshly compiled contract audit, including the concrete nonempty length and
block calls. Audit negative controls remove or weaken both new final theorems,
empty shared call/frame predicates, and register an unproved emitted Program.
Generated artifacts come only from the certified source registry, including
both entries; all Programs are printed twice and checked against the
committed manifest. GCC and Clang tests use read-only input, guard pages at
both ends of all spans, all eight input/output/context boundary placements,
canaries, SysV probes, and eighteen decoder mutations. Blocks of 160 tags of every kind,
valid, cut and corrupted, and tags at every distance from either end exercise
the fast path and each of its guards.

Reproduce the new checks after the README's proof/build steps:

```sh
python3 tests/x86-64/build_google.py /tmp/snappy-google-reference
python3 tests/x86-64/block_check.py --cc gcc --google-library /tmp/snappy-google-reference/build/libsnappy.so
python3 tests/x86-64/block_check.py --cc clang --google-library /tmp/snappy-google-reference/build/libsnappy.so
python3 tests/x86-64/block_benchmark.py --cc gcc
```

The reference builder requires a fresh path. Both references are used only in
tests. The future Rust adapter must call the length entry, enforce its resource
cap before allocation, then discard the output buffer on every decode error.
It must supply exactly one framed raw-block span so later req/resp bytes remain
unread. Framing and the shared consumer crate remain separate deliveries.
