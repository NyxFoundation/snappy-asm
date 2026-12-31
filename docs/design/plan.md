---
title: Snappy implementation and verification plan
last_updated: 2026-12-31
tags:
  - snappy
  - kraken
  - verification
  - integration
---

# Snappy implementation and verification plan

## Scope and architecture

Build standalone Snappy primitives, raw block decompression, framing, and
eventually compression. Initial target: x86-64 Linux GNU, System V AMD64.
Lean 4.37.0 and Kraken `731afe19bf6296926bd1e38f134975c8498fdbfd` are pinned.
The only design reference is goldilocks-asm at
`bc925c1a35a77a0c6babf1a7dde0df4e81d3f900`: write an executable specification,
represent instructions as a Lean `Program`, prove total refinement in Kraken's
small-step semantics, and print that exact program as deterministic assembly.
The copied common files and their public source commit are listed in the
[frame primitives provenance](frame-primitives.md#provenance-and-integration-boundary).
No bitminetech asm-snappy implementation or proof is incorporated.

Use the family name `SnappyAsm`, `lean/SnappyAsm/Spec` for pure specifications,
`asm/x86-64/SnappyAsm/X64` for programs and machine proofs, `include` for the C
ABI, `asm/x86-64/generated` for release assembly, and `tests/x86-64` for hardware
comparisons. Keep the pinned dependency untouched. The existing family context
is 32 u64 words, passed in RDI; each leaf defines inputs and its three result
words explicitly. Fixed buffer sizes, span lengths and alias restrictions are
caller preconditions. Check invalid wire data explicitly within those spans.

## Units, size and confidence

Estimates are planning ranges in engineer-days, including proof debugging and
native/CI evidence, not completion promises. Split large units further when
their proof obligations can be independently reviewed.

| Order | Unit and required result | Size | Confidence |
| --- | --- | --- | --- |
| 1 | u24 LE read/write and masked CRC-32C, exact bytes/results for all values and finite byte lists, total execution, frame preservation, SysV return | 3–8 days | High; straight-line access and a byte-loop invariant |
| 1b | CPU-independent table CRC, table/spec correspondence and the same all-input result, termination, memory and SysV guarantees | 4–10 days | Moderate; slicing algebra, table ownership and hardware throughput need evidence |
| 2a | Raw Snappy preamble, tags, literal length fields, bounded input/output cursor primitives | 4–8 days | High/moderate; every malformed prefix and integer boundary |
| 2b | Literal copies and copy-1/copy-2/copy-4, including overlapping backreferences | 6–15 days | Moderate; initialization, overlap, offset and capacity invariants dominate |
| 2c | Full raw block decoder and exact input/output consumption | 5–12 days | Moderate; compose leaves and prove decreasing fuel plus all rejection paths |
| 3a | Frame headers, identifier/type handling and checksum validation | 4–8 days | High/moderate after unit 1 and block decoder |
| 3b | Full framed reader with declared output length, aggregate/per-block limits, and stopping before the next req/resp chunk | 7–15 days | Moderate; protocol contract and stream-boundary proof must be explicit |
| 4 | Raw/framed compressor after a separate ratio and proof-scope contract | Estimate after design decision | Uncertain; search/hash-table correctness and useful compression are separate obligations |

Unit 1 is necessary regardless of the eventual Rust framing adapter or block
decoder API. Writing u24 rejects values above `0xffffff`; it never truncates
silently. CRC specifies reflected Castagnoli polynomial `0x82f63b78`, initial
state and final XOR `0xffffffff`, Snappy rotate-right 15 plus `0xa282ead8`
modulo 2^32. Empty input is included. A scalar implementation is sufficient
for the first proof; no hardware CRC extension is assumed.

Unit 1b precedes block decompression and consumer integration. The scalar
baseline measured about 142–146 MB/s on a Ryzen 9 8945HS. Integration requires
at least half the throughput of pinned `snap` 1.1.2's CPU-independent slice-16
CRC on the same host, buffers, call sizes and measurement procedure; its
review baseline was approximately 6,000 MB/s, giving a target of 3,000 MB/s.
Report CPU/compiler versions, 64 KiB calls over 10 MiB, 400 measured alternating
pairs after eight warmup pairs, the fastest runs and dispersion, and repeat
with the starting order reversed. Keep hardware-CRC
dispatch disabled for the reference. If the target is missed, report the
measurement and cause to the owner before accepting the unit or integrating.
Prove table entries from the bitwise specification or check their calculation
in the kernel. Explicitly account for constant-table memory in the contract;
do not assume successful input decoding or silently weaken frame preservation.

Unit 1b implements slicing-by-16 with two independent eight-byte accumulators
and a byte tail. Its 16 KiB table is calculated in Lean and explicitly owned
in the machine contract. Linking those bytes at the resolved RIP-relative
address remains a documented trust boundary, checked on GCC/Clang PIE and
shared libraries. The pinned local comparison passed both rounds at 0.75 and
0.73 times the software reference (3.1–3.2 GB/s versus 4.2–4.3 GB/s); see
[measurement and reproduction](crc-performance.md). CI enforces the same
relative gate. Consumer integration remains a later unit.

Unit 2's [approved raw block contract](block-decompression.md) includes a
length-only entry for cap checking before allocation, all four tag forms,
exact full-block acceptance and an explicit rejection policy.
Its benchmark uses alternating 400-pair measurements. The owner revised the
performance contract on 2026-12-31: decoded blocks of at least 4,096 bytes must
reach 0.4 of pinned snap's throughput; smaller blocks may add at most 50 ns per
call (native minus snap). The previous all-size 0.5 gate failed on some Intel
hosts and left less than 5% margin on EPYC 9V74; those measurements remain in
[the record](block-performance.md). Partial context initialization is rejected;
the real benchmark and consumer continue initializing the full context.
Each sample visits 64 distinct blocks in sequence, including pinned Google
text/list/binary fixtures at 4 KiB and 64 KiB, synthetic signature-heavy SSZ
blocks/votes/46 KiB columns, incompressible input, and short-period repetitions.
Only a failing round is retried once; both attempts remain in the log. The
caller must discard all error output; the safe Rust adapter must not return it.
The owner allowed writing past a tag only with documented before/after timings and a
matching error-contract update, preserving the declared-length boundary and every
successful-output guarantee. The decoder's
[fast path](block-decompression.md#fast-path) does this.

Unit 2 now delivers both `block-length` and `decompress-block`, with the full
all-input machine proofs composed from stages 2a–2c in a single stacked PR.
The native implementation uses bounded 128-byte SSE2 literal groups, overlapping
8-/4-/2-byte literal and wide-copy tails, direct singleton completion, ordinary word
backreferences, a proved periodic expansion for offsets 2–7, and a repeated-byte
word fill for offset 1. A fast path in front of these takes most tags of a long block.
Independent raw references, native guard/ABI tests and the two
public contract certificates are mandatory CI checks. Complete framing and
consumer integration remain subsequent units.

## Verification contract for every delivery

For all inputs satisfying explicit memory, layout and ABI preconditions, prove
termination, exact specification result (including rejection), bounds on every
read/write, preservation outside declared output/context/stack ownership,
and the System V return. A validity assumption may cover addressability; it
must not assume that untrusted compressed bytes decode successfully. Separate
partial-output-on-error policy from success output and document both.

Audit every `SnappyAsm` declaration, including private definitions and
instances. Allow only `propext`, `Classical.choice`, and `Quot.sound`; reject
new axioms and admissions. Negative controls must show the audit detects each
class. The audit independently spells out each released Program's complete
final theorem type and rejects its deletion or weakening. Apply every final
theorem to a concrete satisfying state and reject empty shared ownership/call
or frame predicates. The expected released assembly inventory comes from the
same source entrypoint registry used by the emitter, which must equal the
ordered list of independently typed certificates for those exact Programs.
Reject unregistered assembly sources anywhere in the repository. Recheck all
owned modules and audit applications with `leanchecker`, including a negative
control that inserts a false theorem while kernel checking is disabled.
Every library Lean
source must occur in the imported environment; the source inventory permits
only the separately built emitter, oracle and audit as non-library entrypoints.
Build all final theorem modules in CI. No threshold or exclusion is
weakened to admit a new unit.

Emit assembly twice from the proved program, compare both with the committed
artifact and its SHA-256, then compile with GCC and Clang. Compare native
results with executable Lean and independent reference implementations; test
canaries, guard pages, overlap boundaries and ABI preservation. Include
mutation negative controls. Hardware tests connect the model/printer/toolchain
to tested processors; they are not a substitute for the all-input proof.
The trusted base still includes Lean, Kraken's ISA model, assembler/linker,
loader, and the correctness of the chosen protocol specification. No
consensus-spec vector suite is added to CI.

## Repository and consumer relationships

`snappy-asm` depends on Kraken, not on p2p-asm or Verity. It owns standalone
Snappy specifications and x86-64 programs. p2p-asm retains protocol/state-machine
work and may consume pinned Snappy leaves; avoid a dependency cycle. The Nyx
machine-step helpers already developed for p2p-asm can be reused with provenance,
without importing p2p protocol or WOOF dependencies into this library.

codec-asm `60bbd9a3fc2943774c654fd00e481e5b284c2387` already has a raw Snappy
specification and RV64 code. Its decoder covers literals and backreferences;
its encoder is literal-only. Those RV64 routines have differential evidence,
not full machine refinement. Leave that repository and its RV64 users intact
during this work. Reuse protocol facts or compare implementations where useful,
but never transfer an RV64 test claim into an x86-64 proof claim. A later
deduplication/migration requires its own compatibility and ownership plan.

Verity `orb-devnet-1` and `pq-devnet-5` will both use the same standalone crate
and framing adapter. Keep these independent of libp2p versions and
branch-specific protocol code, so the same integration change can be applied
to both branches. Both keep Rust compression for now. The owner selected asm
decompression; using the eventual asm compressor in Verity requires a new
decision after it exists. Vendor exact audited producer commits and hashes,
build native assembly without Lean in Cargo, and keep Rust's async I/O,
allocation, resource caps and error mapping explicit. No implementation is
hidden behind a Rust fallback. Existing test-only Rust oracles may remain
when their role is documented. Kani proves Rust contracts only; it cannot
claim to execute native assembly.

The receive path is unchanged until the framing adapter scope is authorized.
Before replacing it, settle identifier-only empty messages, repeated
identifiers, skippable/unskippable types, CRC mismatch, 65,536-byte blocks,
aggregate limits, malformed-block behavior, exact successful consumption and
failure consumption. The current Verity reader consumes the ten-byte stream
identifier even for declared length zero. Preserve the next chunk boundary.

## Publication sequence

The owner authorized one initial push to `master` for the skeleton, pinned
build, plan, CI and audit. Every implementation change thereafter is a PR.
Each unit supplies source, proofs, audit and native/CI evidence before being
reported complete. Independent review is assigned separately. Do not merge
or push directly to shared branches after the bootstrap.
