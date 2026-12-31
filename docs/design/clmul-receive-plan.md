---
title: Receive with carry-less CRC folding
last_updated: 2026-12-31
tags:
  - design
  - performance
  - verification
---

# Receive with carry-less CRC folding

Kraken defines `pclmulqdq` since December 2026. CRC-32C can be computed with it by folding, so
the model needs no `crc32` instruction; [that proposal](crc32-extension-proposal.md) is
now the fallback. This document records the prototype, its measurements and the proof
plan. Nothing here is proved or shipped.

## Prototype

`merged-foldcopy` is the candidate. One native call receives a message and uses:

- **CRC** (`experiments/receive-speed/crc-clmul.c`): eight 16-byte lanes, each moved 128
  bytes forward by two `pclmulqdq` per step. The lanes are folded into one, whose 16
  bytes go through the proved table step. The last 0-15 bytes use the proved tables too.
- **CRC while copying**: a frame sent uncompressed is copied by the same loop that
  computes its CRC.
- **Decoder** (`decode.c`, `MERGED=32`): literals up to 60 bytes and copies with offset 16
  or more take one path. `cmov` picks source and next tag, so the tag kind is not a
  branch. It always writes 32 bytes, or 64 for a length above 32, inside the declared
  output. On captured envelopes, mispredicted branches were 43% of the earlier
  decoder's time (11.2 us per 64 KiB, 6.4 us when the same block repeats).
- **Buffers**: the Rust adapter no longer clears a buffer that is about to be written.

`clmul_scope.py` runs the disassembled objects through Kraken's own parser. The CRC,
decoder and message objects are all accepted.

### Alignment, short inputs and CPU features

A legacy `pclmulqdq`, `pxor` or `movdqa` memory operand must be 16-byte aligned, in the
CPU and in Kraken. Input is only read by `movdqu`; the checker refuses any other vector
load that is not from the program's own constants.

Folding becomes faster than `snap` between 0.5 and 4 KiB, depending on the CPU; below
that it costs up to about 15 ns more. A Status is 92 bytes and its whole receive falls
from 1.2 us to 0.16 us, so no separate path is planned.

The candidate needs PCLMULQDQ (CPUID leaf 1, ECX bit 1) and SSE2. SSSE3 variants
(`shuffled-*`) were not needed. Without PCLMULQDQ the table version is correct but slower
than Rust on most blocks, so Verity should keep its Rust receive there. The 256-bit form
needs AVX2 and VPCLMULQDQ as well and was measured for reference only.

## Results

Ratio is the time of today's Rust receive over the candidate's, for one message at a
time; the second number is the lowest 95% bound. The condition is a bound of at least 1.

| CPU, data | Block | Envelope with transactions | Column | Smaller messages |
| --- | --- | --- | --- | --- |
| Ryzen 8945HS, 1,003 captured messages | 1.30 / 1.26 | 1.19 / 1.18 | 1.20 / 1.16 | 2.83 / 2.79 |
| EPYC 7763, generated | 1.50 / 1.42 | 1.52 / 1.50 | 1.59 / 1.49 | 3.02 / 2.94 |
| EPYC 9V74, generated | 1.28 / 1.22 | 1.44 / 1.40 | 1.37 / 1.34 | 2.36 / 2.32 |
| EPYC 9V45 (Zen 5), generated | 1.24 / 1.20 | 1.49 / 1.43 | 1.26 / 1.20 | 2.06 / 2.02 |
| Xeon 8573C, generated | 1.70 / 1.62 | 1.73 / 1.71 | 1.96 / 1.92 | 3.38 / 3.31 |
| Xeon 6975P-C, generated | 1.72 / 1.67 | 1.68 / 1.65 | 1.79 / 1.74 | 3.41 / 3.36 |

- No bound is below one in the captured data or on a hosted runner. The generated data is
  made from the captured messages' counts, as in [the first measurement](real-message-receive-measurement.md).
- Locally, 4 of 7,968 measurements of generated data have a bound below one: 65-85 KB
  blocks modelled on specification test data, all in one run with 4 KiB fragments, the
  lowest 0.984 with bounds 0.968-0.999. The machine ran another devnet then, with a load
  average up to 26. The same messages stay above one on every hosted runner.
- On the same runs the earlier candidate, three CRC32 chains with the first decoder, had
  318 of 3,072 envelope bounds below one on EPYC 9V45.
- Tables instead of folding (`merged-slice32`) stay slower than Rust on most blocks on
  the AMD CPUs, and on half of them on Intel.

CRC alone, 64 KiB, in microseconds:

| CPU | `snap` | proved tables | three CRC32 chains | folding, 128-bit | folding, 256-bit |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ryzen 8945HS | 4.96 | 15.2 | 2.12 | 3.32 | 1.67 |
| EPYC 7763 | 7.61 | 24.0 | 3.39 | 5.39 | 2.63 |
| EPYC 9V74 | 6.91 | 21.1 | 2.96 | 4.63 | 2.33 |
| EPYC 9V45 | 5.68 | 16.1 | 2.33 | 3.82 | 1.93 |
| Xeon 8573C | 8.51 | 24.9 | 3.39 | 2.77 | 1.40 |
| Xeon 6975P-C | 6.53 | 19.1 | 2.60 | 2.12 | 1.08 |

Four or eight lanes, and a table or Barrett finish, differ by a few percent at most from
4 KiB up. The table finish is planned because its proof exists.

Runs: [12 runners](https://github.com/NyxFoundation/snappy-asm/actions/runs/52934189721),
[three EPYC 9V45](https://github.com/NyxFoundation/snappy-asm/actions/runs/52944754604).
Each artifact holds the machine load sampled every five seconds.

### The resumable step

Kraken cannot model the callbacks of the prototype above. `resumable` is the same work as
a step that returns to Rust for every unit of input, following [the
contract](message-receive-proposal.md), with a real asynchronous adapter around it. It is
compared with the unchanged Verity reader, including its loop to the end of the stream.

| CPU, data | Block | Envelope with transactions | Column | Smaller messages |
| --- | --- | --- | --- | --- |
| Ryzen 8945HS, 1,003 captured messages | 1.22 / 1.20 | 1.19 / 1.15 | 1.21 / 1.18 | 2.44 / 2.37 |
| EPYC 9V74, generated | 1.49 / 1.41 | 1.46 / 1.42 | 1.48 / 1.44 | 2.15 / 2.11 |
| EPYC 9V45 (Zen 5), generated | 1.37 / 1.33 | 1.48 / 1.44 | 1.26 / 1.21 | 1.87 / 1.81 |
| Xeon 8573C, generated | 2.00 / 1.95 | 1.70 / 1.67 | 1.92 / 1.89 | 3.05 / 2.99 |
| Xeon 6973P-C, generated | 1.71 / 1.68 | 1.64 / 1.62 | 1.75 / 1.70 | 3.04 / 2.95 |
| Xeon 6975P-C, generated | 1.70 / 1.66 | 1.64 / 1.61 | 1.79 / 1.74 | 3.08 / 3.02 |

No bound is below one, on 15 hosted runners or locally, also for the data modelled on
specification tests; the lowest is 1.01, for an 8 MB column on EPYC 9V45. Leaving native
code for every unit costs a Status about 90 ns of 1.2 us and is not visible in a block.
Runs: [EPYC 9V45](https://github.com/NyxFoundation/snappy-asm/actions/runs/52957779303),
[any CPU](https://github.com/NyxFoundation/snappy-asm/actions/runs/52957782694).

A first version of the adapter grew the output from 64 KiB to its final size in a second
step. On EPYC 9V74 one 84,864-byte message then took 26 us instead of 12 us for stretches
of 40 calls, and 5 of its bounds fell to 0.975-0.999. That fits glibc returning and
faulting the same pages. Reserving twice the verified size at once ended it and keeps the
same bound on memory. An EPYC 7763 and a Xeon 8370C measured that first version only, with
lowest bounds of 1.29 and 1.55 on the captured kinds.

## Proof plan

Sizes are lines of Lean, set against what this repository holds: 991 for the table CRC
program, 6,257 for the block decoder and 1,148 for shared machine rules.

| Part | Work | Size |
| --- | --- | ---: |
| 1. Folding equals the CRC | `clmul` is additive; a fold by n bytes advances the register by n zero bytes; eight lanes combine into one | 300-400 |
| 2. Folding program | Rules for `pclmulqdq`, `pxor`, `movq`, `punpckhqdq` over all lanes' registers; the two loops; the table finish; the copying form | 1,300-1,800 |
| 3. Merged decoder | A 256-entry table; the `cmov` path; 16-byte steps of an overlapping copy; a frame condition for bytes beyond the produced prefix | 2,500-3,500 |
| 4. Message state machine | `u64` prefix, frame headers, caps, calls into parts 2 and 3, suspension and exact consumption | 2,500-3,500 |

**Part 1 is already shown to work.** With `lane x` the table register after 16 bytes, a
throwaway file of about 100 lines proves
`lane (fold k1 k2 x) = crcBits (8 * 128) (lane x)` for every 128-bit `x`, by checking 128
single-bit inputs in the kernel. It uses only `propext`, `Classical.choice` and
`Quot.sound`, and takes 48 seconds, most of it in that check.

Order: the pin (PR #6), parts 1 and 2, part 3, part 4. Parts 1-3 each ship as a block or
CRC entry of the current crate and can be reviewed alone.

### Risks

- **The decoder's frame condition.** The current proof leaves output beyond the produced
  prefix unchanged. The merged path changes it, up to the declared length. This touches
  every block theorem that states memory.
- **Compiler output is not the program.** GCC scheduled the prototypes. A hand-written
  program must be measured again before its proof is finished.
- **Two pins.** Combining proofs from p2p-asm needs the same Kraken revision there.
- **The trusted model.** The CRC now rests on Kraken's `pclmulqdq`. Kraken tests it on
  hardware and proves it against Intel's specification in `KrakenSDM`; our native
  differential tests should cover it on Intel and AMD as well.
