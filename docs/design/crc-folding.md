---
title: CRC-32C by carry-less folding
last_updated: 2027-01-01
tags:
  - crc32c
  - kraken
  - verification
---

# CRC-32C by carry-less folding

Two entries compute Snappy's masked CRC-32C with PCLMULQDQ and without any table. They give
the same result as the table entry for every input. On long inputs they are also faster than
a CRC with the SSE4.2 instruction; on short ones they are slower ([Speed](#speed)).

| Symbol suffix (prefix `nyx_snappy_v1_`) | Inputs | Results in words 10/11/12 |
| --- | --- | --- |
| `masked_crc32c_clmul` | 10: input pointer; 11: length | `0 / masked CRC / length` |
| `copy_crc32c_clmul` | 10: input pointer; 11: length; 12: output pointer | the same, and the input copied to the output |

Context, ABI and memory rules are those of [the frame primitives](frame-primitives.md).
The output of the copy has exactly the input's length and must not overlap it. It may
hold anything before the call: the program never reads it. XMM0 to XMM9 are used, which
System V lets a callee lose.

## The CPU has to be checked first

PCLMULQDQ is not part of baseline x86-64. The caller checks CPUID leaf 1, ECX bit 1.
Without the feature the entries raise an invalid-opcode exception for every input that is
not empty, and there is nothing to fall back to inside them. Kraken does not model CPU features either: the theorems are
about a CPU that has the instruction.

In Rust the check is part of the type. `Clmul::detect()` returns a value only when the
feature is there, no other way to make one exists, and both functions are methods on it.
Callers get it once and copy it. `masked_crc32c` stays available on every CPU.

## Program

`Frame/CrcFold/Program.lean` defines both programs from one list of pieces with a
parameter `copy`:

1. From 128 bytes on, eight 16-byte lanes are loaded, and the initial register is added to the
   first. Each round moves every lane 128 bytes forward and adds the next 128 bytes. A lane
   moves by two multiplications with constants in XMM8. The lanes are then folded into one.
2. From 16 to 127 bytes, one lane is loaded, with the initial register added.
3. The one lane goes on over the remaining whole lanes, and a Barrett reduction brings it to
   32 bits.
4. If eight or more bytes are left, one quadword is added to the register and reduced. Zero
   bytes leave a zero register alone, so a quadword is a lane whose first half is zero, and
   the reduction is the same code.
5. The last one to seven bytes come from the last quadword of the input, shifted so that only
   they remain. An input shorter than eight bytes is read byte by byte from its end. They move
   to the end of a quadword, with as much of the register as fits below them, and are reduced
   the same way; the rest of the register is added afterwards.
6. The result is masked and published as in the table entry.

The copying program stores what it loads. Its last store may write the end of the output a
second time with the same bytes. Nothing outside the input is read and nothing outside the
output written.

Vector loads and stores are `movdqu`, so nothing has to be aligned. The constants are
built from general registers, so no aligned data is needed for them. The labels of the two
programs differ, so that both can be part of a larger program.

The last steps went through the 16 KiB table of the other entry before. When that table was
not in the cache its misses dominated: 92 bytes took 1,112 ns instead of 37 on a Ryzen 9 PRO
8945HS, and single received messages became slower than with Rust on EPYC 9V45.

## Proof

| Theorem | Claim |
| --- | --- |
| `Spec.fold_128`, `Spec.fold_16` | Multiplying a lane by the constants advances its register by 128 or 16 zero bytes, for all 128-bit values |
| `Spec.reduce_eq` | The Barrett sequence gives the register of a lane, for all 128-bit values |
| `Spec.lanes_start`, `lanes_step`, `lanes_join` | Start, round and join act on eight lanes as `crcBytes` does on the bytes |
| `Spec.lane_step`, `Spec.word_step`, `Spec.part_step` | One lane, a quadword and one to seven bytes continue any register as `crcBytes` does |
| `Frame.CrcFold.maskedCrc32c_spec` | Total refinement for every input; the statement of the table entry without its table |
| `Frame.CrcFold.copyCrc32c_spec` | The same, and the output equals the input whatever it held before |

The folding equations, the reduction and the split of the register in the last step are
additive over exclusive or. Agreement on the values with one bit set therefore gives
agreement everywhere, and the kernel evaluates those cases. No fact about polynomials is
assumed.

Both final theorems include termination, the unchanged input and caller memory, and
the System V return. They use only `propext`, `Classical.choice` and `Quot.sound`. The
audit states both contracts independently, applies them to a constructed 205-byte call,
and rejects deleted or weakened theorems, an empty `SysV.Call` and an empty caller frame.

The instruction semantics are Kraken's. At the pinned revision its `KrakenSDM` check
proves `pclmulqdq` and the vector moves used here against Intel's specification.

## Speed

`python3 tests/x86-64/benchmark.py --folding` times the emitted code beside `snap` 1.1.2,
which uses the SSE4.2 CRC instruction. It prints this table, and CI requires
both entries to beat the table entry: 1.1 times at 127 bytes and twice at 64 KiB. The
ratios are `snap`'s time divided by the time of the entry, so below 1 the entry is slower.
The copying entry is compared with a `memcpy` followed by `snap`'s checksum. Best of 200
rounds on a Ryzen 9 PRO 8945HS, GCC 16.2.0, Rust 1.97.1:

| Bytes | snap ns | Folding | Table entry | memcpy + snap ns | Copying |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 3.0 | 0.48 | 0.33 | 4.9 | 0.80 |
| 64 | 3.0 | 0.36 | 0.17 | 5.2 | 0.58 |
| 127 | 7.9 | 0.32 | 0.18 | 10.3 | 0.44 |
| 128 | 5.4 | 0.47 | 0.17 | 8.3 | 0.63 |
| 255 | 14.6 | 0.43 | 0.20 | 16.4 | 0.51 |
| 256 | 11.5 | 0.64 | 0.18 | 12.8 | 0.72 |
| 383 | 24.0 | 0.58 | 0.24 | 26.4 | 0.63 |
| 384 | 20.2 | 0.80 | 0.22 | 22.7 | 0.90 |
| 512 | 29.7 | 0.99 | 0.25 | 32.3 | 1.05 |
| 1,024 | 67.6 | 1.22 | 0.29 | 72.5 | 1.30 |
| 1,151 | 80.3 | 0.96 | 0.30 | 86.1 | 1.03 |
| 2,047 | 146.2 | 1.15 | 0.31 | 161.5 | 1.27 |
| 2,048 | 142.4 | 1.34 | 0.31 | 158.1 | 1.48 |
| 4,096 | 293.6 | 1.42 | 0.32 | 321.2 | 1.55 |
| 4,223 | 306.5 | 1.30 | 0.32 | 335.3 | 1.43 |
| 16,384 | 1,197 | 1.48 | 0.33 | 1,300 | 1.60 |
| 65,536 | 4,809 | 1.49 | 0.34 | 5,550 | 1.72 |
| 2,097,152 | 153,846 | 1.50 | 0.34 | 185,986 | 1.81 |

Inputs with one to a few bytes after the last whole lane, such as 1, 9, 17, 33, 129 or 257 bytes, take
up to 7 ns longer than with a table that is in the cache (1.2 to 1.7 times for the checksum alone).
Longer remainders are faster, and so is every length when the table is not cached.

What is left after the rounds of 128 bytes takes at most about 25 ns: up to seven lanes one after the
other and three reductions.

Before the proof, the assembly was measured inside the whole receive path, on 1,992 generated and
1,003 captured messages, one at a time, against Verity's Rust receiver with `snap`. Lowest 95% bound
of the ratio over all messages; above 1 the new receiver is faster:

| CPU | Input not cached | Input cached | Stream waits |
| --- | ---: | ---: | ---: |
| EPYC 9V45 | 1.358 | 1.391 | 1.217 |
| EPYC 9V74 | 1.437 | 1.703 | 1.285 |
| EPYC 7763 | 1.758 | 1.857 | 1.289 |
| Xeon 6973P-C, 6975P-C, 8573C | 1.802 | 1.911 | 1.738 |
| Ryzen 9 PRO 8945HS, captured | 1.437 | 1.580 | 1.362 |

"Waits" is the lower of two streams, both not cached: one waits once at the start (1.443 on the Ryzen),
the other after every 4 KiB (1.362). The Ryzen is a shared host. These two are from a run in which
never more than half of its CPU time was used. In runs with all of it used for a time the lowest
bound fell to 1.18, for the C version of the checksum just as for this one, and it rose above 1.40
again in the next round.

Runs: [not cached](https://github.com/NyxFoundation/snappy-asm/actions/runs/53069275621),
[cached](https://github.com/NyxFoundation/snappy-asm/actions/runs/53069278383),
[waits](https://github.com/NyxFoundation/snappy-asm/actions/runs/53069281040).

## Tests of the released code

`check.py` runs both entries for every length up to 420 bytes and five longer ones, with
input and output against inaccessible pages on either side, and compares 1,347 inputs with
the Lean specification. Sixteen mutations of the code are caught, among them wrong constants,
reads before and after the input, a lost last store and a register that is not added back.
`check_rust_image.py` compares the linked instructions in the crate.
