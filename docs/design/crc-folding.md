---
title: CRC-32C by carry-less folding
last_updated: 2026-12-31
tags:
  - crc32c
  - kraken
  - verification
---

# CRC-32C by carry-less folding

Two entries compute Snappy's masked CRC-32C with PCLMULQDQ. They give the same result as
the table entry for every input. Below 128 bytes they are as fast as it, and from there on
faster. On long inputs they are also faster than a CRC with the SSE4.2 instruction; on
short ones they are slower ([Speed](#speed)).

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
Without the feature the entries raise an invalid-opcode exception from 128 bytes on, and
there is nothing to fall back to inside them. Shorter inputs never reach the instruction
and return the right result on any CPU, so a test with short inputs does not show that the
check is missing. Kraken does not model CPU features either: the theorems are
about a CPU that has the instruction.

In Rust the check is part of the type. `Clmul::detect()` returns a value only when the
feature is there, no other way to make one exists, and both functions are methods on it.
Callers get it once and copy it. `masked_crc32c` stays available on every CPU.

## Program

`Frame/CrcFold/Program.lean` defines both programs from one list of pieces with a
parameter `copy`:

1. Inputs below 128 bytes go to step 5 with the initial register.
2. Eight 16-byte lanes are loaded, and the initial register is added to the first.
3. Each round moves every lane 128 bytes forward and adds the next 128 bytes. A lane moves
   by two multiplications with constants in XMM8.
4. The lanes are folded into one, and a Barrett reduction brings it to 32 bits.
5. The copying program copies the last bytes, at most 127.
6. The table program continues from the register over the same last bytes, masks the
   result, publishes it and returns.

Vector loads and stores are `movdqu`, so nothing has to be aligned. The constants are
built from general registers, so no aligned data is needed for them.

Step 6 is the code of the existing entry after its first four instructions. That entry's
proof was split at this point; its statement and its bytes are unchanged. Each of the
three objects carries its own 16 KiB table, because a program and its table are one proved
unit.

## Proof

| Theorem | Claim |
| --- | --- |
| `Spec.fold_128`, `Spec.fold_16` | Multiplying a lane by the constants advances its register by 128 or 16 zero bytes, for all 128-bit values |
| `Spec.reduce_eq` | The Barrett sequence gives the register of a lane, for all 128-bit values |
| `Spec.lanes_start`, `lanes_step`, `lanes_join` | Start, round and join act on eight lanes as `crcBytes` does on the bytes |
| `Frame.Crc.table_exec` | The table program continues any register over any bytes |
| `Frame.CrcFold.maskedCrc32c_spec` | Total refinement for every input; the same statement as the table entry |
| `Frame.CrcFold.copyCrc32c_spec` | The same, and the output equals the input whatever it held before |

The two folding equations and the reduction are additive over exclusive or. Agreement on
the 128 values with one bit set therefore gives agreement everywhere, and the kernel
evaluates those cases. No fact about polynomials is assumed.

Both final theorems include termination, the unchanged input, table and caller memory, and
the System V return. They use only `propext`, `Classical.choice` and `Quot.sound`. The
audit states both contracts independently, applies them to a constructed 200-byte call,
and rejects deleted or weakened theorems, an empty `SysV.Call` and an empty caller frame.

The instruction semantics are Kraken's. At the pinned revision its `KrakenSDM` check
proves `pclmulqdq` and the vector moves used here against Intel's specification.

## Speed

`python3 tests/x86-64/benchmark.py --folding` times the emitted code beside `snap` 1.1.2,
which uses the SSE4.2 CRC instruction. It prints this table and has no pass mark. The
ratios are `snap`'s time divided by the time of the entry, so below 1 the entry is slower.
The copying entry is compared with a `memcpy` followed by `snap`'s checksum. Best of 200
rounds on a Ryzen 9 PRO 8945HS, GCC 16.2.0, Rust 1.97.1:

| Bytes | snap ns | Folding | Table entry | memcpy + snap ns | Copying |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 3.1 | 0.35 | 0.33 | 5.1 | 0.47 |
| 64 | 3.1 | 0.17 | 0.17 | 5.4 | 0.28 |
| 127 | 8.0 | 0.19 | 0.18 | 10.5 | 0.21 |
| 128 | 5.7 | 0.49 | 0.17 | 8.7 | 0.64 |
| 255 | 15.4 | 0.27 | 0.20 | 17.2 | 0.29 |
| 256 | 12.1 | 0.63 | 0.19 | 13.5 | 0.71 |
| 384 | 20.4 | 0.81 | 0.23 | 23.1 | 0.92 |
| 512 | 29.9 | 0.98 | 0.25 | 32.9 | 1.07 |
| 1,024 | 67.9 | 1.22 | 0.29 | 72.9 | 1.31 |
| 1,151 | 80.9 | 0.78 | 0.30 | 86.6 | 0.83 |
| 2,047 | 147.8 | 1.00 | 0.31 | 163.1 | 1.09 |
| 2,048 | 144.0 | 1.34 | 0.31 | 159.7 | 1.49 |
| 4,096 | 309.3 | 1.42 | 0.32 | 338.1 | 1.55 |
| 4,223 | 322.6 | 1.20 | 0.32 | 352.7 | 1.31 |
| 65,536 | 5,059 | 1.49 | 0.34 | 5,821 | 1.71 |
| 2,097,152 | 159,326 | 1.50 | 0.34 | 198,279 | 1.86 |

The last `length % 128` bytes go through the table, one at a time or sixteen at a time.
They cost up to about 45 ns, whatever the length, which is why 127 or 255 bytes are far
slower than 128 or 256, and why every input below 128 bytes is as slow as the table entry.

In a whole received message this cost is small beside the rest: with these entries the
unproved receive prototype is 3 to 13 times as fast as Verity's Rust receiver on messages
of 8 to 128 bytes. This says nothing about other callers with short inputs. Before the
receive path uses these entries, a separate computation for the last bytes has to be
measured there.

## Tests of the released code

`check.py` runs both entries for every length up to 420 bytes and five longer ones, with
input and output against inaccessible pages on either side, and compares 1,347 inputs with
the Lean specification. Seven mutations of the new code, among them a wrong constant and a
one-byte overrun, are caught. `check_table_image.py` finds the table of each object in C
and Rust links, and `check_rust_image.py` compares the linked instructions in the crate.
