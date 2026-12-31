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
the table entry for every input, and are faster from about 4 KiB up.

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
Without the feature the entries raise an invalid-opcode exception, so there is nothing to
fall back to inside them. Kraken does not model CPU features either: the theorems are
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

## Tests of the released code

`check.py` runs both entries for every length up to 420 bytes and five longer ones, with
input and output against inaccessible pages on either side, and compares 1,347 inputs with
the Lean specification. Seven mutations of the new code, among them a wrong constant and a
one-byte overrun, are caught. `check_table_image.py` finds the table of each object in C
and Rust links, and `check_rust_image.py` compares the linked instructions in the crate.
