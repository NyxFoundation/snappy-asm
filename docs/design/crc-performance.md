---
title: CRC performance and integration gate
last_updated: 2026-12-31
tags:
  - crc32c
  - performance
  - verification
---

# CRC performance and integration gate

The slicing-by-16 replacement must achieve at least half of `snap` 1.1.2's
software table implementation on the same host and workload before integration.
Correctness, complete memory/SysV refinement and the table-image checks remain
separate mandatory gates. CPU CRC instructions are disabled in the reference
and absent from the delivered assembly.

```sh
python3 tests/x86-64/benchmark.py --cc gcc
```

The benchmark compiles the committed `.s` and uses Rust 1.97.1. It finds the
locked `snap` package through Cargo metadata, verifies its cached archive
against `Cargo.lock`, and checks the three included reference files against
that archive. A test-only wrapper sets the actual `CheckSummer`'s SSE4.2 flag
to false. The reference implementation is not copied into this repository or
linked into the release artifact.

Input is ten MiB of fixed-seed pseudorandom bytes, processed in 65,536-byte
chunks. Each implementation runs seven trials; the next round reverses their
order. Indirect calls and inputs/results pass through `black_box`. Before
timing, native and reference results are compared for lengths 0 through 1,024
and every full chunk. Decimal MB/s uses the best of seven elapsed times for
each implementation. Both round ratios must be at least 0.5. Every trial's
elapsed seconds, CPU, compiler and toolchain versions are printed as JSON so
the result can be assessed without relying on a single aggregate number.

Measured 2026-12-31 JST on AMD Ryzen 9 PRO 8945HS, Linux x86-64,
GCC 16.2.0 and Rust 1.97.1:

| Order | Released asm MB/s | snap software MB/s | Ratio |
| --- | ---: | ---: | ---: |
| Native first | 3,162.7 | 4,211.8 | 0.751 |
| snap first | 3,114.9 | 4,263.7 | 0.731 |

This shared host's load/frequency varies; the absolute reference speed differs
from the approximately 6,000 MB/s earlier review measurement. The same-run
comparison exceeds the required half-speed threshold and exceeds 3,000 MB/s
in both rounds. The result does not imply a hardware-independent lower bound.
CI repeats the same relative gate on its own host. A failing gate must be
investigated and reported with measurements; it must not be silently relaxed.
