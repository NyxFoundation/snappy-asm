---
title: Raw block decompression measurements
last_updated: 2026-12-31
tags:
  - snappy
  - performance
  - verification
---

# Raw block decompression measurements

The exact-prefix decoder passes the agreed 0.5 throughput ratio on every
representative 64 KiB class in both local rounds. No rejection-buffer contract
relaxation was needed. These are host measurements, not a hardware-independent
performance claim; CI repeats the same unchanged gate.

## Reproduction and method

```sh
cargo +1.97.1 build --locked --release --manifest-path tests/oracle/Cargo.toml
python3 tests/x86-64/block_benchmark.py --cc gcc
```

The driver verifies the pinned snap 1.1.2 crate archive and all Rust source
files, builds its ordinary raw decoder, and links the released assembly with
Rust 1.97.1. Each sample decodes the same precompressed 65,536-byte block 160
times into an allocated output buffer. Timing includes native context setup
and the ABI call; neither path allocates during the timed loop. Both outputs
are checked before timing. Run eight warmup pairs followed by 400 alternating
pairs; repeat with the initial order reversed. Each reported speed uses that
implementation's minimum sample in the round. Full sample arrays are printed
for inspection. Small-input latency is recorded separately with 40 measured
pairs and is not a throughput gate.

Host: AMD Ryzen 9 PRO 8945HS, Linux 7.3.7, GCC 16.2.0, Rust 1.97.1.
Units below are decimal MB/s of decoded bytes; buffers are warm and cache-resident.

| Class | Compressed bytes | Round | Native MB/s | snap MB/s | Ratio |
| --- | ---: | ---: | ---: | ---: | ---: |
| random | 65542 | 0 | 45113 | 74631 | 0.604 |
| random | 65542 | 1 | 44845 | 74318 | 0.603 |
| text | 3199 | 0 | 12577 | 21895 | 0.574 |
| text | 3199 | 1 | 12348 | 21439 | 0.576 |
| repeat1 | 3077 | 0 | 17097 | 2646 | 6.462 |
| repeat1 | 3077 | 1 | 17097 | 2615 | 6.539 |
| repeat3 | 3079 | 0 | 2118 | 2551 | 0.830 |
| repeat3 | 3079 | 1 | 2139 | 2555 | 0.837 |
| repeat7 | 3083 | 0 | 2322 | 3131 | 0.742 |
| repeat7 | 3083 | 1 | 2325 | 3147 | 0.739 |

## Short-offset optimization

An earlier measured candidate used byte copies for offsets 2–7. Its period-7
class reached only 0.469/0.483 of snap and missed the gate. The final candidate
copies eight seed bytes sequentially, then changes the effective offset to a
multiple of the original period that is at least eight; subsequent bounded
word loads therefore read already-produced bytes. The all-input machine proof
uses `copyBack_period` to show equivalence to the original sequential copy.
The first optimized comparison reached 0.738/0.735 for period 7; the final
released-artifact measurement above confirms that improvement. Both versions
preserve every output byte after the completed-tag prefix on rejection.

Offset 1 uses a separate repeated-byte word fill. Offsets at least eight use
ordinary bounded word copies. Literal tags use eight unrolled qword pairs per
64-byte iteration, followed by word and byte tails. Neither optimization reads
or writes beyond the validated tag span.

## Small-input latency

These measurements include the same ABI/context cost and use preallocated
buffers. Values below are nanoseconds per call; no minimum performance claim
is made for these short messages.

| Decoded bytes | Native round 0/1 | snap round 0/1 |
| ---: | ---: | ---: |
| 0 | 9.33 / 9.33 | 3.88 / 3.88 |
| 1 | 9.64 / 9.64 | 6.95 / 6.95 |
| 7 | 10.39 / 10.33 | 6.70 / 6.70 |
| 31 | 10.39 / 10.39 | 6.89 / 6.89 |
| 255 | 14.78 / 14.53 | 7.58 / 7.51 |
| 1024 | 77.71 / 77.71 | 48.02 / 47.78 |
