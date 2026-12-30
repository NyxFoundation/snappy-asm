---
title: Raw block decompression measurements
last_updated: 2026-12-31
tags:
  - snappy
  - performance
  - verification
---

# Raw block decompression measurements

The revised decoder meets the unchanged 0.5 ratio in every measured
class/round on the local host. This gate visits varied blocks; the old
repeated-single-block benchmark was insufficient and is superseded.
The completed-prefix rejection contract remains unchanged. Host measurements
are not a hardware-independent performance guarantee; CI repeats the gate.

## Reproduction and method

```sh
python3 tests/x86-64/build_google.py /tmp/snappy-google-reference
cargo +1.97.1 build --locked --release --manifest-path tests/oracle/Cargo.toml
python3 tests/x86-64/block_benchmark.py --cc gcc --google-source /tmp/snappy-google-reference/source
```

The driver checks pinned snap 1.1.2 source against its crate archive, and every
Google fixture byte against commit `946606459314e55d029c85f9a8c46f8809467f0f`.
Each class contains 64 different blocks, with a full-pool uniqueness assertion.
For real files, 64 evenly spaced windows cover the source at both 4,096 and
65,536 bytes. Synthetic SSZ-shaped data includes independent opaque roots and
96-byte signatures, slot/index fields and padding: 64 KiB signed blocks,
256-byte votes and 46 KiB columns. These are explicitly synthetic layouts,
not consensus-spec vectors or captured Verity messages.

Each timed sample visits the complete pool four times. The already compressed
blocks and output allocation are outside timing; native context setup and
ABI calls are inside. Both paths' outputs are checked first. Eight warmup
pairs precede 400 measured pairs with alternating order. The second round
reverses the initial order. Each speed uses that implementation's minimum
sample in the round. Every class and round must reach 0.5. Only a failing
round is retried once, and both raw attempts remain in the output. The driver
prints every sample rather than hiding retries. No acceptance threshold or
audit exclusion was reduced.

Host: AMD Ryzen 9 PRO 8945HS, Linux 7.3.7, GCC 16.2.0, Rust 1.97.1.
Speeds are decimal decoded MB/s, with warm allocated buffers.

## Measurements

The complete table records each class independently. The final CI run is
reported in the PR; these local figures alone do not establish CI success.

| Class | Round 0 ratio | Round 1 ratio | Native MB/s, round 0 | snap MB/s, round 0 |
| --- | ---: | ---: | ---: | ---: |
| google-alice29.txt-4096 | 0.556 | 0.554 | 1241 | 2233 |
| google-alice29.txt-65536 | 0.584 | 0.580 | 1020 | 1745 |
| google-asyoulik.txt-4096 | 0.543 | 0.536 | 1298 | 2391 |
| google-asyoulik.txt-65536 | 0.604 | 0.604 | 976 | 1615 |
| google-lcet10.txt-4096 | 0.540 | 0.541 | 1359 | 2515 |
| google-lcet10.txt-65536 | 0.526 | 0.533 | 946 | 1797 |
| google-plrabn12.txt-4096 | 0.576 | 0.576 | 1250 | 2171 |
| google-plrabn12.txt-65536 | 0.559 | 0.566 | 816 | 1460 |
| google-urls.10K-4096 | 0.887 | 0.907 | 5603 | 6313 |
| google-urls.10K-65536 | 0.606 | 0.605 | 1685 | 2781 |
| google-kppkn.gtb-4096 | 0.690 | 0.696 | 1392 | 2017 |
| google-kppkn.gtb-65536 | 0.684 | 0.682 | 1393 | 2037 |
| google-html_x_4-4096 | 0.890 | 0.875 | 5784 | 6497 |
| google-html_x_4-65536 | 0.651 | 0.644 | 3471 | 5328 |
| google-geo.protodata-4096 | 0.886 | 0.894 | 6903 | 7791 |
| google-geo.protodata-65536 | 0.768 | 0.784 | 6326 | 8236 |
| google-paper-100k.pdf-4096 | 0.872 | 0.874 | 26396 | 30258 |
| google-paper-100k.pdf-65536 | 0.884 | 0.894 | 39905 | 45119 |
| google-fireworks.jpeg-4096 | 0.794 | 0.793 | 67742 | 85306 |
| google-fireworks.jpeg-65536 | 0.923 | 0.921 | 58450 | 63304 |
| google-html-4096 | 0.896 | 0.878 | 5964 | 6658 |
| google-html-65536 | 0.762 | 0.756 | 4639 | 6084 |
| ssz-signed-block | 0.609 | 0.608 | 2914 | 4785 |
| ssz-vote | 1.331 | 1.306 | 9851 | 7399 |
| ssz-column-46k | 0.790 | 0.787 | 6449 | 8161 |
| incompressible-16 | 0.593 | 0.601 | 1487 | 2508 |
| incompressible-100 | 0.593 | 0.579 | 6887 | 11615 |
| incompressible-1024 | 0.854 | 0.845 | 47148 | 55200 |
| incompressible-4096 | 0.759 | 0.764 | 66665 | 87806 |
| incompressible-65536 | 0.939 | 0.928 | 59440 | 63278 |
| repeat-1 | 5.560 | 5.491 | 15113 | 2718 |
| repeat-3 | 0.831 | 0.828 | 2140 | 2574 |
| repeat-7 | 0.743 | 0.742 | 2340 | 3148 |

## Review-driven before/after results

On the varied Alice corpus, the original byte-tail decoder measured
0.321–0.323 at 4 KiB and 0.351–0.356 at 64 KiB. First/last overlapping word
copies raised those to 0.560–0.561 and 0.604–0.605 in the diagnostic run.
The two stores cover exactly the remaining tag span. For 8–15 bytes they are
8-byte stores, and for 4–7 bytes they are 4-byte stores. The latter read of a
backreference may see the first store; `overlap_source` proves that it still
matches the sequential Snappy specification. Spans below four retain byte
copying; small-offset seed expansion and offset-one fills remain separate.

The first full varied-corpus run still failed on incompressible 4 KiB input
(0.458–0.461) and 4 KiB JPEG windows (0.474–0.476). Simply unrolling scalar
bulk copies to 128/256/512 bytes or pairing GPR loads remained below 0.5
(about 0.448–0.493). These rejected experiments are not shipped. Eight baseline
SSE2 16-byte load/store pairs per 128-byte group removed that bottleneck;
focused checks reached 0.750–0.753 and 0.778–0.780 respectively, followed by
the full released-artifact measurements above. No AVX, optional CPU feature,
writeahead, aligned-input assumption, or fallback was introduced.

`VectorMemory` derives the SSE2 operations from Kraken's legacy semantics.
Internal saved-state projections permit caller-save XMM0 to change. The
public all-input theorem types, SysV return guarantee, memory ownership and
exact rejected-prefix contract remain unchanged. The kernel replays these
new proofs in the same mandatory CI job.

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


## Limits

The previous repeated-block measurements (including its green CI run) are
historical, not evidence for the varied-corpus acceptance condition. Empty or
very short messages can still have higher ABI/context overhead than snap;
the gate includes varied 16/100/1,024-byte incompressible inputs and 256-byte
synthetic votes, but makes no universal short-message or cold-cache claim.
Actual Verity receive-path timings belong to the consumer integration. The
independent review's broader malformed-input fuzzing remains separate from
this PR's deterministic CI corpus.
