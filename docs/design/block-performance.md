---
title: Raw block decompression measurements
last_updated: 2026-12-31
tags:
  - snappy
  - performance
  - verification
---

# Raw block decompression measurements

The owner revised the performance gate on 2026-12-31: decoded blocks of at
least 4,096 bytes require a native/snap throughput ratio of **0.4**; smaller
blocks require **native minus snap latency at most 50 ns per call**.
This replaces the previous all-size **0.5** ratio requirement. The historical
`f6c139a` local run met that former gate, but subsequent alignment-only
multi-runner measurements **failed it on some CPUs**, as recorded below.
These failures are retained; a policy change is not an implementation speedup.
This gate visits varied blocks; the old
repeated-single-block benchmark was insufficient and is superseded.
Host measurements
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
sample in the round. For large blocks, compare the ratio; for small blocks,
subtract those two minima and divide by 256 calls to obtain added nanoseconds
per block. Negative differences are retained. Every class and round must meet
its size-selected requirement. Only a failing
round is retried once, and both raw attempts remain in the output. The driver
prints every sample rather than hiding retries. Input classes and sample counts
are unchanged. The owner explicitly changed the block performance thresholds;
CRC performance, coverage, proof and audit gates/exclusions are unchanged.

Host: AMD Ryzen 9 PRO 8945HS, Linux 7.3.7, GCC 16.2.0, Rust 1.97.1.
Speeds are decimal decoded MB/s, with warm allocated buffers.

## Fast path

The decoder with [the fast path](block-decompression.md#fast-path) against the release
before it, both measured by the gate's benchmark in one session on the 8945HS. The ratio is
`snap`'s time divided by the decoder's, the better of two rounds; the decoder's
nanoseconds per block are in brackets.

| Blocks | snap ns | Before | After |
| --- | ---: | ---: | ---: |
| alice29, 4 KiB | 1,625 | 0.60 (3,056) | 1.19 (1,366) |
| alice29, 64 KiB | 39,334 | 0.64 (61,454) | 1.54 (25,623) |
| asyoulik, 4 KiB | 1,454 | 0.60 (2,862) | 1.07 (1,363) |
| asyoulik, 64 KiB | 40,955 | 0.64 (64,432) | 1.48 (27,702) |
| lcet10, 64 KiB | 38,795 | 0.59 (66,264) | 1.56 (24,805) |
| plrabn12, 64 KiB | 45,454 | 0.59 (76,562) | 1.52 (29,877) |
| urls.10K, 64 KiB | 24,181 | 0.63 (38,604) | 1.51 (16,054) |
| kppkn.gtb, 64 KiB | 33,518 | 0.73 (46,017) | 1.22 (27,563) |
| html_x_4, 64 KiB | 12,770 | 0.67 (19,105) | 1.31 (9,715) |
| geo.protodata, 64 KiB | 8,232 | 0.77 (10,754) | 1.14 (7,224) |
| paper-100k.pdf, 64 KiB | 1,531 | 0.89 (1,699) | 0.98 (1,569) |
| fireworks.jpeg, 4 KiB | 48 | 0.77 (63) | 0.72 (66) |
| Signed SSZ block, 64 KiB | 13,854 | 0.61 (22,519) | 1.20 (11,538) |
| SSZ column, 46 KiB | 5,905 | 0.84 (7,015) | 1.09 (5,396) |
| SSZ vote, 256 bytes | 36 | 1.49 (24) | 1.33 (27) |
| Incompressible, 16 bytes | 7 | 0.63 (10) | 0.58 (11) |
| Incompressible, 4 KiB | 46 | 0.74 (62) | 0.67 (69) |
| Incompressible, 64 KiB | 1,093 | 0.93 (1,178) | 0.93 (1,180) |
| Period 1, 64 KiB | 24,258 | 6.99 (3,451) | 6.79 (3,575) |
| Period 3, 64 KiB | 25,337 | 0.82 (30,838) | 0.82 (31,071) |
| Period 7, 64 KiB | 21,133 | 0.74 (28,474) | 0.73 (28,778) |
| Period 16, 64 KiB | 7,244 | 1.43 (5,107) | 1.00 (7,244) |

Blocks with many short tags take less than half the time. A block that is one literal gains
nothing and pays 1 to 7 ns for the longer way in and out. Copies two to fifteen bytes back
still take the path for single tags, so repeats of period 3 and 7 are unchanged. Repeats of
period 16 take 1.4 times as long as before and are now as fast as `snap`; the reason was not
investigated. A separate path for offsets 8 to 15 made captured messages slower and was left
out.

## Measurements before the fast path

The complete table records each class independently. The final CI run is
reported in the PR; these local figures alone do not establish CI success.

| Class | Round 0 ratio | Round 1 ratio | Native MB/s, round 0 | snap MB/s, round 0 |
| --- | ---: | ---: | ---: | ---: |
| google-alice29.txt-4096 | 0.602 | 0.605 | 1363 | 2266 |
| google-alice29.txt-65536 | 0.622 | 0.618 | 1087 | 1747 |
| google-asyoulik.txt-4096 | 0.593 | 0.583 | 1414 | 2384 |
| google-asyoulik.txt-65536 | 0.640 | 0.633 | 1040 | 1624 |
| google-lcet10.txt-4096 | 0.585 | 0.584 | 1463 | 2500 |
| google-lcet10.txt-65536 | 0.557 | 0.553 | 1010 | 1811 |
| google-plrabn12.txt-4096 | 0.624 | 0.625 | 1353 | 2168 |
| google-plrabn12.txt-65536 | 0.592 | 0.603 | 868 | 1467 |
| google-urls.10K-4096 | 0.959 | 0.977 | 6132 | 6391 |
| google-urls.10K-65536 | 0.630 | 0.628 | 1752 | 2780 |
| google-kppkn.gtb-4096 | 0.746 | 0.742 | 1508 | 2022 |
| google-kppkn.gtb-65536 | 0.709 | 0.704 | 1444 | 2038 |
| google-html_x_4-4096 | 0.935 | 0.954 | 6068 | 6490 |
| google-html_x_4-65536 | 0.660 | 0.660 | 3538 | 5363 |
| google-geo.protodata-4096 | 0.939 | 0.942 | 7303 | 7779 |
| google-geo.protodata-65536 | 0.799 | 0.805 | 6600 | 8260 |
| google-paper-100k.pdf-4096 | 0.931 | 0.928 | 28448 | 30567 |
| google-paper-100k.pdf-65536 | 0.897 | 0.905 | 40371 | 45020 |
| google-fireworks.jpeg-4096 | 0.776 | 0.771 | 66920 | 86217 |
| google-fireworks.jpeg-65536 | 0.923 | 0.919 | 58998 | 63938 |
| google-html-4096 | 0.947 | 0.927 | 6238 | 6588 |
| google-html-65536 | 0.798 | 0.806 | 4846 | 6069 |
| ssz-signed-block | 0.631 | 0.620 | 3030 | 4803 |
| ssz-vote | 1.314 | 1.336 | 9662 | 7350 |
| ssz-column-46k | 0.862 | 0.869 | 7033 | 8160 |
| incompressible-16 | 0.591 | 0.597 | 1549 | 2622 |
| incompressible-100 | 0.599 | 0.606 | 7258 | 12110 |
| incompressible-1024 | 0.884 | 0.882 | 52230 | 59068 |
| incompressible-4096 | 0.751 | 0.757 | 69405 | 92459 |
| incompressible-65536 | 0.933 | 0.924 | 58900 | 63147 |
| repeat-1 | 5.521 | 5.553 | 15122 | 2739 |
| repeat-3 | 0.838 | 0.832 | 2169 | 2588 |
| repeat-7 | 0.744 | 0.745 | 2339 | 3145 |

## Review-driven before/after results

On the varied Alice corpus, the original byte-tail decoder measured
0.321–0.323 at 4 KiB and 0.351–0.356 at 64 KiB. First/last overlapping word
copies raised those to 0.560–0.561 and 0.604–0.605 in the diagnostic run.
The two stores cover exactly the remaining tag span. For 8–15 bytes they are
8-byte stores, and for 4–7 bytes they are 4-byte stores. The latter read of a
backreference may see the first store; `overlap_source` proves that it still
matches the sequential Snappy specification. Spans of 2–3 use the same
construction with two-byte stores; zero or one byte finishes directly.
Small-offset seed expansion and offset-one fills remain separate.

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

## CI follow-up for narrow tails

Revision `b6beece` passed every correctness, audit, kernel and native CI check,
but the first Alice 4 KiB round failed the unchanged speed gate on AMD EPYC
9V74: 0.465 initially and 0.468 on its single retry. Its second Alice 4 KiB
round also initially failed at 0.462, then passed its retry at 0.531; the
remaining 64 class/round conditions passed without a retry.
The [failed run](https://github.com/NyxFoundation/snappy-asm/actions/runs/52837819944)
is retained as evidence; its local green measurements did not establish CI
acceptance.

The follow-up replaces remaining 2–3-byte loops with proved first/last halfword
copies and gives 0–1-byte tails a direct finish. On the local Alice diagnostic,
the old first/last 8-/4-byte implementation reached 0.554–0.556 at 4 KiB;
adding halfword tails reached 0.568 and the direct singleton finish reached
0.574–0.575. These diagnostics motivate the change, not a relaxation of the
full varied-corpus gate. The full follow-up local run passed all 66 conditions, with a minimum ratio
of 0.553; its figures are in the table above. CI acceptance is reported in
the PR after publication. The exact error-output and all-input theorem
contracts remain unchanged.

## Entry alignment

The emitter places `.p2align 6` immediately before each of the five public
function labels. No Program, instruction, table byte, proof, or benchmark
input changes from reviewed revision `f6c139ab86eab559cd367b1e1ea2e1f575f23356`.
Padding belongs outside the function. The all-layout machine theorems still
apply; no alignment assumption is added to their preconditions.

`tests/x86-64/check_alignment.py` removes exactly that one directive and
compares each source file byte for byte with the reviewed revision. It then
links both versions with GCC and Clang as PIE and shared libraries, after
0/1/17/63 bytes of preceding code. Every function and table symbol must have
identical contents and size, and each new entry must be divisible by 64 both
in the ELF and when the shared library is loaded. Missing alignment and
changed-byte negative controls must fail.

CI runs the unchanged 66 class/round conditions on four additional independent
Ubuntu 24.04 runners, recording the CPU model and every initial/retry sample.
These runner labels do not select a CPU model. Report the observed per-model
minima, including failed initial attempts, rather than inferring an AMD or
Intel model from the runner label. The earlier successful `f6c139a` CI run
used AMD EPYC 7763, not 9V74, and had a minimum ratio of 0.516.

### Two complete CI executions at 157f67e

The [run and its rerun](https://github.com/NyxFoundation/snappy-asm/actions/runs/52851548300)
executed ten jobs with the same 33 classes, two rounds, 400 interleaved samples
and unchanged single-retry rule. GCC was 13.3.0 and Rust 1.97.1 on every host.
Minima include initial failures even if their permitted retry passed.

| Attempt / job | CPU | Minimum ratio | Speed result |
| --- | --- | ---: | --- |
| 1 / proofs-and-audit | EPYC 9V74 | 0.508936 | Pass, only 1.79% relative margin over 0.5 |
| 1 / sample 1 | EPYC 9V74 | 0.551467 | Pass |
| 1 / sample 2 | EPYC 7763 | 0.547272 | Pass |
| 1 / sample 3 | Xeon 6975P-C | 0.425443 | Fail, 16/100-byte incompressible |
| 1 / sample 4 | Xeon 6975P-C | 0.429952 | Fail, 16/100-byte incompressible |
| 2 / proofs-and-audit | Xeon Platinum 8573C | 0.308299 | Fail, 16/100-byte incompressible |
| 2 / sample 1 | Xeon 6975P-C | 0.429169 | Fail, 16/100-byte incompressible |
| 2 / sample 2 | EPYC 9V74 | 0.518222 | Pass, less than 5% relative margin |
| 2 / sample 3 | EPYC 9V74 | 0.522466 | Pass, less than 5% relative margin |
| 2 / sample 4 | EPYC 7763 | 0.547622 | Pass |

Both full jobs passed the proofs, audit, kernel replay, deterministic emission,
linked-byte comparison, native differential/ABI/memory tests and CRC checks.
The second full job failed only its block speed gate. The four failed speed
jobs remain failures; neither the threshold nor any workload was removed.
The first aligned local full run also failed: lcet10 4 KiB round 1 measured
0.497377 initially and 0.492452 on retry. A separate asyoulik 4 KiB initial
0.497911 passed its retry at 0.530118. These are not green local measurements.

### Historical diagnosis and rejected candidate

Alignment fixes entry placement, not a universal throughput bound. Identical
native bytes on four 9V74 instances produced per-job minima from 0.508936 to
0.551467. We have not isolated this runner variation to a particular CPU event;
hardware counters were unavailable locally. Calling it solely branch prediction,
frequency scaling, or alignment would exceed the evidence.

The Intel failures are systematic on the short cases. For example, sample 3
on 6975P-C measured about 12.13 ns per 16-byte decode versus snap's 5.16 ns.
The benchmark includes context initialization and a native ABI call; that fixed
work is material at this scale. Local experiments changing short-literal dispatch,
removing completed-tag zero writes, using zeroing XORs, or adding a single-literal
fast prefix did not improve the measured text/short-case minima. None is shipped.

A diagnostic keeping the assembly identical and initializing only context words
10 through 13 measured these ratios on the local 8945HS:

| Case | Full context initialization, two rounds | Partial initialization, two rounds |
| --- | --- | --- |
| Incompressible 16 bytes | 0.593844 / 0.608124 | 0.713071 / 0.779762 |
| Incompressible 100 bytes | 0.671865 / 0.668766 | 0.736410 / 0.728014 |
| Alice 4 KiB | 0.596683 / 0.597803 | 0.609863 / 0.606132 |
| Alice 64 KiB | 0.612142 / 0.624168 | 0.646791 / 0.641520 |

The owner rejected this candidate because the small improvement does not justify
expanding Rust's unsafe initialization boundary. It remains a historical local
experiment only: the shipped benchmark and consumer initialize all 32 words.
The native theorem
quantifies over arbitrary 256-byte contexts and does not require zero unused
words, so its native memory/result/SysV contract need not change. However, the
Rust `MaybeUninit` representation, raw-pointer accesses, initialized result
reads, full live/disjoint context span and every failure path require explicit
FFI review and tests. The diagnostic is not a completed Rust correctness proof,
is not measured on the CI Intel hosts, and does not establish the missing 9V74
margin. Optimizing only the benchmark while leaving production initialization
unchanged would not be acceptable. No diagnostic code is in the release.

### Revised contract and all 15 historical CI jobs

The documentation-only head `90bcd14` added five jobs to the ten above:
EPYC 9V45 minima 0.545584 / 0.544522 / 0.541649 (passes), Intel 6975P-C
0.515292 (pass), and Intel 8573C 0.318369 (failure). On 8573C, lcet10 64 KiB
also failed the former gate at 0.491868 on retry. The
[run](https://github.com/NyxFoundation/snappy-asm/actions/runs/52855582499)
retains all results.

The following applies the new formula to every initial and retry sample summary
from all 15 jobs; it does not claim those old runs used the new gate. New CI
executes the revised checker against the same 33 classes and two rounds.

| CPU | Jobs | Minimum ratio, >=4 KiB | Maximum added ns/call, <4 KiB | Revised limits |
| --- | ---: | ---: | ---: | --- |
| EPYC 9V74 | 4 | 0.508936 | 8.214844 | Within both |
| EPYC 7763 | 2 | 0.547272 | 6.417969 | Within both |
| EPYC 9V45 | 3 | 0.541649 | 5.671875 | Within both |
| Xeon 6975P-C | 4 | 0.526475 | 8.742187 | Within both |
| Xeon Platinum 8573C | 2 | 0.491788 | 15.074219 | Within both |

The large-block floor detects substantial regressions while accommodating the
observed 0.49–0.51 text cases and runner variation. The absolute short-message
limit reflects end-to-end impact: the older Intel 16-byte example added about
7 ns despite failing a ratio test. The largest observed short-case addition
across all 15 jobs is 15.07 ns, below the approved 50 ns limit. No fixed amount
is subtracted from either measured runtime.

`--negative-control` builds the exact original assembly at
`dcfb3271584471448f012afba24244064af65b55` with today's identical benchmark
and full context initialization. It measures Alice, asyoulik, lcet10 and plrabn12
at 4/64 KiB, retaining every initial/retry sample, and requires at least one
text condition to fail 0.4. The full proof CI job runs this control; the four
additional speed jobs measure the current artifact. Current-run measurements
and the failing old-assembly conditions are reported in the PR.

On the local 8945HS, the revised checker passed all 66 current-artifact
conditions without a retry: the minimum large-block ratio was 0.498623
(asyoulik 4 KiB round 1), and the maximum short-call addition was 5.480469 ns
(16-byte incompressible round 1). The old `dcfb327` artifact still failed
Alice 4 KiB at 0.321759 / 0.326403 and Alice 64 KiB at 0.363456 / 0.359826
on the permitted retries. Those four text conditions remain below 0.4;
the negative control does not assume that a 0.41 condition must fail.
All 16 selected old-assembly conditions failed after retry in this run:

| Old `dcfb327` text | 4 KiB, round 0 / 1 | 64 KiB, round 0 / 1 |
| --- | --- | --- |
| Alice | 0.321759 / 0.326403 | 0.363456 / 0.359826 |
| asyoulik | 0.316343 / 0.323335 | 0.366642 / 0.367366 |
| lcet10 | 0.313483 / 0.313516 | 0.345423 / 0.348110 |
| plrabn12 | 0.338098 / 0.338525 | 0.357151 / 0.355095 |

## Short-offset optimization

An earlier measured candidate used byte copies for offsets 2–7. Its period-7
class reached only 0.469/0.483 of snap and missed the gate. The final candidate
copies eight seed bytes sequentially, then changes the effective offset to a
multiple of the original period that is at least eight; subsequent bounded
word loads therefore read already-produced bytes. The all-input machine proof
uses `copyBack_period` to show equivalence to the original sequential copy.
The first optimized comparison reached 0.738/0.735 for period 7; the final
released-artifact measurement above confirms that improvement. Both versions
preserved every output byte after the completed-tag prefix on rejection.


## Limits

The previous repeated-block measurements (including its green CI run) are
historical, not evidence for the varied-corpus acceptance condition. Empty or
very short messages can still have higher ABI/context overhead than snap;
the gate includes varied 16/100/1,024-byte incompressible inputs and 256-byte
synthetic votes, but makes no universal short-message or cold-cache claim.
Actual Verity receive-path timings belong to the consumer integration. The
independent review's broader malformed-input fuzzing remains separate from
this PR's deterministic CI corpus.
