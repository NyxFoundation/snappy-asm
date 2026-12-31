---
title: Real-message receive measurement
last_updated: 2026-12-31
tags:
  - networking
  - performance
  - experiments
---

# Real-message receive measurement

> **Correction, 2026-12-31.** The figures per message in this document are biased. The harness
> chose which receiver to time first from the parity of the message index, so for a given
> message it was always the same one, and that one paid for loading the input into the cache.
> About half the ratios are too low and half too high. Group ratios are not affected: there the
> order alternates. The corrected harness and its figures are in
> [the receive plan](clmul-receive-plan.md#equal-caches); these prototypes were not timed again.

The owner selected actual Verity req/resp messages as the acceptance workload.
Text files remain reference results. This experiment measures the complete
receive CPU path rather than adding isolated CRC and decompression times.
It changes no production crate, assembly, proof or Kraken definition.

## Result

Superseded as a candidate by [carry-less folding](clmul-receive-plan.md), which meets the
condition on every CPU measured. The capture and method below still apply.

Captured on 2026-12-31 from `orb-devnet-1`: 1,003 messages answered by Lighthouse,
Prysm (TCP) and Lodestar (QUIC) for 78 slots. 34 slots had no user transactions;
44 carried generated transfers, token, NFT, Safe, Seaport and swap calls and blobs.
Without blobs every column answer was empty.

| Message | Count | Bytes | Wire/bytes |
| --- | ---: | ---: | ---: |
| Block | 234 | 251,129-615,814 | 1.00 |
| Envelope, no transactions | 102 | 3,274-3,289 | 0.90-1.01 |
| Envelope, transactions | 120 | 42,010-367,955 | 0.52-0.77 |
| Column | 496 | 4,248-37,784 | 0.80-1.01 |
| Status, Ping, MetaData | 51 | 92, 8, 24 | |

A block is almost only XMSS signatures (about 256 votes of 2,264 bytes), so its frames
are sent uncompressed: CRC and copying decide its speed, not decompression.

Ratio is Rust time over prototype time; above one the prototype is faster. The lowest
values are over single messages, both fragment sizes and both runs, on a Ryzen 8945HS.

| Message | CRC32, three chains: lowest ratio / lowest 95% bound | Tables only: lowest ratio |
| --- | --- | --- |
| Block | 1.114 / 1.092 | 0.571 |
| Envelope, transactions | 1.040 / 1.031 | 0.689 |
| Envelope, no transactions | 3.34 / 3.30 | 1.69 |
| Column | 1.178 / 1.139 | 0.589 |
| Status, Ping, MetaData | 4.5 / 4.4 | 4.1 |

With the CRC32 instruction all 1,003 messages have a bound above one here. With tables
only, 932 of 936 block measurements and 479 of 480 of transaction-carrying envelopes
are slower than Rust.

Surrogates on hosted runners ([groups](https://github.com/NyxFoundation/snappy-asm/actions/runs/52922958022),
[single messages](https://github.com/NyxFoundation/snappy-asm/actions/runs/52925287141)),
three CRC32 chains, transaction-carrying envelopes, the weakest kind:

| CPU | Lowest single ratio / bound | Bounds below one |
| --- | --- | ---: |
| EPYC 7763 | 1.137 / 1.121 | 0 of 2,048 |
| EPYC 9V74 | 1.042 / 1.031 | 0 of 2,048 |
| EPYC 9V45 | 0.966 / 0.955 | 41 of 1,024 |
| Xeon 8573C | 1.058 / 1.047 | 0 of 1,024 |
| Xeon 6975P-C | 1.063 / 1.047 | 0 of 2,048 |

All other kinds stay above one on all of them; on the local CPU one surrogate block of
128 had a bound of 0.956 with 4 KiB fragments, and moved with its neighbours. Xeon 6973P-C has group results only
(lowest bound 1.174). On the local CPU the surrogates of transaction-carrying envelopes
are 6-17% slower relative to Rust than the captured ones as groups, so the 9V45 result
is probably pessimistic, but no captured message has been timed on that CPU.
Other groups differ by up to 9%, except two block groups of three messages (19-22%).

What this candidate lacked: a CRC32 instruction in the model, and a decoder that saves about 5% of the whole receive of a 40-65 KB
envelope on Zen 5, confirmed there with captured messages.

What the measurements also showed:

- `rep movsb`, first used for uncompressed frames, made captured blocks 0.6 times as
  fast as Rust: about 20 us instead of 1 us per 64 KiB for some offsets on Zen 4.
  Run 52915751174 predates the SSE2 copy and is superseded.
- `rust-one-pass` is the same single pass in Rust over `snap`'s block decoder and a
  one-chain CRC32. Its group ratios locally are 1.09-1.37 on the large messages, so part
  of the gain is not buffering frames twice and needs no assembly. On EPYC 7763 and 9V74
  it is slower than today's Rust on blocks (0.68-0.94).
- A block's time varies with its place in memory, 43-83 us for the same size. Output
  growth, glibc trimming and glibc's own `rep movsb` were ruled out; the cause is open.
- The local machine ran other work during the measurement. Paired sampling limits its
  effect; it does not remove it.

## Inputs and privacy

Start the latest `orb-devnet-1` Izar devnet in a uniquely named enclave with a
private work directory after checking disk space and recording existing Docker
containers. Stop and remove only that enclave, its Verity container and the
engine/services created for it. Keep existing containers intact.

A temporary recorder wraps the current beacon codec's response reader. A local
collector uses Verity's actual libp2p service to request Status, blocks, execution
payload envelopes, columns, Ping and MetaData over multiple slots. Preserve peer-produced
framing/compression; do not recompress these captures. Record missing columns
and peer error/empty responses. Validate Izar block types and XMSS signatures'
presence, without including their contents in reports.

Auxiliary inputs come from the checksum-pinned consensus-specs v1.7.3 mainnet
SSZ test archive. Decode their raw Snappy files and frame their SSZ with the
current Rust encoder. Clearly distinguish these re-encoded test containers
from peer-produced network messages. They are auxiliary coverage, not evidence
of the devnet's frequency distribution.

All captures and specification data stay outside the repository and CI. Export
only aggregate message/frame sizes and counts, compression sizes, and unordered
tag-type/length/offset-bucket histograms. No literal bytes, tag ordering, roots,
signatures, private keys or content-derived random seeds enter the profile.
Counts of distinct messages are exported, but their hashes are not.

The surrogate generator samples those histograms with a fixed independent seed,
creates fresh random literal bytes and valid back references, and computes new
frame checksums. These bytes need not be semantically valid SSZ blocks: the
receive codec treats block/envelope/column payloads as opaque SSZ. Status keeps
its fixed 92-byte shape and passes the same SSZ parser. Compare compressed-size
error and tag/frame distribution differences locally, and compare surrogate
performance against real messages before interpreting cross-CPU results.

## Measured boundary

The reference is the unchanged public beacon `Codec::read_response` at Verity
`f8838987e5d830e900ca1aad1551361f4d1ac002`; the build checks its codec, wire
implementations and lockfile hashes. Each measured input holds one successful
response message, including its response code and optional fork digest. Timing
includes varint, framing, CRC, decompression, allocation, the Rust adapter,
Status SSZ parsing, construction of the same public Response, and destruction.

The unproved C entry calls the existing vector decoder prototype and either
the software slicing-by-32 CRC prototype or three SSE4.2 CRC chains. It makes
one Rust-to-native invocation and copies uncompressed frames with SSE2 moves; native-to-Rust callbacks perform ready reads and
grow Rust-owned input/output buffers. The context remains fully initialized.
Input growth is bounded in 8 KiB steps and output grows only after a complete
data frame is available. Failure returns no output. SSE4.2 is checked before
hardware measurements; the software path does not execute CRC32 instructions.

Both readers use the same ready AsyncRead abstraction, with either all bytes
available or a 4 KiB maximum returned fragment. This measures the full CPU
receive path on delivered bytes, **not** network transit or decryption latency.
The callback prototype rejects Pending instead of implementing suspension;
it is not an async production adapter or a resolution of the earlier callback
versus resumable-entry contract. A speed result cannot establish stalled-peer
memory behavior, asynchronous fairness or actual TCP/QUIC interoperability.

## Sampling and limits

`--each` times every message on its own, visiting all messages in turn, because a
group mean hid the slowest ones. Groups are by source, protocol and power-of-two
output-size band. Cycle
different messages within each batch and rotate the starting index between
trials. Report message and distinct-message counts: a single auxiliary fixture
cannot demonstrate varied-input branch behavior. Retain 160 alternating paired
samples after 12 warmups, in two independent runs. Never keep only a fastest
run or remove slow retained samples.

Report actual time and paired geometric mean ratios with deterministic 95%
block-bootstrap intervals (groups of eight, 4,000 draws). A lower bound at least
one is descriptive evidence of no slowdown for that group, not a new relaxation
of the owner's condition. Mixed-group averages cannot guarantee every message
or every CPU. Any singleton, unmatched surrogate distribution, interval crossing
one, pending input, or unsupported CPU remains an explicit limitation.

Only the manual workflow measures synthetic data on multiple CPUs. Artifacts
contain timing arrays, source/compiler/CPU metadata and aggregate statistics;
the upload allowlist excludes generated payloads and source data. Production
proof/coverage/audit gates and branch protection remain unchanged.
