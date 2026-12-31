---
title: Real-message receive measurement
last_updated: 2026-12-31
tags:
  - networking
  - performance
  - experiments
---

# Real-message receive measurement

The owner selected actual Verity req/resp messages as the acceptance workload.
Text files remain reference results. This experiment measures the complete
receive CPU path rather than adding isolated CRC and decompression times.
It changes no production crate, assembly, proof or Kraken definition.

## Inputs and privacy

Start the latest `orb-devnet-1` Izar devnet in a uniquely named enclave with a
private work directory after checking disk space and recording existing Docker
containers. Stop and remove only that enclave, its Verity container and the
engine/services created for it. Keep existing containers intact.

A temporary recorder wraps the current beacon codec's response reader. A local
collector uses Verity's actual libp2p service to request Status, blocks, execution
payload envelopes and columns over multiple slots. Preserve peer-produced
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
one Rust-to-native invocation; native-to-Rust callbacks perform ready reads and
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

Group messages by source, protocol and power-of-two output-size band. Cycle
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
