# Measurement-only investigation

No production optimization is implemented by these probes. Verity remains on
Rust `snap`; its assembly receive PRs are held. Run on an otherwise idle runner,
record its CPU model, and keep every sample, including regressions.

Run the **Manual performance investigation** workflow (`measurements.yml`)
using `workflow_dispatch`; it does not run on pull requests or pushes. A newly
added dispatch workflow becomes available after it reaches the default branch.
The explicit bash shell uses `-e -o pipefail`, including for the `integers.py |
tee` pipeline. Script/build/linkage failures fail the job, while measured
no-regression failures remain explicit `accepted: false` observations. Regular
Rust CI tests pipeline failure propagation without running the investigation.

`integers.py VERITY_REPOSITORY BUILD_DIRECTORY OUTPUT.json` archives three exact
Verity revisions, adds the identical `integer_probe.rs` example only in temporary
directories, and builds separate binaries with Rust 1.97.1 and locked dependencies.
Each revision uses a separate Cargo target directory. Archive source timestamps
can precede existing fingerprints: sharing a target can silently reuse the wrong
workspace library. Before any timing, `nm` must show no native entries for Rust,
decode only for #99, and decode plus encode for #100. Binary hashes and checked
entry inventories are retained with the results. Earlier exploratory runs
without this guard are invalid and must not be used as performance evidence.
It measures canonical 1–10 byte u64 encode/decode and streaming decode, plus the
public req/resp codec's request and response receive/send APIs. All three use the
same Rust Snappy implementation and libp2p 0.57. The whole codec includes async
prefix I/O, SSZ, framing, CRC, allocation and compression; the immediate in-memory
stream excludes TCP/QUIC scheduling and network latency. Those layers are not
claimed as measured here. Valid whole-path payloads use 1–4 byte length prefixes;
5–10 byte u64 values exceed the protocol cap and are measured only as integers.

Each case pins the three processes to the same available CPU, rotates/reverses
their measurement order, warms up eight times and keeps 100 samples. The block
offset advances between samples even when a batch contains fewer than 64 calls;
large cases must not repeatedly train on just the first two blocks. Minimum and
median nanoseconds and every raw sample are retained.
Acceptance is **every whole-path ratio >= 1.0**, separately for decode-only and
decode+encode; a JSON `accepted: false` is an actual unmet condition, never a
claim that the change is fast enough. The CI collection job completes even for
slow measurements so all CPUs' evidence can be uploaded. It is an investigation,
not authorization to merge or lower the condition. No retry replaces a result.

`cargo run --locked --release --example breakdown` separates existing raw native
and snap decoding with reused versus allocated output, full initialized ABI
calls, length checks, allocation/zero fill, memcpy and native CRC. It uses 64
different blocks per class and rotates operations over 200 retained samples.
`python3 measurements/crc.py` compares the unchanged native CRC against pinned
snap 1.1.2 software tables and its real SSE4.2 feature dispatch, verifying all
reference source bytes against the registry archive as in the existing oracle.
`receive_bench` measures the complete Rust frame/raw adapters against the prior
reader, using the same reviewed varied corpus. `scripts/check_corpus.py DIR`
fetches hash-pinned text/list files; set `SNAPPY_CORPUS_DIR=DIR` when running it.

These are independent cost probes, not an additive profiler: caches, inlining,
validation, allocation and combined work interact. The empty native call and
length comparison bound fixed ABI/context/validation overhead, not a pure call
instruction. Large repeat blocks stress overlapping copy; random blocks stress
literal copy. Neither is a substitute for varied real-data producer benchmarks.
