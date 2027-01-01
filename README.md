# snappy-asm

Snappy codecs with x86-64 machine refinement in Lean and Kraken.

The library provides u24 little-endian read/write, masked CRC-32C, a raw-block
length query, and complete raw Snappy decompression. Every entry has total
machine refinement, exact rejection behavior, memory ownership and System V
return proofs. CRC uses a proved 16 KiB slicing table. Block copies use bounded
128-byte literal groups using baseline SSE2, scalar word tails, and proved
overlapping-copy paths. The Rust crate adds bounded asynchronous frame reading,
allocation and safe FFI. Compression remains outside this crate.
Two further CRC entries use PCLMULQDQ and no table, one of them while copying; Rust callers reach them
through `Clmul::detect()`, which checks the CPU.
See the [frame primitives contract](docs/design/frame-primitives.md), the
[folding contract](docs/design/crc-folding.md) and the
[raw-block contract](docs/design/block-decompression.md). Receiving one length-prefixed,
framed message has [its own contract](docs/design/receive-step.md); Rust callers use
`Clmul::receive_message`, or `Clmul::receive_length` to see the length first and to give the frames a
lower limit.

The root Cargo package is `snappy-asm`. Consumers use a Cargo git dependency
with an exact `rev` and call `snappy_asm::{block_length, decompress_block,
read_framed, masked_crc32c, read_u24_le}`. Cargo assembles the same repository's
committed `.s`; it never invokes Lean, downloads assembly, or maintains a
second vendor/checksum set. See the [Rust integration contract](docs/design/rust-crate.md)
for the API, provenance, target restriction and consumer validation.

**Performance:** raw block decoding is faster than Rust `snap` on large compressible
blocks: 1.14 to 1.56 times its speed on 64 KiB of text, tables, markup and SSZ-shaped data
on one Ryzen 9 PRO 8945HS ([measurements](docs/design/block-performance.md#fast-path)).
The framed reader is still slower, because it uses the table checksum. Use `snap` when its
speed is the priority. Before the decoder's fast path, for 64 KiB `alice29.txt` blocks, the
complete framed reader delivered **0.5515–0.5595 times snap's throughput**, and raw
decoding 0.5321–0.5587 times.
These are four CI samples on EPYC 7763 and Xeon 6973P-C, Rust 1.97.1, using
64 different blocks, alternating measurements and minimum times; small inputs
can behave differently. [Measurements at 9be1db9](https://github.com/NyxFoundation/snappy-asm/actions/runs/52900920700)
and their method are documented in [measurements/README.md](measurements/README.md).
Verity will continue using Rust `snap` for now. Integration remains **on hold**
until the complete receive path matches or exceeds snap on every tested CPU.

```toml
[dependencies]
snappy-asm = { git = "https://github.com/NyxFoundation/snappy-asm", rev = "fda485205cdad36f63f32ab1a6b95b1c3abda6d1" }
```

Pin a commit whose `proofs-and-audit` and `rust-crate` checks have both succeeded.
Check the example revision's [native](https://github.com/NyxFoundation/snappy-asm/actions/runs/52979669560)
and [Rust](https://github.com/NyxFoundation/snappy-asm/actions/runs/52979669583)
CI results before use. For production adoption, also require that revision to be in
`master` history. The revision above is an example, not an approval to deploy. Repository branch protection is managed by the owner.

```sh
cargo test --locked --all-targets
cargo run --locked --example native_image
python3 scripts/check_rust_image.py target/debug/examples/native_image
python3 scripts/check_git_consumer.py
```

```sh
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_audit.py
python3 scripts/check_contract_lock.py
python3 scripts/check_emitted.py
python3 scripts/check_kernel.py
python3 scripts/check_generated.py
python3 tests/x86-64/check_table_image.py --cc gcc
python3 tests/x86-64/check_table_image.py --cc clang
cargo build --locked --release --manifest-path tests/oracle/Cargo.toml
python3 tests/x86-64/check.py --cc gcc
python3 tests/x86-64/check.py --cc clang
python3 tests/x86-64/receive_check.py
python3 tests/x86-64/build_google.py /tmp/snappy-google-reference
python3 tests/x86-64/block_check.py --cc gcc --google-library /tmp/snappy-google-reference/build/libsnappy.so --google-source /tmp/snappy-google-reference/source
python3 tests/x86-64/block_check.py --cc clang --google-library /tmp/snappy-google-reference/build/libsnappy.so --google-source /tmp/snappy-google-reference/source
python3 tests/x86-64/benchmark.py --cc gcc
python3 tests/x86-64/block_benchmark.py --cc gcc --google-source /tmp/snappy-google-reference/source
```

Lean is pinned to 4.37.0 and Kraken to
`731afe19bf6296926bd1e38f134975c8498fdbfd`. The only architectural reference is
[goldilocks-asm](https://github.com/NyxFoundation/goldilocks-asm): executable
specification, total machine proof, and deterministic assembly emitted from the
same Lean `Program`. See the [implementation plan](docs/design/plan.md).

The initial native target is x86-64 Linux with the GNU/System V ABI.
Unsupported targets must fail explicitly. No Rust fallback is provided.
Native checks require GCC, Clang, CMake, Git, Python 3.11+ and Rust/Cargo 1.97.1
(for the Rust crate and independent `snap` test oracle). The Google reference build uses a
fresh directory and downloads the pinned source commit. The release `.s` and
C header need no Lean or Rust at integration time. CI repeats the build, audit, generation and native
checks. The table CRC is scalar and requires no extension; the two folding entries require
PCLMULQDQ. The block decoder
uses baseline SSE2 `movdqu` with caller-save XMM0; it needs neither AVX nor
runtime CPU dispatch.

MIT licensed. Copyright (c) 2026 Nyx Foundation.
