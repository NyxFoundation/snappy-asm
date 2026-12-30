# snappy-asm

Snappy codecs with x86-64 machine refinement in Lean and Kraken.

The first unit provides u24 little-endian read/write and masked CRC-32C with
total machine refinement, memory ownership and System V return proofs. CRC
uses a proved 16 KiB slicing table and requires no optional CPU extensions.
Raw block decoding, complete framing and compression remain planned work.
See the [ABI and verification contract](docs/design/frame-primitives.md).

```sh
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_audit.py
python3 scripts/check_kernel.py
python3 scripts/check_generated.py
python3 tests/x86-64/check_table_image.py --cc gcc
python3 tests/x86-64/check_table_image.py --cc clang
cargo build --locked --release --manifest-path tests/oracle/Cargo.toml
python3 tests/x86-64/check.py --cc gcc
python3 tests/x86-64/check.py --cc clang
```

Lean is pinned to 4.35.0 and Kraken to
`58b530af382b0739e72531ff0a153f284b792873`. The only architectural reference is
[goldilocks-asm](https://github.com/NyxFoundation/goldilocks-asm): executable
specification, total machine proof, and deterministic assembly emitted from the
same Lean `Program`. See the [implementation plan](docs/design/plan.md).

The initial native target is x86-64 Linux with the GNU/System V ABI.
Unsupported targets must fail explicitly. No Rust fallback is provided.
Native checks require GCC, Clang, Python 3.11+ and Rust/Cargo 1.97.1 (only for the
independent `snap` test oracle). The release `.s` and C header need no Lean or
Rust at integration time. CI repeats the build, audit, generation and native
checks. Assembly is scalar and requires no SSE4.2 CRC extension.

MIT licensed. Copyright (c) 2026 Nyx Foundation.
