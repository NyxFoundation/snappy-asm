# snappy-asm

Snappy codecs with x86-64 machine refinement in Lean and Kraken.

This initial repository establishes the pinned build, context ABI, plan and
declaration-wide axiom audit. It does not yet deliver a Snappy implementation.
Each implementation unit is developed and verified in a separate pull request.

```sh
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_audit.py
```

Lean is pinned to 4.35.0 and Kraken to
`58b530af382b0739e72531ff0a153f284b792873`. The only architectural reference is
[goldilocks-asm](https://github.com/NyxFoundation/goldilocks-asm): executable
specification, total machine proof, and deterministic assembly emitted from the
same Lean `Program`. See the [implementation plan](docs/design/plan.md).

The initial native target is x86-64 Linux with the GNU/System V ABI.
Unsupported targets must fail explicitly. No Rust fallback is provided.

MIT licensed. Copyright (c) 2026 Nyx Foundation.
