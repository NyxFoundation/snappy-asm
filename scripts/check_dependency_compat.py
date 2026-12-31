#!/usr/bin/env python3
"""Check compatible consumer constraints without updating this crate's lockfile."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def check_case(directory, cc, futures):
    (directory / "src").mkdir(parents=True)
    (directory / "src/lib.rs").write_text("pub use snappy_asm::block_length;\n")
    manifest = f'''[package]
name = "dependency-compatibility-consumer"
version = "0.1.0"
edition = "2024"
[dependencies]
snappy-asm = {{ path = {json.dumps(str(ROOT))} }}
futures = "={futures}"
[build-dependencies]
cc = "={cc}"
'''
    (directory / "Cargo.toml").write_text(manifest)
    env = dict(os.environ, CARGO_TARGET_DIR=str(directory / "target"))
    metadata = json.loads(subprocess.check_output(
        ["cargo", "+1.97.1", "metadata", "--format-version", "1"], cwd=directory, env=env, text=True))
    for name, expected in [("cc", cc), ("futures", futures)]:
        versions = {p["version"] for p in metadata["packages"] if p["name"] == name}
        assert versions == {expected}, (name, versions, expected)
    print(f"consumer resolves cc={cc}, futures={futures}")


def main():
    with tempfile.TemporaryDirectory(prefix="snappy-dependency-compat-") as temporary:
        for index, versions in enumerate([("1.4.4", "0.3.34"), ("1.5.0", "0.3.34"),
                                          ("1.16.0", "0.3.34"), ("1.4.4", "0.3.33")]):
            check_case(Path(temporary) / str(index), *versions)


if __name__ == "__main__":
    main()
