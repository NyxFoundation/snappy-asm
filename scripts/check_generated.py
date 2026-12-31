#!/usr/bin/env python3
"""Emit twice, compare exact release bytes, and validate the committed manifest."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
GENERATED = ROOT / "asm/x86-64/generated"
NAMES = ("read-u24", "write-u24", "masked-crc32c")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="update release artifacts")
    args = parser.parse_args()
    manifest = {}
    for name in NAMES:
        command = [str(ROOT / ".lake/build/bin/emit"), name]
        first = subprocess.check_output(command, cwd=ROOT)
        second = subprocess.check_output(command, cwd=ROOT)
        assert first == second, f"nondeterministic output: {name}"
        path = GENERATED / f"{name}.s"
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(first)
        assert path.read_bytes() == first, f"stale assembly: {name}"
        manifest[str(path.relative_to(ROOT))] = hashlib.sha256(first).hexdigest()
    manifest["include/nyx_snappy.h"] = hashlib.sha256(
        (ROOT / "include/nyx_snappy.h").read_bytes()).hexdigest()
    encoded = json.dumps(manifest, indent=2, sort_keys=True) + "\n"
    path = GENERATED / "manifest.json"
    if args.write:
        path.write_text(encoded)
    assert path.read_text() == encoded, "stale release manifest"
    print("Three proved programs reproduced twice; assembly and header hashes match")


if __name__ == "__main__":
    main()
