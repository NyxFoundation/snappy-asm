#!/usr/bin/env python3
"""Emit twice, compare exact release bytes, and validate the committed manifest."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
GENERATED = ROOT / "asm/x86-64/generated"
EMITTER = ROOT / ".lake/build/bin/emit"


def check_inventory(expected: set[str], actual: set[str]) -> None:
    assert actual == expected, "release inventory differs from source entrypoints"


def inventory_controls(expected: set[str]) -> None:
    for actual in (expected - {next(iter(expected))}, expected | {"unregistered.s"}):
        try:
            check_inventory(expected, actual)
        except AssertionError:
            continue
        raise AssertionError("release inventory mutation survived")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="update release artifacts")
    args = parser.parse_args()
    manifest = {}
    names = subprocess.check_output([str(EMITTER), "--list"], text=True).splitlines()
    assert names and len(names) == len(set(names)), "invalid source entrypoint inventory"
    for name in names:
        assert name and all(c.islower() or c.isdigit() or c == "-" for c in name), name
        command = [str(EMITTER), name]
        first = subprocess.check_output(command, cwd=ROOT)
        second = subprocess.check_output(command, cwd=ROOT)
        assert first == second, f"nondeterministic output: {name}"
        path = GENERATED / f"{name}.s"
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(first)
        assert path.read_bytes() == first, f"stale assembly: {name}"
        manifest[str(path.relative_to(ROOT))] = hashlib.sha256(first).hexdigest()
    expected = {f"{name}.s" for name in names}
    check_inventory(expected, {path.name for path in GENERATED.glob("*.s")})
    inventory_controls(expected)
    manifest["include/nyx_snappy.h"] = hashlib.sha256(
        (ROOT / "include/nyx_snappy.h").read_bytes()).hexdigest()
    encoded = json.dumps(manifest, indent=2, sort_keys=True) + "\n"
    path = GENERATED / "manifest.json"
    if args.write:
        path.write_text(encoded)
    assert path.read_text() == encoded, "stale release manifest"
    print(f"{len(names)} proved programs reproduced twice; hashes and inventory controls pass")


if __name__ == "__main__":
    main()
