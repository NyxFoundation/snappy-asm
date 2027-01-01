#!/usr/bin/env python3
"""Benchmark released assembly against snap 1.1.2 with SSE4.2 disabled."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile
import tarfile
import tomllib

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = ROOT / "tests/oracle/Cargo.toml"


def reference_sources():
    metadata = json.loads(subprocess.check_output(
        ["cargo", "+1.97.1", "metadata", "--locked", "--format-version", "1", "--manifest-path", str(MANIFEST)],
        text=True))
    package = next(p for p in metadata["packages"] if p["name"] == "snap")
    assert package["version"] == "1.1.2"
    directory = Path(package["manifest_path"]).parent
    lock = tomllib.loads(MANIFEST.with_name("Cargo.lock").read_text())
    checksum = next(p["checksum"] for p in lock["package"] if p["name"] == "snap")
    archive = directory.parents[2] / "cache" / directory.parent.name / "snap-1.1.2.crate"
    assert hashlib.sha256(archive.read_bytes()).hexdigest() == checksum
    with tarfile.open(archive) as crate:
        for member in crate.getmembers():
            relative = Path(member.name).relative_to("snap-1.1.2")
            if member.isfile() and relative.suffix == ".rs":
                assert (directory / relative).read_bytes() == crate.extractfile(member).read()
    return directory / "src"


def compile_benchmark(cc, directory, source, program="benchmark.rs", entries=("masked-crc32c",)):
    build = subprocess.run(["cargo", "+1.97.1", "build", "--locked", "--release", "--message-format=json",
                            "--manifest-path", str(MANIFEST)], capture_output=True, text=True, check=True)
    messages = [json.loads(line) for line in build.stdout.splitlines() if line.startswith("{")]
    output = next(m["out_dir"] for m in messages if m["reason"] == "build-script-executed" and
                  "snap" in m["package_id"])
    rust = directory / "benchmark.rs"
    prefix = "#![allow(dead_code)]\n" + "\n".join(
        f"#[path = {json.dumps(str(source / (name + '.rs')))}] mod {name};"
        for name in ("bytes", "crc32_table"))
    prefix += f"\nmod reference {{ include!({json.dumps(str(source / 'crc32.rs'))});\n"
    prefix += "pub fn software(bytes: &[u8]) -> u32 { CheckSummer { sse42: false }.crc32c_masked(bytes) }\n"
    prefix += "pub fn automatic(bytes: &[u8]) -> u32 { CheckSummer::new().crc32c_masked(bytes) } }\n"
    rust.write_text(prefix + (ROOT / "tests/x86-64" / program).read_text())
    binary, objects = directory / "benchmark", []
    for entry in entries:
        obj = directory / f"{entry}.o"
        subprocess.run([cc, "-c", str(ROOT / f"asm/x86-64/generated/{entry}.s"), "-o", str(obj)], check=True)
        objects += ["-C", f"link-arg={obj}"]
    subprocess.run(["rustc", "+1.97.1", "--edition=2021", "-O", str(rust), *objects,
                    "-o", str(binary)], env=dict(os.environ, OUT_DIR=output), check=True)
    return binary


def fold_gate(rows):
    """Each folding entry must beat the table entry, by a lot on long inputs. The table is cached
    here, which favors it."""
    for length, least in {127: 1.1, 65536: 2.0}.items():
        snap, fold, table, copy_snap, copy = rows[length]
        table_ns = snap / table
        assert table_ns / (snap / fold) >= least, f"folding speed gate at {length} bytes"
        assert table_ns / (copy_snap / copy) >= least, f"copying speed gate at {length} bytes"


def folding(cc, source):
    entries = ("masked-crc32c", "masked-crc32c-clmul", "copy-crc32c-clmul")
    with tempfile.TemporaryDirectory(prefix="snappy-fold-bench-") as directory:
        binary = compile_benchmark(cc, Path(directory), source, "fold_benchmark.rs", entries)
        print("| Bytes | snap ns | Folding | Table | memcpy + snap ns | Copying |")
        print("| ---: | ---: | ---: | ---: | ---: | ---: |", flush=True)
        result = subprocess.check_output([str(binary)], text=True)
    print(result, end="")
    rows = {int(row[0]): row[1:] for row in
            ([float(cell) for cell in line.strip("|").split("|")] for line in result.splitlines())}
    fold_gate(rows)
    # As slow as the table entry, the folding entries would not pass.
    slow = {length: [snap, table, table, copy_snap, copy_snap * table / snap]
            for length, (snap, _, table, copy_snap, _) in rows.items()}
    try:
        fold_gate(slow)
    except AssertionError:
        return
    raise AssertionError("the folding speed gate accepted the speed of the table entry")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", choices=("gcc", "clang"), default="gcc")
    parser.add_argument("--require-ratio", type=float, default=0.5)
    parser.add_argument("--folding", action="store_true",
                        help="print the folding entries beside snap with SSE4.2, and require that they beat the table")
    args = parser.parse_args()
    source = reference_sources()
    if args.folding:
        return folding(args.cc, source)
    with tempfile.TemporaryDirectory(prefix="snappy-bench-") as directory:
        binary = compile_benchmark(args.cc, Path(directory), source)
        result = subprocess.check_output([str(binary)], text=True)
    cpu = next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
               if line.startswith("model name"))
    print(json.dumps({"cpu": cpu, "platform": platform.platform(), "compiler":
                      subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
                      "rustc": subprocess.check_output(["rustc", "+1.97.1", "--version"], text=True).strip(),
                      "bytes": 10 * 1024 * 1024, "chunk": 65536, "trials": 400, "warmup_pairs": 8,
                      "sampling": "interleaved pairs with reversed order"}))
    print(result, end="")
    rounds = [json.loads(line) for line in result.splitlines()]
    assert len(rounds) == 2 and all(r["ratio"] >= args.require_ratio for r in rounds), "CRC speed gate"


if __name__ == "__main__":
    main()
