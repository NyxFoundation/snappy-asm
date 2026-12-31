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


def compile_benchmark(cc, directory, source):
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
    prefix += "pub fn software(bytes: &[u8]) -> u32 { CheckSummer { sse42: false }.crc32c_masked(bytes) } }\n"
    rust.write_text(prefix + (ROOT / "tests/x86-64/benchmark.rs").read_text())
    obj, binary = directory / "crc.o", directory / "benchmark"
    subprocess.run([cc, "-c", str(ROOT / "asm/x86-64/generated/masked-crc32c.s"), "-o", str(obj)], check=True)
    subprocess.run(["rustc", "+1.97.1", "--edition=2021", "-O", str(rust), "-C", f"link-arg={obj}",
                    "-o", str(binary)], env=dict(os.environ, OUT_DIR=output), check=True)
    return binary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", choices=("gcc", "clang"), default="gcc")
    parser.add_argument("--require-ratio", type=float, default=0.5)
    args = parser.parse_args()
    source = reference_sources()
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
