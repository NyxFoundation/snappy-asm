#!/usr/bin/env python3
"""Gate every varied-block corpus class at half of pinned snap throughput."""

import argparse
import json
from pathlib import Path
import platform
import subprocess
import tempfile

from benchmark import ROOT, MANIFEST, reference_sources
from block_fixtures import verify_source


def compile_benchmark(cc, directory):
    reference_sources()
    build = subprocess.run(["cargo", "+1.97.1", "build", "--locked", "--release", "--message-format=json",
                            "--manifest-path", str(MANIFEST)], capture_output=True, text=True, check=True)
    messages = [json.loads(line) for line in build.stdout.splitlines() if line.startswith("{")]
    snap = next(m for m in messages if m["reason"] == "compiler-artifact" and m["target"]["name"] == "snap")
    library = next(Path(path) for path in snap["filenames"] if path.endswith(".rlib"))
    obj, binary = directory / "block.o", directory / "benchmark"
    subprocess.run([cc, "-c", str(ROOT / "asm/x86-64/generated/decompress-block.s"), "-o", str(obj)], check=True)
    subprocess.run(["rustc", "+1.97.1", "--edition=2021", "-O",
                    str(ROOT / "tests/x86-64/block_benchmark.rs"), "--extern", f"snap={library}",
                    "-L", f"dependency={library.parent}", "-C", f"link-arg={obj}", "-o", str(binary)], check=True)
    return binary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", choices=("gcc", "clang"), default="gcc")
    parser.add_argument("--google-source", type=Path, required=True)
    parser.add_argument("--filter", help="local diagnostic subset; CI always checks all classes")
    args = parser.parse_args()
    source = args.google_source.resolve()
    verify_source(source)
    with tempfile.TemporaryDirectory(prefix="snappy-block-bench-") as directory:
        binary = compile_benchmark(args.cc, Path(directory))
        output = subprocess.check_output([str(binary), str(source / "testdata"), *([args.filter] if args.filter else [])], text=True)
    cpu = next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
               if line.startswith("model name"))
    print(json.dumps({"cpu": cpu, "platform": platform.platform(), "compiler":
                      subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
                      "rustc": subprocess.check_output(["rustc", "+1.97.1", "--version"], text=True).strip(),
                      "blocks_per_class": 64, "pool_passes_per_sample": 4, "trials": 400, "warmup_pairs": 8,
                      "sampling": "minimum of interleaved pairs; reversed order in second round; retry a failed round once, record both"}))
    print(output, end="")
    rounds = [json.loads(line) for line in output.splitlines()]
    latest = {(row["class"], row["round"]): row for row in rounds}
    assert latest, "benchmark selected no classes"
    assert args.filter or len(latest) == 66
    failures = [(r["class"], r["round"], r["ratio"]) for r in latest.values() if r["ratio"] < 0.5]
    assert not failures, f"Block speed gate (minimum 0.5): {failures}"


if __name__ == "__main__":
    main()
