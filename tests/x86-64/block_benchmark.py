#!/usr/bin/env python3
"""Gate large blocks by throughput and small blocks by added latency."""

import argparse
import json
import math
from pathlib import Path
import platform
import subprocess
import tempfile

from benchmark import ROOT, MANIFEST, reference_sources
from block_fixtures import verify_source

REGRESSION = "dcfb3271584471448f012afba24244064af65b55"


def accepts(size, native_ns, snap_ns):
    if size <= 0 or not all(math.isfinite(n) and n > 0 for n in (native_ns, snap_ns)):
        return False
    return snap_ns / native_ns >= 0.4 if size >= 4096 else native_ns - snap_ns <= 50.0


def compile_benchmark(cc, directory, assembly=None):
    reference_sources()
    build = subprocess.run(["cargo", "+1.97.1", "build", "--locked", "--release", "--message-format=json",
                            "--manifest-path", str(MANIFEST)], capture_output=True, text=True, check=True)
    messages = [json.loads(line) for line in build.stdout.splitlines() if line.startswith("{")]
    snap = next(m for m in messages if m["reason"] == "compiler-artifact" and m["target"]["name"] == "snap")
    library = next(Path(path) for path in snap["filenames"] if path.endswith(".rlib"))
    obj, binary = directory / "block.o", directory / "benchmark"
    assembly = assembly or ROOT / "asm/x86-64/generated/decompress-block.s"
    subprocess.run([cc, "-c", str(assembly), "-o", str(obj)], check=True)
    subprocess.run(["rustc", "+1.97.1", "--edition=2021", "-O",
                    str(ROOT / "tests/x86-64/block_benchmark.rs"), "--extern", f"snap={library}",
                    "-L", f"dependency={library.parent}", "-C", f"link-arg={obj}", "-o", str(binary)], check=True)
    return binary


def results(binary, source, selected=None):
    output = subprocess.check_output([str(binary), str(source / "testdata"),
                                     *([selected] if selected else [])], text=True)
    print(output, end="", flush=True)
    rows = [json.loads(line) for line in output.splitlines()]
    for row in rows:
        assert row["accepted"] == accepts(row["size"], row["native_ns"], row["snap_ns"])
    latest = {(row["class"], row["round"]): row for row in rows}
    assert latest, "benchmark selected no classes"
    return latest


def negative_control(cc, directory, source):
    assembly = directory / "regression.s"
    assembly.write_bytes(subprocess.check_output([
        "git", "show", f"{REGRESSION}:asm/x86-64/generated/decompress-block.s"], cwd=ROOT))
    binary = compile_benchmark(cc, directory, assembly)
    print(json.dumps({"negative_control_revision": REGRESSION}), flush=True)
    rows = {}
    for name in ("alice29.txt", "asyoulik.txt", "lcet10.txt", "plrabn12.txt"):
        rows.update(results(binary, source, f"google-{name}"))
    rejected = [(row["class"], row["round"], row["ratio"])
                for row in rows.values() if not row["accepted"]]
    assert rejected, "old byte-tail assembly passed every text condition"
    print(json.dumps({"negative_control_rejected": rejected}), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", choices=("gcc", "clang"), default="gcc")
    parser.add_argument("--google-source", type=Path, required=True)
    parser.add_argument("--filter", help="local diagnostic subset; CI always checks all classes")
    parser.add_argument("--negative-control", action="store_true",
                        help="require the pinned old assembly to fail a varied text condition")
    args = parser.parse_args()
    source = args.google_source.resolve()
    verify_source(source)
    cpu = next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
               if line.startswith("model name"))
    print(json.dumps({"cpu": cpu, "platform": platform.platform(), "compiler":
                      subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
                      "rustc": subprocess.check_output(["rustc", "+1.97.1", "--version"], text=True).strip(),
                      "blocks_per_class": 64, "pool_passes_per_sample": 4, "trials": 400, "warmup_pairs": 8,
                      "large_min_ratio": 0.4, "small_max_added_ns": 50.0, "size_boundary": 4096,
                      "sampling": "minimum of interleaved pairs; reversed order in second round; retry a failed round once, record both"}), flush=True)
    with tempfile.TemporaryDirectory(prefix="snappy-block-bench-") as directory:
        directory = Path(directory)
        binary = compile_benchmark(args.cc, directory)
        latest = results(binary, source, args.filter)
        assert args.filter or len(latest) == 66
        failures = [(r["class"], r["round"], r["ratio"], r["added_ns"])
                    for r in latest.values() if not r["accepted"]]
        assert not failures, f"Block speed gate (>=4096 bytes: ratio >=0.4; smaller: added <=50 ns): {failures}"
        if args.negative_control:
            negative_control(args.cc, directory, source)


if __name__ == "__main__":
    main()
