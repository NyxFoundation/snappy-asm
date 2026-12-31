#!/usr/bin/env python3
"""Measure pinned Verity public integer and req/resp APIs without changing Verity."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import statistics
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[1]
REVISIONS = {
    "rust": "334d2cec8ebb4bcac3c2758a2e35d24eb5d34451",
    "decode": "70d87e9cf72535781614656536396421ec092646",
    "both": "16f84f7e10fd636fef4fbb554cb819afdc24a408",
}


def build(repository, directory):
    binaries = {}
    for name, revision in REVISIONS.items():
        checkout = directory / name
        checkout.mkdir(exist_ok=True)
        archive = subprocess.check_output(["git", "-C", str(repository), "archive", revision])
        with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
            tar.extractall(checkout, filter="data")
        example = checkout / "crates/verity-p2p/examples/integer_probe.rs"
        example.parent.mkdir(exist_ok=True)
        example.write_bytes((ROOT / "measurements/integer_probe.rs").read_bytes())
        target = directory / f"target-{name}"
        env = dict(os.environ, CARGO_TARGET_DIR=str(target), CARGO_BUILD_JOBS="2")
        subprocess.run(["cargo", "+1.97.1", "build", "--locked", "--release", "-p", "verity-p2p",
                        "--example", "integer_probe"], cwd=checkout, env=env, check=True)
        binary = directory / f"probe-{name}"
        binary.write_bytes((target / "release/examples/integer_probe").read_bytes())
        binary.chmod(0o755)
        binaries[name] = binary
    return binaries


def validate_binaries(binaries):
    expected = {"rust": set(), "decode": {"decode"}, "both": {"decode", "encode"}}
    evidence = {}
    for name, binary in binaries.items():
        symbols = subprocess.check_output(["nm", str(binary)], text=True)
        present = {operation for operation in ["decode", "encode"]
                   if f" T nyx_p2p_v1_{operation}_varint\n" in symbols}
        assert present == expected[name], f"incorrect native linkage for {name}: {present}"
        evidence[name] = {"sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
                          "native_entries": sorted(present)}
    return evidence


def cpu():
    return next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                if line.startswith("model name"))


def cases():
    for index in range(10):
        for operation in ["decode", "encode", "stream"]:
            yield index, operation, 32768
    yield 10, "receive", 256
    yield 10, "send", 256
    for index, size in enumerate([16, 127, 128, 4096, 16383, 16384, 65536, 2 * 1024 * 1024]):
        for repeat in range(2):
            for operation in ["receive", "send"]:
                yield 11 + 2 * index + repeat, operation, max(2, min(256, 262144 // size))


def measure(binaries, output):
    linkage = validate_binaries(binaries)
    affinity = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {affinity})
    processes = {name: subprocess.Popen([str(binary)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                       text=True, bufsize=1) for name, binary in binaries.items()}
    rows = []
    try:
        for process in processes.values():
            assert process.stdout.readline().strip() == "ready"
        for index, operation, calls in cases():
            times = {name: [] for name in processes}
            for trial in range(108):
                order = list(processes)
                order = order[trial % 3:] + order[:trial % 3]
                if trial % 2:
                    order.reverse()
                for name in order:
                    process = processes[name]
                    process.stdin.write(f"{index} {operation} {calls} {trial * calls}\n")
                    process.stdin.flush()
                    case_name, time = process.stdout.readline().split()
                    if trial >= 8:
                        times[name].append(float(time))
            row = {"case": case_name, "operation": operation, "calls": calls,
                   "min_ns": {k: min(v) for k, v in times.items()},
                   "median_ns": {k: statistics.median(v) for k, v in times.items()}, "samples_ns": times}
            row["ratios"] = {k: row["min_ns"]["rust"] / row["min_ns"][k] for k in ["decode", "both"]}
            row["path_accepted"] = None if index < 10 else all(v >= 1.0 for v in row["ratios"].values())
            rows.append(row)
            print(json.dumps({k: v for k, v in row.items() if k != "samples_ns"}), flush=True)
    finally:
        for process in processes.values():
            process.stdin.close()
            process.wait(timeout=20)
    report = {"cpu": cpu(), "affinity": affinity, "revisions": REVISIONS, "binaries": linkage, "rustc": subprocess.check_output(
        ["rustc", "+1.97.1", "--version"], text=True).strip(), "sampling": "100 alternating three-way samples after 8 warmups",
        "scope": "public req/resp codec with immediate in-memory async I/O; transport scheduling excluded",
        "acceptance": "every whole-path ratio >= 1.0", "accepted": all(r["path_accepted"] is not False for r in rows), "rows": rows}
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "rows"}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--reuse", action="store_true")
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    binaries = {k: args.directory / f"probe-{k}" for k in REVISIONS} if args.reuse else build(args.repository, args.directory)
    measure(binaries, args.output)


if __name__ == "__main__":
    main()
