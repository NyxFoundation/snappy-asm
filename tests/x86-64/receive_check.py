#!/usr/bin/env python3
"""Compare the Lean specification of the receive step with other readers.

One is written from the framing rules (`receive_model.py`), for streams made here. The other is
Verity's: `receive_vectors.json` holds messages made by snap's frame writer and the answers of
Verity's reader to them (`receive_vectors.rs` made the file).

With `--cc` the released assembly is compared instead, in calls that give it changing room between
inaccessible pages (`receive_native.c`), and so are mutations of it, which have to be noticed."""

import argparse
import collections
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import resource
import subprocess
import tempfile

import receive_model

ROOT = Path(__file__).resolve().parents[2]
ORACLE = ROOT / ".lake/build/bin/oracle"
TEST = ROOT / "tests/x86-64"
ASSEMBLY = ROOT / "asm/x86-64/generated/receive-step.s"
# What is changed in the assembly, and how often it is there.
MUTATIONS = [
    ("phase", "cmpq $1, %rax\nje .Lsnappy_receive_header", "cmpq $1, %rax\njne .Lsnappy_receive_header", 1),
    ("tenth byte of the length", "cmpq $2, %rax\njae .Lsnappy_receive_rejected", "cmpq $3, %rax\njae .Lsnappy_receive_rejected", 1),
    ("cap", "movq 8(%rbx), %rcx", "movq $-1, %rcx", 1),
    ("first frame", "jne .Lsnappy_receive_rejected\n.Lsnappy_receive_sized:", ".Lsnappy_receive_sized:", 1),
    ("size of a body", "cmpq $76491, %rdx", "cmpq $76492, %rdx", 1),
    ("size of all frames", "addq $1024, %r11", "addq $1025, %r11", 1),
    ("reserved kinds", "cmpq $128, %rcx\njb .Lsnappy_receive_rejected", "cmpq $127, %rcx\njb .Lsnappy_receive_rejected", 1),
    ("identifier", "cmpq $89, %rax", "cmpq %rax, %rax", 1),
    ("size of a block", "cmpq $65537, %r10", "cmpq $65538, %r10", 1),
    ("end of the message", "movq 16(%rbx), %rcx\nsubq %rax, %rcx", "movq $-1, %rcx\nsubq %rax, %rcx", 1),
    ("room", "movq 88(%rbx), %rcx", "movq 16(%rbx), %rcx", 1),
    ("room asked for", "addq %r10, %rax\nmovq %rax, 56(%rbx)", "movq %rax, 56(%rbx)", 1),
    ("place in the output", "addq %rax, %rcx\nmovq %rcx, 192(%rbx)", "movq %rcx, 192(%rbx)", 1),
    ("decoder's result", "testq %rax, %rax\njne .Lsnappy_receive_rejected", "nop", 1),
    ("checksum", "cmpq %rcx, %rax\njne .Lsnappy_receive_rejected", "nop", 1),
    ("frame without a checksum", "cmpq $4, %rdx\njb .Lsnappy_receive_rejected", "cmpq $3, %rdx\njb .Lsnappy_receive_rejected", 1),
    ("fifth byte of a block's length", "cmpq $16, %r11\njae .Lsnappy_receive_rejected", "nop", 1),
    ("stack", "pushq %rbx\n", "pushq %rbx\nmovq %rdi, -16(%rsp)\n", 1),
    ("saved register", "pushq %rbx\n", "pushq %rcx\n", 1),
]


def oracle(cases):
    payload = "".join(f"{cap} {' '.join(map(str, stream))}\n" for cap, stream in cases)
    result = subprocess.run([str(ORACLE), "--receive"], input=payload, capture_output=True,
                            text=True, check=True, timeout=600)
    answers = result.stdout.splitlines()
    assert len(answers) == len(cases), result.stderr
    return answers


def oracle_apart(cases):
    """One process for each stream: the specification copies lists byte by byte."""
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        return list(pool.map(lambda case: oracle([case])[0], cases))


def check(cases, answers):
    counts = collections.Counter()
    for (cap, stream), answer in zip(cases, answers):
        expected = receive_model.answer(cap, stream)
        assert answer.split() == expected.split(), (cap, stream[:60].hex(), len(stream), answer[:80], expected[:80])
        counts[expected.split()[0]] += 1
    return counts


def check_limits(cases, answers):
    """A limit that is off by one, in either direction, is noticed."""
    for name in ("MAX_BLOCK", "MAX_BODY", "EXTRA"):
        value = getattr(receive_model, name)
        for change in (-1, 1):
            setattr(receive_model, name, value + change)
            try:
                check(cases, answers)
            except AssertionError:
                continue
            finally:
                setattr(receive_model, name, value)
            raise AssertionError(f"{name} {change:+} was not noticed")


def check_verity(answer_all):
    vectors = json.loads((ROOT / "tests/x86-64/receive_vectors.json").read_text())
    cases = [(vector["cap"], bytes.fromhex(vector["stream"])) for vector in vectors]
    for vector, answer in zip(vectors, answer_all(cases)):
        kind, *rest = answer.split()
        if "error" in vector:
            expected = {"more": "waiting", "refused": "rejected"}[vector["error"]]
            assert kind == expected, (vector["name"], answer[:80])
        else:
            left, *data = map(int, rest)
            assert kind == "done" and left == vector["left"], vector["name"]
            if "data" in vector:
                assert bytes(data) == bytes.fromhex(vector["data"]), vector["name"]
            else:
                expected = [i % vector["period"] for i in range(vector["size"])]
                assert data == expected, vector["name"]
    return len(vectors)


def build(cc, assembly, directory, name):
    binary = directory / name
    subprocess.run([cc, "-O2", "-Wall", "-Wextra", "-Werror", "-I", str(ROOT / "include"),
                    str(TEST / "receive_native.c"), str(TEST / "abi.s"), str(assembly), "-o", str(binary)],
                   check=True)
    return binary


def native(binary, cases):
    payload = "".join(f"{cap} {stream.hex()}\n" for cap, stream in cases)
    result = subprocess.run([str(binary)], input=payload, capture_output=True, text=True,
                            check=True, timeout=600)
    answers = result.stdout.splitlines()
    assert len(answers) == len(cases), result.stderr
    return answers


def check_native(cc, cases, limits):
    with tempfile.TemporaryDirectory(prefix="snappy-receive-") as directory:
        directory = Path(directory)
        binary = build(cc, ASSEMBLY, directory, "step")
        counts = check(cases, native(binary, cases)) + check(limits, native(binary, limits))
        vectors = check_verity(lambda streams: native(binary, streams))
        text = ASSEMBLY.read_text()
        for index, (label, old, new, count) in enumerate(MUTATIONS):
            assert text.count(old) == count, (label, text.count(old))
            changed = directory / f"mutation{index}.s"
            changed.write_text(text.replace(old, new))
            mutant = build(cc, changed, directory, f"mutation{index}")
            try:
                check(limits, native(mutant, limits))
                check(cases, native(mutant, cases))
            except (AssertionError, subprocess.CalledProcessError, subprocess.TimeoutExpired):
                continue
            raise AssertionError(f"surviving mutation: {label}")
    print(f"{cc}: the receive step agrees with the model {dict(counts)}, with {vectors} answers of "
          f"Verity's reader, and {len(MUTATIONS)} mutations are rejected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", choices=("gcc", "clang"), help="check the released assembly")
    args = parser.parse_args()
    cases = list(receive_model.streams(600))
    limits = list(receive_model.boundaries())
    if args.cc:
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        return check_native(args.cc, cases, limits)
    counts = check(cases, oracle(cases))
    assert min(counts[kind] for kind in ("done", "waiting", "rejected")) > 400, counts
    answers = oracle(limits)
    at_limits = check(limits, answers)
    assert min(at_limits[kind] for kind in ("done", "waiting", "rejected")) > 2, at_limits
    check_limits(limits, answers)
    print(f"Receive differential: {dict(counts)}, at the limits {dict(at_limits)}, "
          f"{check_verity(oracle_apart)} answers of Verity's reader")


if __name__ == "__main__":
    main()
