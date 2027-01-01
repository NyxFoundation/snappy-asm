#!/usr/bin/env python3
"""Compare the Lean specification of the receive step with a reader written from the rules."""

import collections
from pathlib import Path
import subprocess

import receive_model

ROOT = Path(__file__).resolve().parents[2]
ORACLE = ROOT / ".lake/build/bin/oracle"


def oracle(cases):
    payload = "".join(f"{cap} {' '.join(map(str, stream))}\n" for cap, stream in cases)
    result = subprocess.run([str(ORACLE), "--receive"], input=payload, capture_output=True,
                            text=True, check=True, timeout=300)
    answers = result.stdout.splitlines()
    assert len(answers) == len(cases), result.stderr
    return answers


def check(cases, answers):
    counts = collections.Counter()
    for (cap, stream), answer in zip(cases, answers):
        expected = receive_model.answer(cap, stream)
        assert answer.split() == expected.split(), (cap, stream.hex(), answer, expected)
        counts[expected.split()[0]] += 1
    return counts


def main():
    cases = list(receive_model.streams(600))
    answers = oracle(cases)
    counts = check(cases, answers)
    assert min(counts[kind] for kind in ("done", "waiting", "rejected")) > 400, counts
    # The comparison notices a limit that is off by one byte.
    model = receive_model.MAX_BLOCK
    receive_model.MAX_BLOCK = 199
    try:
        check(cases, answers)
    except AssertionError:
        pass
    else:
        raise AssertionError("a smaller block limit was not noticed")
    receive_model.MAX_BLOCK = model
    print(f"Receive differential: {dict(counts)}")


if __name__ == "__main__":
    main()
