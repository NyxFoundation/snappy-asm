#!/usr/bin/env python3
"""Compare the Lean specification of the receive step with other readers.

One is written from the framing rules (`receive_model.py`), for streams made here. The other is
Verity's: `receive_vectors.json` holds messages made by snap's frame writer and the answers of
Verity's reader to them (`receive_vectors.rs` made the file)."""

import collections
import json
from pathlib import Path
import subprocess

import receive_model

ROOT = Path(__file__).resolve().parents[2]
ORACLE = ROOT / ".lake/build/bin/oracle"


def oracle(cases):
    payload = "".join(f"{cap} {' '.join(map(str, stream))}\n" for cap, stream in cases)
    result = subprocess.run([str(ORACLE), "--receive"], input=payload, capture_output=True,
                            text=True, check=True, timeout=600)
    answers = result.stdout.splitlines()
    assert len(answers) == len(cases), result.stderr
    return answers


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


def check_verity():
    vectors = json.loads((ROOT / "tests/x86-64/receive_vectors.json").read_text())
    cases = [(vector["cap"], bytes.fromhex(vector["stream"])) for vector in vectors]
    for vector, answer in zip(vectors, oracle(cases)):
        kind, *rest = answer.split()
        if "error" in vector:
            expected = {"more": "waiting", "refused": "rejected"}[vector["error"]]
            assert kind == expected, (vector["name"], answer[:80])
        else:
            data = list(bytes.fromhex(vector["data"]))
            assert kind == "done" and list(map(int, rest)) == [vector["left"], *data], vector["name"]
    return len(vectors)


def main():
    cases = list(receive_model.streams(600))
    counts = check(cases, oracle(cases))
    assert min(counts[kind] for kind in ("done", "waiting", "rejected")) > 400, counts
    limits = list(receive_model.boundaries())
    answers = oracle(limits)
    at_limits = check(limits, answers)
    assert min(at_limits[kind] for kind in ("done", "waiting", "rejected")) > 2, at_limits
    check_limits(limits, answers)
    print(f"Receive differential: {dict(counts)}, at the limits {dict(at_limits)}, "
          f"{check_verity()} answers of Verity's reader")


if __name__ == "__main__":
    main()
