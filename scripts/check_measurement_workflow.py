#!/usr/bin/env python3
"""Keep investigation manual and fail its pipeline when the real script fails."""
from pathlib import Path
import re
import shlex
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    workflow = (ROOT / ".github/workflows/measurements.yml").read_text()
    assert re.search(r"^on:\n  workflow_dispatch:\n", workflow, re.M), "manual trigger required"
    assert not re.search(r"^  (push|pull_request|pull_request_target|schedule):", workflow, re.M)
    assert "defaults:\n  run:\n    shell: bash\n" in workflow, "explicit bash enables pipefail"
    assert re.findall(r"^\s+shell: (.+)$", workflow, re.M) == ["bash"], "unexpected shell override"
    regular = (ROOT / ".github/workflows/rust.yml").read_text()
    assert "  measure:" not in regular and "measurements/integers.py" not in regular
    with tempfile.TemporaryDirectory(prefix="snappy-pipefail-") as temporary:
        directory = Path(temporary)
        command = shlex.join(["python3", str(ROOT / "measurements/integers.py"), str(directory),
                              str(directory / "missing-binaries"), str(directory / "output.json"), "--reuse"])
        marker = directory / "incorrect-success"
        pipeline = f"{command} | tee {shlex.quote(str(directory / 'log'))}\ntouch {shlex.quote(str(marker))}"
        # These are GitHub's arguments for an explicitly selected bash shell.
        result = subprocess.run(["bash", "--noprofile", "--norc", "-e", "-o", "pipefail", "-c", pipeline],
                                capture_output=True, text=True)
        assert result.returncode != 0, "measurement script failure was hidden by tee"
        assert not marker.exists(), "workflow continued after a failed measurement"
        assert "validate_binaries" in result.stderr, result.stderr
    print("manual-only workflow; real missing-binary linkage check propagates failure through tee")


if __name__ == "__main__":
    main()
