#!/usr/bin/env python3
"""Require the declaration-wide audit to reject hidden admissions and axioms."""

from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MUTATIONS = {
    "private-axiom": "private axiom auditHole : False",
    "private-theorem": "private theorem auditHole : False := by sorry",
    "definition": "def auditHole : False := by sorry",
    "instance": "instance auditHole : Inhabited False := ⟨by sorry⟩",
    "native-evaluation": "theorem auditHole : (1 : Nat) = 1 := by native_decide",
}


def main() -> None:
    source = (ROOT / "scripts/Audit.lean").read_text()
    marker = "\nopen Lean in\nrun_cmd do\n"
    assert source.count(marker) == 1
    with tempfile.TemporaryDirectory(prefix="snappy-audit-") as temporary:
        for name, declaration in MUTATIONS.items():
            inserted = f"\nnamespace SnappyAsm\n{declaration}\nend SnappyAsm\n"
            path = Path(temporary) / f"{name.replace('-', '_')}.lean"
            path.write_text(source.replace(marker, inserted + marker))
            result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                    capture_output=True, text=True, check=False)
            output = result.stdout + result.stderr
            expected = "New Snappy axiom" if name == "private-axiom" else "Unexpected axiom in"
            rejected = expected in output
            if name == "native-evaluation":
                rejected = rejected or "New Snappy axiom" in output
            assert result.returncode != 0 and rejected and "auditHole" in output, output
            print(f"Audit rejected {name}")


if __name__ == "__main__":
    main()
