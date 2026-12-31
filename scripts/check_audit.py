#!/usr/bin/env python3
"""Require the declaration-wide audit to reject hidden admissions and axioms."""

from pathlib import Path
import subprocess
import tempfile

from check_contracts import check_contracts, check_orphan
from check_witnesses import check_witnesses
from check_exports import check_exports

ROOT = Path(__file__).resolve().parents[1]
MUTATIONS = {
    "private-axiom": "private axiom auditHole : False",
    "private-theorem": "private theorem auditHole : False := by sorry",
    "definition": "def auditHole : False := by sorry",
    "instance": "instance auditHole : Inhabited False := ⟨by sorry⟩",
    "native-evaluation": "theorem auditHole : (1 : Nat) = 1 := by native_decide",
}


def check_inventory(paths):
    entrypoints = {"EmitMain.lean", "OracleMain.lean", "scripts/Audit.lean", "scripts/Emitted.lean",
                   "lean/SnappyAsm.lean"}
    # The contract lock covers modules named SnappyAsm, so there must be no others.
    for path in paths:
        assert path in entrypoints or path.startswith(("lean/SnappyAsm/", "asm/x86-64/SnappyAsm/")), (
            f"Unclassified Lean source: {path}; add an audited module or a CI entrypoint")


def check_sources():
    paths = subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z", "--", "*.lean"],
        cwd=ROOT, text=True).split("\0")
    check_inventory(path for path in paths if path)
    for path in ("Unclassified.lean", "lean/Shared/Writable.lean"):
        try:
            check_inventory([path])
        except AssertionError as error:
            assert "Unclassified Lean source" in str(error)
        else:
            raise AssertionError(f"source inventory accepted {path}")
    print("Source inventory rejected an unclassified Lean file")


def main() -> None:
    check_sources()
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
    check_contracts()
    check_orphan()
    check_witnesses()
    check_exports()


if __name__ == "__main__":
    main()
