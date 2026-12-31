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


# Each says less than ProcSpec: nothing after some entries, no return address, or no result.
WEAK_PROCSPECS = {
    "conditional": ("t.status.cf = false → Pre t", "st.pc = ra ∧ Post t st.data"),
    "no-return-address": ("Pre t", "Post t st.data"),
    "no-postcondition": ("Pre t", "st.pc = ra"),
}


def check_procspec(source, directory):
    """The audit must notice when the definition under every contract gets weaker."""
    checked = "example : @Kraken.Executable.ProcSpec = "
    namespace = "namespace SnappyAsm.Audit\n"
    assert source.count(checked) == 1 and source.count(namespace) == 1
    for name, (premise, conclusion) in WEAK_PROCSPECS.items():
        weak = f"""{namespace}
def weakProcSpec (e : Executable) (entry ra : Int64) (Pre : MachineData → Prop)
    (Post : MachineData → MachineData → Prop) : Prop :=
  ∀ t : MachineData, {premise} → Eventually (step1 e) (fun st => {conclusion}) ⟨t, entry⟩
"""
        path = Path(directory) / f"procspec_{name.replace('-', '_')}.lean"
        path.write_text(source.replace(namespace, weak).replace(checked, "example : @weakProcSpec = "))
        result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                capture_output=True, text=True, check=False)
        output = result.stdout + result.stderr
        errors = [line for line in output.splitlines() if ": error" in line]
        assert result.returncode != 0 and len(errors) == 1 and "Type mismatch" in errors[0], output
        assert "weakProcSpec" in output, output
        print(f"Audit rejected a weaker ProcSpec: {name}")


def check_inventory(paths):
    entrypoints = {"EmitMain.lean", "OracleMain.lean", "scripts/Audit.lean"}
    for path in paths:
        assert path in entrypoints or path.startswith(("lean/", "asm/x86-64/")), (
            f"Unclassified Lean source: {path}; add an audited module or a CI entrypoint")


def check_sources():
    paths = subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z", "--", "*.lean"],
        cwd=ROOT, text=True).split("\0")
    check_inventory(path for path in paths if path)
    try:
        check_inventory(["Unclassified.lean"])
    except AssertionError as error:
        assert "Unclassified Lean source" in str(error)
    else:
        raise AssertionError("source inventory accepted an unclassified Lean file")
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
        check_procspec(source, temporary)
    check_contracts()
    check_orphan()
    check_witnesses()
    check_exports()


if __name__ == "__main__":
    main()
