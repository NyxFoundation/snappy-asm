#!/usr/bin/env python3
"""Require concrete call construction to reject vacuous shared predicates."""

from pathlib import Path
import os
import subprocess
import tempfile

from check_contracts import ROOT, lean_environment, overlay_cache


def run_lean(lean, env, source, root, output=None):
    command = [lean, "--root", str(root), str(source)]
    if output is not None:
        output.parent.mkdir(parents=True, exist_ok=True)
        command.extend(["-o", str(output)])
    return subprocess.run(command, cwd=ROOT, env=env, capture_output=True, text=True, check=False)


def reject_empty_call(lean, environment, temporary):
    module = Path("Kraken/X64/SysV.lean")
    library = overlay_cache(ROOT / ".lake/packages/Kraken", temporary, module)
    source = temporary / "src" / module
    source.parent.mkdir(parents=True)
    original = (ROOT / ".lake/packages/Kraken" / module).read_text()
    marker = "  EntryAligned t ∧ t.df = false\n"
    assert original.count(marker) == 1
    source.write_text(original.replace(marker, "  False ∧ EntryAligned t ∧ t.df = false\n"))
    result = run_lean(lean, environment, source, temporary / "src", library / module.with_suffix(".olean"))
    assert result.returncode == 0, result.stdout + result.stderr
    env = dict(environment, LEAN_PATH=str(library) + os.pathsep + environment["LEAN_PATH"])
    for name in ("Frame/Concrete.lean", "Frame/CrcFold/Concrete.lean", "Block/Concrete.lean",
                 "Receive/Concrete.lean"):
        witness = ROOT / "asm/x86-64/SnappyAsm/X64" / name
        result = run_lean(lean, env, witness, ROOT / "asm/x86-64")
        output = result.stdout + result.stderr
        assert result.returncode != 0 and "False" in output, output
        print(f"Concrete call audit rejected an empty SysV.Call definition in {name}")


def reject_empty_frame(lean, environment, temporary):
    original = (ROOT / "asm/x86-64/SnappyAsm/X64/Frame/Concrete.lean").read_text()
    marker = "def frame (B : List UInt8) : Mem 64 → Prop := Eq ((padding B).At (272#64 + .ofNat 64 B.length))"
    assert original.count(marker) == 1
    changed = original.replace(marker, "def frame (_B : List UInt8) : Mem 64 → Prop := fun _ => False")
    source = temporary / "FrameWitness.lean"
    source.write_text(changed)
    result = run_lean(lean, environment, source, temporary)
    output = result.stdout + result.stderr
    assert result.returncode != 0 and "Type mismatch" in output and "frame B" in output, output
    print("Concrete call audit rejected an empty caller-frame definition")


def reject_empty_output_frame(lean, environment, temporary, module, name, address):
    """A call with an output must leave a satisfiable frame."""
    original = (ROOT / "asm/x86-64/SnappyAsm/X64" / module).read_text()
    marker = f"def {name} : Mem 64 → Prop := Eq (guard.At {address}#64)"
    assert original.count(marker) == 1
    source = temporary / f"{name}Witness.lean"
    source.write_text(original.replace(marker, f"def {name} : Mem 64 → Prop := fun _ => False"))
    result = run_lean(lean, environment, source, temporary)
    output = result.stdout + result.stderr
    assert result.returncode != 0 and name in output, output
    print(f"Concrete call audit rejected an empty {name}")


def reject_empty_message(lean, environment, temporary):
    """With a grammar that no bytes satisfy, the constructed message cannot be one."""
    module = Path("SnappyAsm/Spec/Receive/Message.lean")
    library = overlay_cache(ROOT, temporary, module)
    source = temporary / "src" / module
    source.parent.mkdir(parents=True, exist_ok=True)
    original = (ROOT / "lean" / module).read_text()
    marker = "  word : n < 2 ^ 64\n"
    assert original.count(marker) == 1
    source.write_text(original.replace(marker, "  word : False ∧ n < 2 ^ 64\n"))
    result = run_lean(lean, environment, source, temporary / "src", library / module.with_suffix(".olean"))
    assert result.returncode == 0, result.stdout + result.stderr
    env = dict(environment, LEAN_PATH=str(library) + os.pathsep + environment["LEAN_PATH"])
    example = ROOT / "lean/SnappyAsm/Spec/Receive/Example.lean"
    result = run_lean(lean, env, example, ROOT / "lean")
    output = result.stdout + result.stderr
    assert result.returncode != 0 and "False" in output, output
    print("The constructed message rejected a grammar without messages")


def check_witnesses():
    lean, environment = lean_environment(ROOT)
    with tempfile.TemporaryDirectory(prefix="snappy-witness-") as directory:
        temporary = Path(directory)
        reject_empty_call(lean, environment, temporary)
        reject_empty_frame(lean, environment, temporary)
        reject_empty_output_frame(lean, environment, temporary,
                                 "Frame/CrcFold/Concrete.lean", "copyFrame", 682)
        reject_empty_output_frame(lean, environment, temporary,
                                 "Block/Concrete.lean", "blockFrame", 2734)
        reject_empty_output_frame(lean, environment, temporary, "Receive/Concrete.lean", "frame", 6539)
    with tempfile.TemporaryDirectory(prefix="snappy-message-") as directory:
        reject_empty_message(lean, environment, Path(directory))


if __name__ == "__main__":
    check_witnesses()
