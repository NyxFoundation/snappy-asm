#!/usr/bin/env python3
"""Compile mutated theorem modules in isolation and require audit rejection."""

import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
X64, SPEC = "asm/x86-64/SnappyAsm/X64", "lean/SnappyAsm/Spec"
CONTRACTS = (
    (X64, "Frame/U24/Read", "readU24_spec"),
    (X64, "Frame/U24/Correctness", "writeU24_spec"),
    (X64, "Frame/Crc/Correctness", "maskedCrc32c_spec"),
    (X64, "Frame/CrcFold/Correctness", "maskedCrc32c_spec"),
    (X64, "Frame/CrcFold/Correctness", "copyCrc32c_spec"),
    (X64, "Block/Length/Correctness", "blockLength_spec"),
    (X64, "Block/Correctness", "decompressBlock_spec"),
    (X64, "Receive/Correctness", "receiveStep_spec"),
    (X64, "Receive/Calls", "first_call"),
    (X64, "Receive/Calls", "next_call"),
    (SPEC, "Receive/Contract", "receive_done"),
    (SPEC, "Receive/Contract", "receive_waiting"),
    (SPEC, "Receive/Contract", "receive_rejected"),
    (SPEC, "Receive/Contract", "receive_limits"),
    (SPEC, "Receive/Contract", "receive_calls"),
    (SPEC, "Receive/Contract", "receive_length"),
    (SPEC, "Receive/Contract", "receive_step"),
)


def lean_environment(root):
    lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=root,
                                   text=True).strip()
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                   cwd=root, text=True).strip()
    return lean, dict(os.environ, LEAN_PATH=path)


def overlay_cache(root, temporary, module):
    """Symlink unchanged artifacts; never overwrite an original build artifact."""
    cache = root / ".lake/build/lib/lean"
    target = temporary / "lib"
    target.mkdir()
    for path in cache.rglob("*"):
        relative = path.relative_to(cache)
        if relative.parent == module.parent and path.name.startswith(module.stem + "."):
            continue
        destination = target / relative
        if path.is_dir():
            destination.mkdir(parents=True, exist_ok=True)
        else:
            destination.symlink_to(path)
    return target


def mutate_theorem(source, theorem, mutation):
    marker = f"theorem {theorem} "
    assert source.count(marker) == 1, theorem
    if mutation == "weakened":
        return source.replace(marker, marker + "(impossible : False) ", 1)
    start = source.index(marker)
    # Only other public contracts follow these declarations in their modules.
    end = re.search(r"^end(?:\s|$)", source[start:], re.MULTILINE)
    assert end is not None, theorem
    prefix = source[:start]
    if prefix.rstrip().endswith("-/"):
        prefix = prefix[:prefix.rindex("/--")]
    return prefix + source[start + end.start():]


def reject_mutant(root, audit, base, module, theorem, mutation, lean, environment):
    with tempfile.TemporaryDirectory(prefix="snappy-contract-") as directory:
        temporary = Path(directory)
        library = overlay_cache(root, temporary, module)
        path = temporary / "src" / module
        path.parent.mkdir(parents=True)
        source = (root / base / module).read_text()
        path.write_text(mutate_theorem(source, theorem, mutation))
        env = dict(environment, LEAN_PATH=str(library) + os.pathsep + environment["LEAN_PATH"])
        compiled = library / module.with_suffix(".olean")
        subprocess.run([lean, "--root", str(temporary / "src"), str(path),
                        "-o", str(compiled)], cwd=root, env=env, check=True,
                       capture_output=True, text=True)
        result = subprocess.run([lean, str(audit)], cwd=root, env=env,
                                capture_output=True, text=True, check=False)
        output = result.stdout + result.stderr
        assert result.returncode != 0 and theorem in output, output
        if mutation == "weakened":
            assert "mismatch" in output, output
        else:
            assert "Unknown" in output or "unknown" in output, output
        print(f"Contract audit rejected {mutation} {module.parent.name}.{theorem}")


def check_contracts():
    lean, environment = lean_environment(ROOT)
    for directory, name, theorem in CONTRACTS:
        base = "lean" if directory == SPEC else "asm/x86-64"
        module = (Path(directory) / f"{name}.lean").relative_to(base)
        for mutation in ("deleted", "weakened"):
            reject_mutant(ROOT, ROOT / "scripts/Audit.lean", base, module, theorem,
                          mutation, lean, environment)


def check_orphan():
    lean, environment = lean_environment(ROOT)
    with tempfile.TemporaryDirectory(prefix="snappy-import-") as directory:
        temporary = Path(directory)
        for name in ("lean", "asm/x86-64"):
            (temporary / name).mkdir(parents=True)
        orphan = temporary / "lean/SnappyAsm/Orphan.lean"
        orphan.parent.mkdir()
        orphan.write_text("namespace SnappyAsm\ntheorem orphan : False := by sorry\n")
        result = subprocess.run([lean, str(ROOT / "scripts/Audit.lean")],
                                cwd=temporary, env=environment, capture_output=True,
                                text=True, check=False)
        output = result.stdout + result.stderr
        assert result.returncode != 0 and "Unaudited Lean module: SnappyAsm.Orphan" in output, output
        print("Import audit rejected an unimported Lean source")


if __name__ == "__main__":
    check_contracts()
    check_orphan()
