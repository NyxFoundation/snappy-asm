#!/usr/bin/env python3
"""Compare every definition the public contracts reach with contracts.lock.

A final theorem can say less without changing, when a definition it names gets weaker. The
lock holds the hash of each declaration of this repository that a final statement reaches,
and the revisions that fix the definitions of Lean and Kraken. After a deliberate change run
`python3 scripts/check_contract_lock.py --write` and review the difference of the lock.
"""

import argparse
import functools
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from check_contracts import ROOT, lean_environment, overlay_cache

LOCK = ROOT / "scripts/contracts.lock"
AUDIT = ROOT / "scripts/Audit.lean"
SPEC, X64 = "lean/SnappyAsm/Spec/", "asm/x86-64/SnappyAsm/X64/"

PROCSPEC = """  ∀ t : MachineData, Pre t →
    Eventually (step1 e) (fun st => st.pc = ra ∧ Post t st.data) ⟨t, entry⟩"""
# For each public entry, definitions made to promise less in their source: the entry, the file,
# the definition, and what is replaced. The rest of the module still has to compile.
WEAKER = [
    ("read-u24", X64 + "Common/ProcSpec.lean", "Kraken.Executable.ProcSpec",
     [(PROCSPEC, PROCSPEC.replace("Pre t →", "t.status.cf = false → Pre t →"))]),
    ("write-u24", X64 + "Common/ProcSpec.lean", "Kraken.Executable.ProcSpec",
     [(PROCSPEC, PROCSPEC.replace("st.pc = ra ∧ Post t st.data", "Post t st.data"))]),
    ("masked-crc32c", SPEC + "Frame.lean", "SnappyAsm.Spec.maskCrc",
     [("((crc >>> 15) ||| (crc <<< 17)) + 0xa282ead8#32", "0 * crc")]),
    ("masked-crc32c-clmul", X64 + "Common/ProcSpec.lean", "Kraken.Executable.ProcSpec",
     [(PROCSPEC, PROCSPEC.replace("st.pc = ra ∧ Post t st.data", "st.pc = ra"))]),
    # A checksum that does not depend on the bytes.
    ("copy-crc32c-clmul", SPEC + "Frame.lean", "SnappyAsm.Spec.crcByte",
     [("crcBits 8 (crc ^^^ b.toBitVec.zeroExtend 32)", "crcBits 8 (crc ^^^ 0 * b.toBitVec.zeroExtend 32)")]),
    ("block-length", X64 + "Block/Length/Model.lean", "SnappyAsm.X64.Block.Length.result",
     [("| .ok r => (0, r.value, r.consumed)", "| .ok r => (0, r.value, 0)")]),
    # Every byte of the output may change on a rejection, also past the declared length.
    ("decompress-block", SPEC + "Block/Written.lean", "SnappyAsm.Spec.Block.writable",
     [("""  match Length.decode input with
  | .error _ => 0
  | .ok header => if header.value > capacity then 0 else header.value
""", """  if (decode input capacity).status = .ok then (decode input capacity).output.length else capacity
"""),
      ("""    unfold writable
    unfold decode at ok ⊢
    cases decoded : Length.decode input with
    | error error => rfl
    | ok header =>
      simp only [decoded] at ok ⊢
      by_cases big : header.value > capacity
      · simp only [big, ↓reduceIte]; rfl
      · simp only [big, ↓reduceIte] at ok ⊢
        exact (body_ok_length _ _ _ _ ok).symm
""", """    simp only [writable, ok, ↓reduceIte]
""")]),
    # Data whose checksum is not looked at.
    ("receive-step", SPEC + "Receive/Step.lean", "SnappyAsm.Spec.Receive.dataStep",
     [("if (maskedCrc32c bytes).toNat = crc then", "if (maskedCrc32c bytes).toNat = (maskedCrc32c bytes).toNat then")]),
]
# The same for the contracts about the receive step as a function.
WEAKER_SPEC = [
    # A message that may go on after it is complete.
    ("receive", SPEC + "Receive/Message.lean", "SnappyAsm.Spec.Receive.Message",
     [("((frames.take k).map (·.2)).flatten.length < data.length",
       "((frames.take k).map (·.2)).flatten.length ≤ data.length")]),
    # A frame whose checksum says nothing.
    ("receive", SPEC + "Receive/Message.lean", "SnappyAsm.Spec.Receive.checked",
     [("    Block.littleEndian (body.take 4) = (maskedCrc32c data).toNat",
       "    (maskedCrc32c data).toNat = (maskedCrc32c data).toNat")]),
    # A caller that never has too little room.
    ("receive", SPEC + "Receive/Calls.lean", "SnappyAsm.Spec.Receive.Calls.room",
     [("      (reply : step s (stream.take need) capacity = .room more)",
       "      (reply : False ∧ step s (stream.take need) capacity = .room more)")]),
    # No message at all, which every refusal satisfies.
    ("receive", SPEC + "Receive/Message.lean", "SnappyAsm.Spec.Receive.Length.mk",
     [("  word : n < 2 ^ 64", "  word : False ∧ n < 2 ^ 64")]),
]


def inventory(lean, environment, weaken=False):
    """The declarations the contracts reach, how weakening each one changes them, and what else
    the audit had to say."""
    with tempfile.TemporaryDirectory(prefix="snappy-inventory-") as directory:
        path = Path(directory) / "inventory.json"
        env = dict(environment, SNAPPY_CONTRACT_INVENTORY=str(path),
                   SNAPPY_CONTRACT_WEAKEN="all" if weaken else "")
        result = subprocess.run([lean, str(AUDIT)], cwd=ROOT, env=env, capture_output=True,
                                text=True, check=False)
        assert path.exists(), result.stdout + result.stderr
        data = json.loads(path.read_text())
    return data["items"], data["changes"], result


def hashes(items):
    return {name: f"{hashlib.sha256(content.encode()).hexdigest()} {kind}"
            for name, (kind, content) in items.items()}


@functools.cache
def revisions():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    lines = [f"lean {(ROOT / 'lean-toolchain').read_text().strip()}"]
    for package in sorted(manifest["packages"], key=lambda package: package["name"]):
        directory = ROOT / ".lake/packages" / package["name"].strip("«»")
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=directory, text=True).strip()
        changed = subprocess.check_output(["git", "status", "--porcelain"], cwd=directory, text=True)
        assert actual == package["rev"] and not changed, f"{package['name']} is not at its pinned revision"
        lines.append(f"{package['name']} {package['rev']}")
    return lines


def render(items):
    declarations = sorted(f"{name} {value}" for name, value in hashes(items).items())
    return "\n".join(["# Written by scripts/check_contract_lock.py --write.", *revisions(), "",
                      *declarations]) + "\n"


def differences(locked, current):
    """The names whose line in the lock is missing, new or different."""
    parse = lambda text: dict(line.split(" ", 1) for line in text.splitlines() if line and line[0] != "#")
    before, after = parse(locked), parse(current)
    return {name for name in before.keys() | after.keys() if before.get(name) != after.get(name)}


def check_every_definition(items, changes, locked):
    """Weaken each declaration in the environment; the comparison has to name it."""
    assert {change["name"] for change in changes} == set(items), "a declaration was not weakened"
    for change in changes:
        weaker = {name: item for name, item in items.items() if name not in change["gone"]}
        weaker.update(change["changed"])
        assert change["name"] in differences(locked, render(weaker)), change["name"]
    print(f"The lock rejected each of {len(changes)} declarations when it was weakened")


def check_sources(lean, environment, locked):
    """Weaken definitions in their source and compile. The lock has to name each of them,
    whether or not the rest of the audit notices."""
    entries = subprocess.check_output([str(ROOT / ".lake/build/bin/emit"), "--list"], text=True).split()
    assert [entry for entry, *_ in WEAKER] == entries, "a public entry has no weakened definition"
    for entry, path, name, replacements in WEAKER + WEAKER_SPEC:
        root = "lean" if path.startswith("lean/") else "asm/x86-64"
        module = Path(path).relative_to(root)
        source = (ROOT / path).read_text()
        for old, new in replacements:
            assert source.count(old) == 1 and old != new, (path, old)
            source = source.replace(old, new)
        with tempfile.TemporaryDirectory(prefix="snappy-weaker-") as directory:
            temporary = Path(directory)
            library = overlay_cache(ROOT, temporary, module)
            weaker = temporary / "src" / module
            weaker.parent.mkdir(parents=True)
            weaker.write_text(source)
            env = dict(environment, LEAN_PATH=str(library) + os.pathsep + environment["LEAN_PATH"])
            result = subprocess.run([lean, "--root", str(temporary / "src"), str(weaker), "-o",
                                     str(library / module.with_suffix(".olean"))], cwd=ROOT, env=env,
                                    capture_output=True, text=True, check=False)
            assert result.returncode == 0, result.stdout + result.stderr
            items, _, result = inventory(lean, env)
        found = differences(locked, render(items))
        assert name in found, (entry, name, found)
        alone = "the rest of the audit accepts it" if result.returncode == 0 else "so does the audit"
        print(f"The lock rejected a weaker {name} under {entry}; {alone}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="accept the present definitions")
    args = parser.parse_args()
    lean, environment = lean_environment(ROOT)
    items, changes, result = inventory(lean, environment, weaken=not args.write)
    assert result.returncode == 0, result.stdout + result.stderr
    if args.write:
        LOCK.write_text(render(items))
        print(f"Wrote {len(items)} declarations")
        return
    locked = LOCK.read_text()
    found = differences(locked, render(items))
    assert not found and locked == render(items), (
        f"Definitions under the public contracts changed: {sorted(found)}. If this is meant, run "
        "scripts/check_contract_lock.py --write and let the difference of the lock be reviewed.")
    print(f"{len(items)} declarations under {len(WEAKER) + 1} contracts match the lock")
    check_every_definition(items, changes, locked)
    check_sources(lean, environment, locked)


if __name__ == "__main__":
    main()
