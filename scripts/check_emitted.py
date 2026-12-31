#!/usr/bin/env python3
"""Have the kernel compare the released assembly with the proved programs, and test that."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from check_contracts import ROOT, lean_environment, overlay_cache

GENERATED = ROOT / "asm/x86-64/generated"
CHECK = ROOT / "scripts/Emitted.lean"
PROGRAM = Path("SnappyAsm/X64/Block/Program.lean")
# One file changed after it was printed: an operand, a table byte, one line more, one line less.
CHANGES = {
    "operand": ("decompress-block", "cmpq $80, %r10\n", "cmpq $40, %r10\n"),
    "table byte": ("decompress-block", ".byte 16, 0, 1, 0,", ".byte 16, 0, 2, 0,"),
    "added instruction": ("read-u24", "\nret\n", "\nnop\nret\n"),
    "removed instruction": ("write-u24", "\nret\n", "\n"),
    "instruction before the program": ("read-u24", ".text\n", ".text\nnop\n"),
    "instruction after the program": ("read-u24", "\n.section", "\nnop\n.section"),
    "name": ("read-u24", "nyx_snappy_v1_read_u24_le", "nyx_snappy_v1_read_u24_be"),
}


def check(lean, environment, directory=GENERATED, only=None):
    env = dict(environment, SNAPPY_GENERATED=str(directory))
    if only:
        env["SNAPPY_EMITTED_ONLY"] = only
    result = subprocess.run([lean, str(CHECK)], cwd=ROOT, env=env, capture_output=True, text=True, check=False)
    return result.returncode, result.stdout + result.stderr


def reject(lean, environment, directory, only, label):
    code, output = check(lean, environment, directory, only)
    assert code != 0 and "error" in output, (label, output)
    print(f"The kernel rejected assembly with: {label}")


def check_changes(lean, environment):
    for label, (entry, old, new) in CHANGES.items():
        with tempfile.TemporaryDirectory(prefix="snappy-emitted-") as temporary:
            directory = Path(temporary) / "generated"
            shutil.copytree(GENERATED, directory)
            path = directory / f"{entry}.s"
            text = path.read_text()
            assert old in text, (label, old)
            path.write_text(text.replace(old, new) if label == "name" else text.replace(old, new, 1))
            reject(lean, environment, directory, entry, label)


def check_exchanged_program(lean, environment):
    """Print another program than the proved one, without changing any definition."""
    source = (ROOT / "asm/x86-64" / PROGRAM).read_text()
    marker = "def program : Program := code ++"
    guard = "ins (.cmp (.reg .r10) (.imm (.int64 80)))"
    assert source.count(marker) == 1 and source.count(guard) == 1
    exchange = f"""def other : Program := program.map fun directive =>
  if directive = {guard} then {guard.replace("80", "40")} else directive

"""
    with tempfile.TemporaryDirectory(prefix="snappy-exchanged-") as temporary:
        temporary = Path(temporary)
        library = overlay_cache(ROOT, temporary, PROGRAM)
        changed = temporary / "src" / PROGRAM
        changed.parent.mkdir(parents=True)
        body = source[source.index(marker):source.index("\nend SnappyAsm.X64.Block")]
        original = body.replace("def program", "def proved")
        changed.write_text(source.replace(body, original + "\n" + exchange.replace("program.map", "proved.map") +
                                          "@[implemented_by other]\n" + body))
        env = dict(environment, LEAN_PATH=str(library) + os.pathsep + environment["LEAN_PATH"])
        subprocess.run([lean, "--root", str(temporary / "src"), str(changed), "-o",
                        str(library / PROGRAM.with_suffix(".olean"))], cwd=ROOT, env=env, check=True)
        directory = temporary / "generated"
        shutil.copytree(GENERATED, directory)
        # The emitter's own modules hide their code from the interpreter, so print it here.
        printer = temporary / "Print.lean"
        printer.write_text("""import SnappyAsm.X64.Block.Program
import Kraken.X64.PrintATT
def main : IO Unit := IO.print (Kraken.X64.toATT SnappyAsm.X64.Block.program)
""")
        printed = subprocess.check_output([lean, "--run", str(printer)], cwd=ROOT, env=env, text=True)
        assert "cmpq $40, %r10\n" in printed, "the exchanged program was not printed"
        path = directory / "decompress-block.s"
        head, rest = path.read_text().split(".p2align 6\n")
        path.write_text(head + ".p2align 6\n" + printed + rest[rest.index("\n.size "):])
        # What `program` means is the same with and without the attribute.
        reject(lean, environment, directory, "decompress-block", "another program behind implemented_by")


def main():
    lean, environment = lean_environment(ROOT)
    code, output = check(lean, environment)
    assert code == 0, output
    print(output, end="")
    check_changes(lean, environment)
    check_exchanged_program(lean, environment)


if __name__ == "__main__":
    main()
