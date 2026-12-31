#!/usr/bin/env python3
"""Prove the alignment-only release delta at source and linked ELF byte levels."""

import argparse
import ctypes
import json
from pathlib import Path
import re
import subprocess
import tempfile

from check_table_image import Elf

ROOT = Path(__file__).resolve().parents[2]
BASELINE = "f6c139ab86eab559cd367b1e1ea2e1f575f23356"
DIRECTIVE = b".p2align 6\n"
# Rewritten since the baseline: only their alignment is checked, as for a newer entry.
REWRITTEN = {"asm/x86-64/generated/decompress-block.s"}


def baseline(path):
    return subprocess.check_output(["git", "show", f"{BASELINE}:{path}"], cwd=ROOT)


def check_source(before, after):
    assert after.count(DIRECTIVE) == 1, "expected exactly one entry alignment"
    assert after.replace(DIRECTIVE, b"") == before, "non-layout assembly change"
    function = re.findall(rb"^\.type ([a-zA-Z_][a-zA-Z_0-9]*), @function$", before, re.M)
    assert len(function) == 1
    assert DIRECTIVE + function[0] + b":\n" in after, "alignment must precede entry label"
    return re.findall(rb"^\.type ([a-zA-Z_][a-zA-Z_0-9]*), @(?:function|object)$", before, re.M)


def reject(check, *args):
    try:
        check(*args)
    except AssertionError:
        return
    raise AssertionError("alignment negative control survived")


def new_entries():
    """Entries released or rewritten after the baseline; their bytes are the emitter's alone."""
    released = json.loads((ROOT / "asm/x86-64/generated/manifest.json").read_text())
    old = json.loads(baseline("asm/x86-64/generated/manifest.json"))
    return sorted(path for path in released if path.endswith(".s") and (path not in old or path in REWRITTEN))


def check_new(cc, directory):
    names = []
    for path in new_entries():
        source = (ROOT / path).read_bytes()
        assert source.count(DIRECTIVE) == 1, "expected exactly one entry alignment"
        names.extend(name.decode() for name in re.findall(rb"^\.globl (nyx_snappy_v1_\w+)$", source, re.M))
    assert len(names) == len(new_entries())
    binary = directory / f"{cc}-new.so"
    subprocess.run([cc, "-fPIC", "-shared", *(str(ROOT / path) for path in new_entries()),
                    "-o", str(binary)], check=True)
    for name in names:
        aligned(Elf(binary).symbol(name).value)
    return len(names)


def body(elf, name):
    symbol = elf.symbol(name)
    offset = elf.offset(symbol)
    return elf.data[offset:offset + symbol.size]


def equal_body(expected, actual):
    assert expected == actual, "linked instruction or table bytes changed"


def aligned(address):
    assert address % 64 == 0, "function entry is not 64-byte aligned"


def sources(directory, padding):
    manifest = json.loads(baseline("asm/x86-64/generated/manifest.json"))
    paths = sorted(path for path in manifest if path.endswith(".s") and path not in REWRITTEN)
    assert len(paths) == 4
    old_paths, new_paths, symbols, functions = [], [], [], []
    for path in paths:
        before, after = baseline(path), (ROOT / path).read_bytes()
        names = [name.decode() for name in check_source(before, after)]
        symbols.extend(names)
        functions.append(names[0])
        reject(check_source, before, before)
        reject(check_source, before, after + b"nop\n")
        for label, data, targets in (("before", before, old_paths), ("after", after, new_paths)):
            target = directory / f"{label}-{Path(path).name}"
            prefix = f".text\n.space {padding}, 0x90\n".encode() if padding else b""
            target.write_bytes(prefix + data)
            targets.append(str(target))
    return old_paths, new_paths, symbols, functions


def check_link(cc, directory, padding, mode):
    old_paths, new_paths, symbols, functions = sources(directory, padding)
    main = directory / "main.c"
    main.write_text("int main(void) { return 0; }\n")
    flags = ["-fPIC", "-shared"] if mode == "shared" else ["-fPIE", "-pie", str(main)]
    images = []
    for label, paths in (("before", old_paths), ("after", new_paths)):
        binary = directory / f"{cc}-{padding}-{mode}-{label}"
        subprocess.run([cc, *flags, *paths, "-o", str(binary)], check=True)
        images.append(Elf(binary))
    before, after = images
    for name in symbols:
        expected, actual = body(before, name), body(after, name)
        assert expected, f"empty symbol: {name}"
        equal_body(expected, actual)
        reject(equal_body, expected, bytes([actual[0] ^ 1]) + actual[1:])
    for name in functions:
        aligned(after.symbol(name).value)
    if mode == "shared":
        library = ctypes.CDLL(str(after.path))
        for name in functions:
            aligned(ctypes.cast(getattr(library, name), ctypes.c_void_p).value)
    else:
        subprocess.run([str(after.path)], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", choices=("gcc", "clang"), required=True)
    args = parser.parse_args()
    reject(aligned, 65)
    with tempfile.TemporaryDirectory(prefix="snappy-alignment-") as directory:
        for padding in (0, 1, 17, 63):
            for mode in ("pie", "shared"):
                check_link(args.cc, Path(directory), padding, mode)
        added = check_new(args.cc, Path(directory))
    print(f"{args.cc}: {added} newer or rewritten entries are 64-byte aligned")
    print(f"{args.cc}: four 64-byte-aligned entries; identical function/table bytes to {BASELINE}; "
          "four prefix sizes, PIE/DSO/runtime and missing-alignment/changed-byte controls pass")


if __name__ == "__main__":
    main()
