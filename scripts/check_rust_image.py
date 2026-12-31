#!/usr/bin/env python3
"""Check Cargo's actual image using the canonical producer ELF verifier."""
import argparse
import os
from pathlib import Path
import re
import shutil
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests/x86-64"))
from check_table_image import check_image
from check_alignment import aligned, body, equal_body
from check_table_image import Elf


TABLES = [f"asm/x86-64/generated/{name}.s"
          for name in ("masked-crc32c", "masked-crc32c-clmul", "copy-crc32c-clmul",
                       "decompress-block")]


def committed(path):
    return subprocess.check_output(["git", "show", f"HEAD:{path}"], cwd=ROOT)


def check_instructions(image, directory):
    paths = subprocess.check_output(["git", "ls-tree", "-r", "--name-only", "HEAD",
                                     "asm/x86-64/generated"], cwd=ROOT, text=True).splitlines()
    assemblies = []
    for path in paths:
        if path.endswith(".s"):
            assembly = directory / Path(path).name
            assembly.write_bytes(committed(path))
            assemblies.append(str(assembly))
    assert assemblies, "no committed reference assembly"
    reference = directory / "direct.so"
    subprocess.run([*shlex.split(os.environ.get("CC", "cc")), "-fPIC", "-shared",
                    *assemblies, "-o", str(reference)], check=True)
    names = re.findall(rb"fn (nyx_snappy_v1_\w+)\(", committed("src/ffi.rs"))
    assert names and len(names) == len(set(names)), "invalid committed FFI entry inventory"
    actual, expected = Elf(image), Elf(reference)
    for raw in names:
        name = raw.decode()
        expected_body, actual_body = body(expected, name), body(actual, name)
        assert expected_body, f"empty reference body: {name}"
        try:
            equal_body(expected_body, actual_body)
        except AssertionError as error:
            raise AssertionError(f"{error}: {name}") from error
        aligned(actual.symbol(name).value)
    print(f"{len(names)} linked FFI instruction bodies match committed assembly exactly")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="snappy-rust-image-") as directory:
        image = Path(directory) / "consumer"
        shutil.copyfile(args.image, image)
        check_instructions(image, Path(directory))
        for path in TABLES:
            source = committed(path).decode()
            table, = re.findall(r"^\.type (\w+), @object$", source, re.M)
            function = re.findall(r"^\.globl (\w+)$", source, re.M)[0]
            expected = bytes(int(value.strip()) for line in source.splitlines()
                             if line.startswith(".byte ") for value in line[6:].split(","))
            check_image(image, (function, table), expected)
    print(f"{len(TABLES)} Cargo-linked tables, read-only placement, RIP address, relocations and mutation pass")


if __name__ == "__main__":
    main()
