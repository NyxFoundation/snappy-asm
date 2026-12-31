#!/usr/bin/env python3
"""Check Cargo's actual image using the canonical producer ELF verifier."""
import argparse
from pathlib import Path
import re
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests/x86-64"))
from check_table_image import check_image


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    args = parser.parse_args()
    source = (ROOT / "asm/x86-64/generated/masked-crc32c.s").read_text()
    tables = re.findall(r"^\.type (\w+), @object$", source, re.M)
    function = re.findall(r"^\.globl (\w+)$", source, re.M)[0]
    assert len(tables) == 1
    expected = bytes(int(value.strip()) for line in source.splitlines()
                     if line.startswith(".byte ") for value in line[6:].split(","))
    with tempfile.TemporaryDirectory(prefix="snappy-rust-image-") as directory:
        image = Path(directory) / "consumer"
        shutil.copyfile(args.image, image)
        check_image(image, (function, tables[0]), expected)
    print("Cargo-linked table, read-only placement, RIP address, relocations and mutation pass")


if __name__ == "__main__":
    main()
