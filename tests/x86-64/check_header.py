#!/usr/bin/env python3
"""Compile the public header strictly as C11 and C++11/14/17/20."""

from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def main():
    source = '#include "nyx_snappy.h"\n'
    for compiler in ("gcc", "clang"):
        for language, versions in (("c", ("c11",)),
                                   ("c++", ("c++11", "c++14", "c++17", "c++20"))):
            for version in versions:
                subprocess.run([compiler, "-x", language, f"-std={version}",
                                "-pedantic-errors", "-Wall", "-Wextra", "-Werror",
                                "-fsyntax-only", "-I", str(ROOT / "include"), "-"],
                               input=source, text=True, check=True)
    print("Header accepted by GCC and Clang in C11 and C++11/14/17/20")


if __name__ == "__main__":
    main()
