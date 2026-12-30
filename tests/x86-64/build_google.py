#!/usr/bin/env python3
"""Build the pinned independent Google Snappy C API for differential tests only."""

import argparse
from pathlib import Path
import subprocess

COMMIT = "946606459314e55d029c85f9a8c46f8809467f0f"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--cmake", default="cmake")
    args = parser.parse_args()
    directory = args.directory.resolve()
    directory.mkdir(parents=True, exist_ok=False)
    source, build = directory / "source", directory / "build"
    subprocess.run(["git", "init", str(source)], check=True, capture_output=True)
    subprocess.run(["git", "-C", str(source), "remote", "add", "origin",
                    "https://github.com/google/snappy.git"], check=True)
    subprocess.run(["git", "-C", str(source), "fetch", "--depth=1", "origin", COMMIT], check=True)
    subprocess.run(["git", "-C", str(source), "checkout", "--detach", "FETCH_HEAD"], check=True)
    actual = subprocess.check_output(["git", "-C", str(source), "rev-parse", "HEAD"], text=True).strip()
    assert actual == COMMIT
    subprocess.run([args.cmake, "-S", str(source), "-B", str(build), "-DCMAKE_BUILD_TYPE=Release",
                    "-DBUILD_SHARED_LIBS=ON", "-DSNAPPY_BUILD_TESTS=OFF", "-DSNAPPY_BUILD_BENCHMARKS=OFF"], check=True)
    subprocess.run([args.cmake, "--build", str(build), "--parallel", "2"], check=True)
    assert (build / "libsnappy.so").is_file()
    print(f"Google Snappy {COMMIT}: {build / 'libsnappy.so'}")


if __name__ == "__main__":
    main()
