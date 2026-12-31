#!/usr/bin/env python3
"""Measure the existing native CRC and snap's unchanged software/CPU dispatch."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests/x86-64"))
from benchmark import MANIFEST, reference_sources


def main():
    source = reference_sources()
    build = subprocess.run(["cargo", "+1.97.1", "build", "--locked", "--release", "--message-format=json",
                            "--manifest-path", str(MANIFEST)], capture_output=True, text=True, check=True)
    messages = [json.loads(line) for line in build.stdout.splitlines() if line.startswith("{")]
    output = next(m["out_dir"] for m in messages if m["reason"] == "build-script-executed" and "snap" in m["package_id"])
    prefix = "#![allow(dead_code)]\n" + "\n".join(
        f"#[path = {json.dumps(str(source / (name + '.rs')))}] mod {name};" for name in ["bytes", "crc32_table"])
    prefix += f"\nmod reference {{ include!({json.dumps(str(source / 'crc32.rs'))});\n"
    prefix += "pub fn software(bytes: &[u8]) -> u32 { CheckSummer { sse42: false }.crc32c_masked(bytes) }\n"
    prefix += "pub fn automatic(bytes: &[u8]) -> u32 { CheckSummer::new().crc32c_masked(bytes) } }\n"
    with tempfile.TemporaryDirectory(prefix="crc-breakdown-") as temporary:
        directory = Path(temporary)
        rust, obj, binary = directory / "probe.rs", directory / "crc.o", directory / "probe"
        rust.write_text(prefix + (ROOT / "measurements/crc_probe.rs").read_text())
        subprocess.run(["gcc", "-c", str(ROOT / "asm/x86-64/generated/masked-crc32c.s"), "-o", str(obj)], check=True)
        subprocess.run(["rustc", "+1.97.1", "--edition=2021", "-O", str(rust), "-C", f"link-arg={obj}", "-o", str(binary)],
                       env=dict(os.environ, OUT_DIR=output), check=True)
        subprocess.run([str(binary)], check=True)


if __name__ == "__main__":
    main()
