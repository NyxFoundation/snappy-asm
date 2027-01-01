#!/usr/bin/env python3
"""Build a separate rev-pinned git consumer with Lean/lake/elan forbidden."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MAIN = '''use futures::{executor::block_on, io::Cursor};
fn main() {
    assert_eq!(snappy_asm::decompress_block(&[3, 8, 97, 98, 99], 3).unwrap(), b"abc");
    assert!(snappy_asm::decompress_block(&[3, 8, 97, 98, 99], 2).is_err());
    assert_eq!(snappy_asm::block_length(&[3]).unwrap(), 3);
    let cpu = snappy_asm::Clmul::detect().expect("the check needs a CPU with PCLMULQDQ");
    let mut copied = [std::mem::MaybeUninit::uninit(); 3];
    let (crc, written) = cpu.copy_crc32c(b"abc", &mut copied).unwrap();
    assert_eq!((crc, &*written), (cpu.masked_crc32c(b"abc").unwrap(), &b"abc"[..]));
    let limits = snappy_asm::FrameLimits { max_output: 3, max_compressed: 64 };
    let mut frame = b"\\xff\\x06\\0\\0sNaPpY\\x01\\x07\\0\\0".to_vec();
    frame.extend_from_slice(&snappy_asm::masked_crc32c(b"abc").unwrap().to_le_bytes());
    frame.extend_from_slice(b"abcNEXT");
    let mut input = Cursor::new(frame);
    assert_eq!(block_on(snappy_asm::read_framed(&mut input, 3, limits)).unwrap(), b"abc");
    assert_eq!(input.position(), 21);
    let message = [&b"\\x03"[..], input.get_ref()].concat();
    let mut input = Cursor::new(message);
    let incoming = block_on(cpu.receive_length(&mut input, 3)).unwrap();
    assert_eq!((incoming.length(), input.position()), (3, 1));
    assert_eq!(block_on(incoming.receive(&mut input, 21)).unwrap(), b"abc");
    assert_eq!(input.position(), 22);
    input.set_position(0);
    assert!(block_on(cpu.receive_message(&mut input, 2)).is_err());
}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", default="HEAD")
    args = parser.parse_args()
    revision = subprocess.check_output(["git", "rev-parse", args.revision], cwd=ROOT, text=True).strip()
    with tempfile.TemporaryDirectory(prefix="snappy-git-consumer-") as temporary:
        directory = Path(temporary)
        (directory / "src").mkdir()
        blockers = directory / "forbidden"
        blockers.mkdir()
        for name in ["lean", "lake", "elan"]:
            blocker = blockers / name
            blocker.write_text("#!/bin/sh\necho 'Lean must not run in consumers' >&2\nexit 97\n")
            blocker.chmod(0o755)
        manifest = f'''[package]
name = "external-snappy-consumer"
version = "0.1.0"
edition = "2024"
[dependencies]
snappy-asm = {{ git = {json.dumps(ROOT.as_uri())}, rev = "{revision}" }}
futures = "=0.3.34"
'''
        (directory / "Cargo.toml").write_text(manifest)
        (directory / "src/main.rs").write_text(MAIN)
        env = dict(os.environ, PATH=f"{blockers}:{os.environ['PATH']}",
                   ELAN_HOME=str(directory / "no-lean"), CARGO_TARGET_DIR=str(directory / "target"))
        subprocess.run(["cargo", "+1.97.1", "run", "--release"], cwd=directory, env=env, check=True)
        subprocess.run(["python3", str(ROOT / "scripts/check_rust_image.py"),
                        str(directory / "target/release/external-snappy-consumer")], check=True)
    print(f"Separate Cargo git consumer at {revision}, without Lean: passed")


if __name__ == "__main__":
    main()
