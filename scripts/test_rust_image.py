#!/usr/bin/env python3
"""Reject assembly rewritten by build.rs, even when its runtime checks pass."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MUTATION = '''let rewritten: Vec<_> = assemblies.iter().map(|assembly| {
        let source = std::fs::read_to_string(assembly).unwrap();
        let path = std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap())
            .join(std::path::Path::new(assembly).file_name().unwrap());
        std::fs::write(&path, source.replace("\\nret\\n", "\\nnop\\nret\\n")).unwrap();
        path
    }).collect();
    cc::Build::new().files(rewritten).compile("nyx_snappy_v1");'''


def main():
    with tempfile.TemporaryDirectory(prefix="snappy-build-mutation-") as temporary:
        directory = Path(temporary)
        for name in ["Cargo.toml", "Cargo.lock"]:
            shutil.copyfile(ROOT / name, directory / name)
        for name in ["src", "asm/x86-64/generated"]:
            shutil.copytree(ROOT / name, directory / name)
        (directory / "examples").mkdir()
        shutil.copyfile(ROOT / "examples/native_image.rs", directory / "examples/native_image.rs")
        source = (ROOT / "build.rs").read_text()
        original = 'cc::Build::new().files(assemblies).compile("nyx_snappy_v1");'
        assert source.count(original) == 1, "update the build mutation for the current build.rs"
        (directory / "build.rs").write_text(source.replace(original, MUTATION))
        env = dict(os.environ, CARGO_TARGET_DIR=str(directory / "target"))
        subprocess.run(["cargo", "+1.97.1", "run", "--locked", "--release", "--example", "native_image"],
                       cwd=directory, env=env, check=True)
        image = directory / "target/release/examples/native_image"
        result = subprocess.run(["python3", str(ROOT / "scripts/check_rust_image.py"), str(image)],
                                capture_output=True, text=True)
        assert result.returncode != 0, "build.rs instruction mutation survived image verification"
        assert "linked instruction" in result.stderr, result.stderr
    print("build.rs nop-before-ret mutation runs successfully but fails instruction verification")


if __name__ == "__main__":
    main()
