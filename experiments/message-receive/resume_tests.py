#!/usr/bin/env python3
"""Run the adapter tests on the model and the native step, and on the model under Miri."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile
from build import compile_objects

CRATE = Path(__file__).resolve().parent / 'resume-tests'
TARGET = 'x86_64-unknown-linux-gnu'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--miri', help='toolchain that has Miri, such as miri or nightly')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='resume-tests-') as directory:
        objects = compile_objects(Path(directory))
        flags = ' '.join(['--cfg linked_step', *(f'-C link-arg={path}' for path in objects)])
        subprocess.run(['cargo', '+1.97.1', 'test', '--locked', '--release', '--target', TARGET, '--lib'],
                       cwd=CRATE, env=dict(os.environ, RUSTFLAGS=flags), check=True)
    if args.miri:
        command = ['cargo', f'+{args.miri}', 'miri', 'test', '--locked', '--lib']
        subprocess.run(command, cwd=CRATE, check=True)
        broken = subprocess.run([*command, 'should_return'], cwd=CRATE, capture_output=True, text=True,
                                env=dict(os.environ, RUSTFLAGS='--cfg broken_step'))
        assert broken.returncode != 0 and 'uninitialized' in broken.stderr + broken.stdout, broken.stderr
        print('Miri rejects a step that claims bytes it never wrote')


if __name__ == '__main__':
    main()
