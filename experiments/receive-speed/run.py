#!/usr/bin/env python3
"""Manual-only repeatable evidence collection, without changing production code."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tests/x86-64'))
from block_fixtures import verify_source


def run(command, output, env=None):
    with output.open('w') as log:
        subprocess.run(list(map(str, command)), cwd=ROOT, env=env, stdout=log, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--source', type=Path)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    meta = {'revision': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
            'cpu': Path('/proc/cpuinfo').read_text(), 'platform': platform.platform(), 'core': core,
            'gcc': subprocess.check_output(['gcc', '--version'], text=True),
            'rustc': subprocess.check_output(['rustc', '+1.97.1', '--version'], text=True),
            'status': 'unproved feasibility measurements; never a production backend'}
    (output / 'metadata.json').write_text(json.dumps(meta, indent=2) + '\n')
    source = args.source
    if source is None:
        run(['python3', ROOT / 'tests/x86-64/build_google.py', output / 'google'], output / 'google-build.log')
        source = output / 'google/source'
    verify_source(source.resolve())
    run(['python3', HERE / 'build.py', output / 'decode'], output / 'decode-build.log')
    run(['python3', HERE / 'guards.py', output / 'decode/decoders.so'], output / 'guards.log')
    run(['python3', HERE / 'build_crc.py', output / 'crc'], output / 'crc-build.log')
    run(['python3', HERE / 'inventory.py', output], output / 'instruction-inventory.log')
    env = dict(os.environ, TRIALS='160', CANDIDATES='proved,vector')
    for round in range(2):
        run([output / 'decode/probe', source / 'testdata'], output / f'raw-{round}.jsonl', env)
        run([output / 'crc/crc-probe'], output / f'crc-{round}.jsonl')
    binaries = [*sorted((output / 'decode').glob('*.o')), *sorted((output / 'crc').glob('*.o'))]
    hashes = {str(path.relative_to(output)): hashlib.sha256(path.read_bytes()).hexdigest() for path in binaries}
    (output / 'binary-hashes.json').write_text(json.dumps(hashes, indent=2) + '\n')
    run(['python3', HERE / 'analyze.py', output], output / 'summary.txt')


if __name__ == '__main__':
    main()
