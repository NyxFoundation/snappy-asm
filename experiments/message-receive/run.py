#!/usr/bin/env python3
"""Run complete receive measurements; CI receives only aggregate profiles."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import analyze

HERE = Path(__file__).resolve().parent


def command(args, logfile, environment=None):
    with logfile.open('w') as output:
        subprocess.run(args, stdout=output, stderr=subprocess.STDOUT,
                       env=environment, check=True)


def metadata(directory, binary):
    def output(args):
        return subprocess.check_output(args, text=True)
    record = {'revision': output(['git', 'rev-parse', 'HEAD']).strip(),
              'cpu': Path('/proc/cpuinfo').read_text(), 'affinity': sorted(os.sched_getaffinity(0)),
              'gcc': output(['gcc', '--version']).splitlines()[0],
              'rustc': output(['rustc', '+1.97.1', '--version']).strip(),
              'binary_sha256': hashlib.sha256(binary.read_bytes()).hexdigest(),
              'scope': 'complete receive CPU path on ready AsyncRead; not socket latency or async suspension'}
    (directory / 'metadata.json').write_text(json.dumps(record, indent=2) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--manifest', type=Path)
    parser.add_argument('--binary', type=Path)
    parser.add_argument('--profile', type=Path, default=HERE / 'profiles.json')
    parser.add_argument('--runs', type=int, default=2)
    parser.add_argument('--each', action='store_true', help='also measure every message on its own')
    args = parser.parse_args()
    directory = args.directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    command([sys.executable, str(HERE / 'test_tools.py')], directory / 'tools-tests.log')
    binary = args.binary.resolve() if args.binary else directory / 'build/message-receive'
    if not args.binary:
        command([sys.executable, str(HERE / 'build.py'), str(directory / 'build')], directory / 'build.log')
    manifest = args.manifest.resolve() if args.manifest else directory / 'synthetic/manifest.json'
    if not args.manifest:
        command([sys.executable, str(HERE / 'generate.py'), str(args.profile), str(manifest.parent)], directory / 'generate.log')
    command([str(binary), 'validate'], directory / 'validation.log')
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    metadata(directory, binary)
    for iteration in range(args.runs):
        command([str(binary), 'measure', str(manifest)], directory / f'receive-{iteration}.jsonl')
        if args.each:
            command([str(binary), 'measure-each', str(manifest)], directory / f'each-{iteration}.jsonl')
    analyze.summarize(directory)
    if args.each:
        analyze.each(directory)


if __name__ == '__main__':
    main()
