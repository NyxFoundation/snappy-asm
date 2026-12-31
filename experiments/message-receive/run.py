#!/usr/bin/env python3
"""Run complete receive measurements; CI receives only aggregate profiles."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import threading
import time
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
              'input': os.environ.get('INPUT', 'cold') + ('-waits' if os.environ.get('WAITS') else ''),
              'scope': 'complete receive CPU path on ready AsyncRead; not socket latency or async suspension'}
    (directory / 'metadata.json').write_text(json.dumps(record, indent=2) + '\n')


class Load:
    """Samples the machine's load while a measurement runs, to be read beside its result."""

    def __init__(self, path):
        self.path, self.stop = path, threading.Event()
        self.thread = threading.Thread(target=self.sample, daemon=True)

    def sample(self):
        with self.path.open('a') as output:
            while True:
                fields = list(map(int, Path('/proc/stat').read_text().splitlines()[0].split()[1:9]))
                output.write(json.dumps({'time': time.time(), 'loadavg': Path('/proc/loadavg').read_text().split()[:3],
                                         'busy_jiffies': sum(fields) - fields[3] - fields[4], 'jiffies': sum(fields)}) + '\n')
                output.flush()
                if self.stop.wait(5):
                    return

    def __enter__(self):
        self.thread.start()

    def __exit__(self, *_):
        self.stop.set()
        self.thread.join()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--manifest', type=Path)
    parser.add_argument('--binary', type=Path)
    parser.add_argument('--profile', type=Path, default=HERE / 'profiles.json')
    parser.add_argument('--runs', type=int, default=2)
    parser.add_argument('--each', action='store_true', help='also measure every message on its own')
    parser.add_argument('--each-only', action='store_true', help='measure single messages and no groups')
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
    with Load(directory / 'load.jsonl'):
        for iteration in range(args.runs):
            if not args.each_only:
                command([str(binary), 'measure', str(manifest)], directory / f'receive-{iteration}.jsonl')
            if args.each or args.each_only:
                command([str(binary), 'measure-each', str(manifest)], directory / f'each-{iteration}.jsonl')
    if not args.each_only:
        analyze.summarize(directory)
    if args.each or args.each_only:
        analyze.each(directory)


if __name__ == '__main__':
    main()
