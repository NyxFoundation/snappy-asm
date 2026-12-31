#!/usr/bin/env python3
"""Measure every CRC-32C candidate alone, twice, and compare each with snap's CPU version."""
import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from analyze import interval


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    directory = parser.parse_args().directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    with (directory / 'crc-build.log').open('w') as log:
        subprocess.run([sys.executable, str(HERE / 'build_crc.py'), str(directory / 'crc')],
                       stdout=log, stderr=log, check=True)
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    result = []
    for iteration in range(2):
        text = subprocess.check_output([str(directory / 'crc/crc-probe')], text=True)
        rows = [json.loads(line) for line in text.splitlines()]
        snap = {row['size']: row['samples_ns'] for row in rows if row['candidate'] == 'snap-auto'}
        for row in rows:
            result.append({'run': iteration, 'candidate': row['candidate'], 'size': row['size'],
                           'median_ns': statistics.median(row['samples_ns']),
                           **interval(row['samples_ns'], snap[row['size']])})
    (directory / 'crc-summary.json').write_text(json.dumps(result, indent=1) + '\n')


if __name__ == '__main__':
    main()
