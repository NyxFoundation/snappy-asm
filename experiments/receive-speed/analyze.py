#!/usr/bin/env python3
"""Report paired, moving-block bootstrap intervals without deleting slow samples."""
import argparse
import json
import math
from pathlib import Path
import random
import statistics


def interval(ours, reference):
    assert len(ours) == len(reference) and len(ours) >= 80
    ratios = [b / a for a, b in zip(ours, reference)]
    assert all(math.isfinite(x) and x > 0 for x in ratios)
    logs = [math.log(x) for x in ratios]
    # Preserve local timing correlation by resampling contiguous groups of 8.
    groups = [statistics.mean(logs[i:i + 8]) for i in range(0, len(logs), 8)]
    rng = random.Random(0x534e4150)
    draws = sorted(math.exp(statistics.mean(rng.choices(groups, k=len(groups)))) for _ in range(4000))
    ordered = sorted(ratios)
    return {'ratio': math.exp(statistics.mean(logs)), 'median_ratio': statistics.median(ratios),
            'ci95': [draws[99], draws[3899]],
            'spread95': [ordered[int(len(ordered) * .025)], ordered[int(len(ordered) * .975)]],
            'median_native_ns': statistics.median(ours), 'median_snap_ns': statistics.median(reference),
            'accepted': draws[99] >= .98}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    result = {'method': '95% percentile interval of paired geometric-mean ratios; contiguous groups of 8; 4000 deterministic bootstrap draws; no discarded retained samples',
              'raw': [], 'crc': []}
    for path in sorted(args.directory.glob('raw-*.jsonl')):
        for line in path.read_text().splitlines():
            row = json.loads(line)
            result['raw'].append({'file': path.name, 'class': row['class'], 'candidate': row['candidate'],
                                  'size': row['size'], **interval(row['native_ns'], row['snap_ns'])})
    for path in sorted(args.directory.glob('crc-*.jsonl')):
        rows = [json.loads(line) for line in path.read_text().splitlines()]
        references = {row['size']: row['samples_ns'] for row in rows if row['candidate'] == 'snap-auto'}
        for row in rows:
            result['crc'].append({'file': path.name, 'candidate': row['candidate'], 'size': row['size'],
                                  **interval(row['samples_ns'], references[row['size']])})
    assert result['raw'] and result['crc'], 'missing measurements'
    (args.directory / 'summary.json').write_text(json.dumps(result, indent=2) + '\n')
    for candidate in sorted({row['candidate'] for row in result['raw']}):
        rows = [row for row in result['raw'] if row['candidate'] == candidate]
        worst = min(rows, key=lambda row: row['ci95'][0])
        print(candidate, 'accepted', sum(row['accepted'] for row in rows), '/', len(rows), 'worst', worst['class'], worst['ci95'])


if __name__ == '__main__':
    main()
