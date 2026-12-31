#!/usr/bin/env python3
"""Paired whole-message intervals, retaining every collected timing sample."""
import argparse
import importlib.util
import json
import math
import multiprocessing
from pathlib import Path
import random
import statistics

HERE = Path(__file__).resolve().parent


def time_interval(values):
    groups = [statistics.mean(math.log(x) for x in values[i:i + 8]) for i in range(0, len(values), 8)]
    rng = random.Random(0x52454356)
    draws = sorted(math.exp(statistics.mean(rng.choices(groups, k=len(groups)))) for _ in range(4000))
    return [draws[99], draws[3899]]


def summarize(directory):
    spec = importlib.util.spec_from_file_location('paired_analysis', HERE.parent / 'receive-speed/analyze.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    result = []
    for path in sorted(directory.glob('receive-*.jsonl')):
        for line in path.read_text().splitlines():
            row = json.loads(line)
            native, rust = row.pop('native_ns'), row.pop('rust_ns')
            times = module.interval(native, rust)
            times.pop('accepted')
            times['median_rust_ns'] = times.pop('median_snap_ns')
            result.append({**row, **times, 'file': path.name,
                'native_time_ci95_ns': time_interval(native), 'rust_time_ci95_ns': time_interval(rust),
                'lower95_at_least_one': times['ci95'][0] >= 1.0})
    assert result
    (directory / 'summary.json').write_text(json.dumps(result, indent=2) + '\n')
    for row in result:
        print(row['file'], row['name'], row['candidate'], row['fragment'],
              'ratio', round(row['ratio'], 3), 'ci95', [round(x, 3) for x in row['ci95']],
              'ns', round(row['median_native_ns'], 1), round(row['median_rust_ns'], 1))


def message(line):
    row = json.loads(line)
    logs = [math.log(rust / native) for native, rust in zip(row['native_ns'], row['rust_ns'], strict=True)]
    groups = [statistics.mean(logs[i:i + 8]) for i in range(0, len(logs), 8)]
    rng, count = random.Random(0x52454356), len(groups)
    draws = sorted(sum(rng.choices(groups, k=count)) / count for _ in range(4000))
    return {'name': row['name'], 'kind': row['kind'], 'source': row['source'], 'candidate': row['candidate'],
            'fragment': row['fragment'], 'size': row['sizes'][0], 'wire_size': row['wire_sizes'][0],
            'median_native_ns': statistics.median(row['native_ns']), 'median_rust_ns': statistics.median(row['rust_ns']),
            'ratio': math.exp(statistics.mean(logs)), 'ci95': [math.exp(draws[99]), math.exp(draws[3899])]}


def each(directory):
    """One interval per message and run, so a mean over a group cannot hide a slow message."""
    result = []
    for path in sorted(directory.glob('each-*.jsonl')):
        with multiprocessing.Pool() as pool:
            rows = pool.map(message, path.read_text().splitlines(), chunksize=16)
        result.extend({**row, 'file': path.name} for row in rows)
    (directory / 'each.json').write_text(json.dumps(result, indent=1) + '\n')
    groups = {}
    for row in result:
        groups.setdefault((row['source'], row['kind'], row['candidate']), []).append(row)
    for key, rows in sorted(groups.items()):
        print(*key, 'messages', len({row['name'] for row in rows}),
              'lowest ratio', round(min(row['ratio'] for row in rows), 3),
              'lowest bound', round(min(row['ci95'][0] for row in rows), 3),
              'bounds below one', sum(row['ci95'][0] < 1 for row in rows), 'of', len(rows))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    summarize(parser.parse_args().directory)
