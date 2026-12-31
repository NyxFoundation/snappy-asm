#!/usr/bin/env python3
"""Export only aggregate structural statistics, never literal or SSZ content."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import wire


def inspect(manifest):
    groups = {}
    for case in json.loads(manifest.read_text()):
        data = (manifest.parent / case['wire']).read_bytes()
        end, size, frames, _ = wire.message(data, case['kind'], materialize=True)
        assert end == len(data)
        bucket = 1 << ((max(1, size) - 1).bit_length())
        key = f'{case["source"]}-{case["kind"]}-{bucket}'
        group = groups.setdefault(key, {'kind': case['kind'], 'source': case['source'], 'messages': 0,
            'sizes': Counter(), 'wire_sizes': Counter(), 'frames': Counter(), 'tags': Counter(), 'unique': set()})
        group['messages'] += 1
        group['unique'].add(hashlib.sha256(data).digest())
        group['sizes'][size] += 1
        group['wire_sizes'][len(data)] += 1
        for frame in frames:
            group['frames'][(frame['kind'], frame['size'])] += 1
            group['tags'].update(frame['tags'])
    return groups


def serialize(groups):
    result = []
    for name, group in sorted(groups.items()):
        row = {'name': name, 'kind': group['kind'], 'source': group['source'], 'messages': group['messages'],
               'distinct_messages': len(group['unique'])}
        for field in ('sizes', 'wire_sizes', 'frames', 'tags'):
            row[field] = [[*(key if isinstance(key, tuple) else (key,)), count]
                          for key, count in sorted(group[field].items())]
        result.append(row)
    return {'format': 1, 'description': 'Aggregate counts only: no bytes, tag sequence, roots, signatures or content-derived seeds.',
            'groups': result}


def capture(directory, output):
    output.mkdir(parents=True, exist_ok=True)
    protocols = {'Status': 'status', 'Ping': 'ping', 'MetaDataV4': 'metadata', 'BlocksByRange': 'block', 'EnvelopesByRange': 'envelope', 'ColumnsByRange': 'column'}
    cases, counts = [], Counter()
    for path in sorted(directory.glob('*.wire')):
        protocol = path.name.split('-')[0]
        if protocol not in protocols:
            continue
        kind, pos, data = protocols[protocol], 0, path.read_bytes()
        if not data:
            counts[kind + '-empty-response'] += 1
        while pos < len(data):
            if data[pos] != 0:
                counts[kind + '-peer-error'] += 1
                break
            end, size, _, _ = wire.message(data, kind, pos, materialize=True)
            name = f'izar-{kind}-{len(cases):04}'
            (output / (name + '.wire')).write_bytes(data[pos:end])
            cases.append({'name': name, 'kind': kind, 'wire': name + '.wire', 'source': 'izar',
                          'capture': path.name, 'size': size})
            counts[kind] += 1
            pos = end
    (output / 'manifest.json').write_text(json.dumps(cases, indent=2) + '\n')
    (output / 'capture-counts.json').write_text(json.dumps(counts, indent=2) + '\n')
    print(json.dumps(counts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['capture', 'profile'])
    parser.add_argument('input', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if args.mode == 'capture':
        capture(args.input, args.output)
    else:
        args.output.write_text(json.dumps(serialize(inspect(args.input)), indent=2) + '\n')


if __name__ == '__main__':
    main()
