#!/usr/bin/env python3
"""Compare aggregate real and generated distributions without exporting bytes."""
import argparse
import json
from pathlib import Path


def distribution(histogram):
    count = sum(row[-1] for row in histogram)
    return {tuple(row[:-1]): row[-1] / count for row in histogram} if count else {}


def tv(a, b):
    a, b = distribution(a), distribution(b)
    return sum(abs(a.get(k, 0) - b.get(k, 0)) for k in a.keys() | b.keys()) / 2


def mean(histogram):
    return sum(row[0] * row[-1] for row in histogram) / sum(row[-1] for row in histogram)


def compare(original, generated):
    outputs = {row['name'].removeprefix('synthetic-'): row for row in generated['groups']}
    result = []
    for row in original['groups']:
        other = outputs[row['name']]
        real_ratio = mean(row['wire_sizes']) / mean(row['sizes'])
        generated_ratio = mean(other['wire_sizes']) / mean(other['sizes'])
        result.append({'group': row['name'], 'real_messages': row['messages'],
            'real_distinct': row['distinct_messages'], 'generated_messages': other['messages'],
            'real_wire_per_output': real_ratio, 'generated_wire_per_output': generated_ratio,
            'relative_compressed_size_error': generated_ratio / real_ratio - 1,
            'tag_joint_total_variation': tv(row['tags'], other['tags']),
            'frame_joint_total_variation': tv(row['frames'], other['frames'])})
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('real', type=Path)
    parser.add_argument('generated', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    result = compare(json.loads(args.real.read_text()), json.loads(args.generated.read_text()))
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    for row in result:
        print(row['group'], 'wire error', round(row['relative_compressed_size_error'], 4),
              'tag TV', round(row['tag_joint_total_variation'], 4))
