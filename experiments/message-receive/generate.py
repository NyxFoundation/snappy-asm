#!/usr/bin/env python3
"""Generate independent wire content from aggregate histograms, not captured bytes."""
import argparse
import json
from pathlib import Path
import random
import struct
import wire


def pick(rng, histogram):
    return rng.choices(histogram, weights=[row[-1] for row in histogram], k=1)[0][:-1]


def literal(rng, length):
    if length <= 60:
        header = bytes([(length - 1) << 2])
    else:
        width = ((length - 1).bit_length() + 7) // 8
        header = bytes([(59 + width) << 2]) + (length - 1).to_bytes(width, 'little')
    payload = rng.randbytes(length)
    return header + payload, payload


def raw(rng, size, histogram):
    output, encoded = bytearray(), bytearray(wire.encode_varint(size))
    literals = [row for row in histogram if row[0] == 0]
    assert literals
    while len(output) < size:
        kind, length, bucket = pick(rng, histogram if output else literals)
        length = min(length, size - len(output))
        if kind == 0:
            token, data = literal(rng, length)
            encoded.extend(token)
            output.extend(data)
            continue
        high = bucket if bucket < 8 else 2 * bucket - 1
        offset = min(rng.randint(bucket, high), len(output), 2047 if kind == 1 else 0xffffffff)
        assert offset > 0
        if kind == 1 and length < 4:
            kind = 2
        if kind == 1:
            encoded.extend(bytes([1 | ((length - 4) << 2) | ((offset >> 8) << 5), offset & 255]))
        else:
            encoded.append(kind | ((length - 1) << 2))
            encoded.extend(offset.to_bytes(2 if kind == 2 else 4, 'little'))
        pattern = output[-offset:]
        output.extend((pattern * ((length + offset - 1) // offset))[:length])
    return bytes(encoded), bytes(output)


def message(rng, group):
    size, = pick(rng, group['sizes'])
    result = bytearray([0] if group['kind'] in wire.SINGLE else [0, 0, 0, 0, 0])
    result.extend(wire.encode_varint(size))
    result.extend(b'\xff\x06\0\0sNaPpY')
    remaining = size
    while remaining:
        kind, count = pick(rng, group['frames'])
        count = min(count, remaining)
        assert count > 0
        if kind == 0:
            encoded, output = raw(rng, count, group['tags'])
        else:
            encoded = output = rng.randbytes(count)
        body = struct.pack('<I', wire.masked_crc(output)) + encoded
        assert len(body) <= 76490
        result.extend(bytes([kind]) + len(body).to_bytes(3, 'little') + body)
        remaining -= count
    wire.message(result, group['kind'], materialize=True)
    return bytes(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile', type=Path)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--messages', type=int, default=64)
    args = parser.parse_args()
    data = json.loads(args.profile.read_text())
    assert data['format'] == 1
    args.directory.mkdir(parents=True, exist_ok=True)
    cases = []
    rng = random.Random(0x52454345495645)
    for index, group in enumerate(data['groups']):
        # A pool of 64 of the largest fixtures would take a runner's whole time limit.
        mean = sum(size * count for size, count in group['sizes']) / sum(count for _, count in group['sizes'])
        for sample in range(min(args.messages, max(8, int(64 * 1024 * 1024 / mean)))):
            name = f'synthetic-{index}-{sample}'
            (args.directory / (name + '.wire')).write_bytes(message(rng, group))
            cases.append({'name': name, 'kind': group['kind'], 'wire': name + '.wire',
                          'source': 'synthetic-' + group['source'], 'profile_group': group['name']})
    (args.directory / 'manifest.json').write_text(json.dumps(cases, indent=2) + '\n')
    print(f'Generated {len(cases)} independent messages from {len(data["groups"])} statistical groups')


if __name__ == '__main__':
    main()
