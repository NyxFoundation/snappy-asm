#!/usr/bin/env python3
"""Bounded local wire inspection; no captured bytes are exported by profiles."""
from collections import Counter
import struct

CAP = 10 * 1024 * 1024
# Protocols answered by one chunk without context bytes, and their payload caps.
SINGLE = {'status': 92, 'ping': 8, 'metadata': 24}


def varint(data, start=0, width=10):
    value = 0
    for index in range(width):
        assert start + index < len(data), 'truncated varint'
        byte = data[start + index]
        assert index != width - 1 or byte <= (1 if width == 10 else 15), 'overflow'
        value |= (byte & 127) << (index * 7)
        if byte < 128:
            return value, start + index + 1
    raise ValueError('overlong varint')


def encode_varint(value):
    result = bytearray()
    while value >= 128:
        result.append((value & 127) | 128)
        value >>= 7
    result.append(value)
    return bytes(result)


def offset_bucket(offset):
    return offset if offset < 8 else 1 << (offset.bit_length() - 1)


def block(data, materialize=False):
    declared, pos = varint(data, width=5)
    assert declared <= 65536
    output, produced, histogram = bytearray(), 0, Counter()
    while pos < len(data):
        tag, pos = data[pos], pos + 1
        kind = tag & 3
        length, offset = 1 + (tag >> 2), 0
        if kind == 0:
            if length >= 61:
                width = length - 60
                assert pos + width <= len(data)
                length = 1 + int.from_bytes(data[pos:pos + width], 'little')
                pos += width
            assert pos + length <= len(data)
            if materialize:
                output.extend(data[pos:pos + length])
            pos += length
        else:
            width = {1: 1, 2: 2, 3: 4}[kind]
            assert pos + width <= len(data)
            offset = int.from_bytes(data[pos:pos + width], 'little')
            pos += width
            if kind == 1:
                offset |= (tag & 224) << 3
                length = 4 + ((tag >> 2) & 7)
            assert 0 < offset <= produced
            if materialize:
                pattern = output[-offset:]
                output.extend((pattern * ((length + offset - 1) // offset))[:length])
        produced += length
        assert produced <= declared
        histogram[(kind, length, offset_bucket(offset))] += 1
    assert produced == declared
    return declared, histogram, bytes(output)


def message(data, kind, start=0, materialize=False):
    context = 0 if kind in SINGLE else 4
    assert start + 1 + context <= len(data) and data[start] == 0
    declared, pos = varint(data, start + 1 + context)
    assert declared <= SINGLE.get(kind, CAP)
    framed_start = pos
    produced, first, frames, output = 0, True, [], bytearray()
    while first or produced < declared:
        assert pos + 4 <= len(data)
        frame_kind = data[pos]
        size = int.from_bytes(data[pos + 1:pos + 4], 'little')
        assert size <= 76490 and pos + 4 + size <= len(data)
        pos += 4
        body = data[pos:pos + size]
        pos += size
        assert pos - framed_start <= declared + declared // 6 + 1024
        if first:
            assert frame_kind == 255
        first = False
        if frame_kind == 255:
            assert body == b'sNaPpY'
            continue
        if frame_kind >= 128:
            continue
        assert frame_kind <= 1 and len(body) >= 4
        if frame_kind == 0:
            count, histogram, expanded = block(body[4:], materialize)
        else:
            count, histogram, expanded = len(body) - 4, Counter(), body[4:]
        assert count <= 65536
        if materialize:
            assert masked_crc(expanded) == struct.unpack('<I', body[:4])[0]
            output.extend(expanded)
        frames.append({'kind': frame_kind, 'size': count, 'wire_size': size + 4, 'tags': histogram})
        produced += count
        assert produced <= declared
    return pos, declared, frames, bytes(output)


def crc_byte(value):
    for _ in range(8):
        value = (value >> 1) ^ (0x82f63b78 if value & 1 else 0)
    return value


CRC_TABLE = tuple(crc_byte(i) for i in range(256))


def masked_crc(data):
    state = 0xffffffff
    for value in data:
        state = CRC_TABLE[(state ^ value) & 255] ^ (state >> 8)
    result = state ^ 0xffffffff
    return (((result >> 15) | (result << 17)) + 0xa282ead8) & 0xffffffff
