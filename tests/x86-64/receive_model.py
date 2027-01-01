"""A whole-message reader written from the Snappy framing rules, and streams to try it on."""

import random

import block_model
from crc_vectors import masked

MAGIC = b"\xff\x06\x00\x00sNaPpY"
MAX_BODY, MAX_BLOCK = 76490, 65536


class Short(Exception):
    """The stream ended. `missing` bytes of the unit that was being read are not there."""

    def __init__(self, missing, output):
        super().__init__()
        self.missing, self.output = missing, output


class Malformed(Exception):
    pass


def crc32c(data):
    table = crc32c.table
    value = 0xFFFFFFFF
    for byte in data:
        value = value >> 8 ^ table[(value ^ byte) & 255]
    return value ^ 0xFFFFFFFF


def _entry(value):
    for _ in range(8):
        value = value >> 1 ^ (0x82F63B78 if value & 1 else 0)
    return value


crc32c.table = [_entry(value) for value in range(256)]


def receive(cap, stream):
    """The message at the start of the stream and the number of bytes after it."""
    at, output = 0, b""

    def take(count):
        nonlocal at
        if len(stream) - at < count:
            raise Short(count - (len(stream) - at), output)
        at += count
        return stream[at - count:at]

    declared = 0
    for index in range(10):
        byte = take(1)[0]
        declared += (byte & 127) << 7 * index
        if declared >= 1 << 64 or (index == 9 and byte > 127):
            raise Malformed
        if byte < 128:
            break
    if declared > cap:
        raise Malformed
    budget, first = declared + declared // 6 + 1024, True
    while first or len(output) < declared:
        header = take(4)
        kind, size = header[0], int.from_bytes(header[1:], "little")
        budget -= 4 + size
        known = kind == 255 and size == 6 or kind in (0, 1) and size >= 4 or 128 <= kind < 255
        if budget < 0 or size > MAX_BODY or not known or (first and kind != 255):
            raise Malformed
        first = False
        body = take(size)
        if kind == 255 and body != MAGIC[4:]:
            raise Malformed
        if kind > 1:
            continue
        room = min(MAX_BLOCK, declared - len(output))
        if kind == 0:
            status, data, _ = block_model.reference(body[4:], room)
            if status != 0:
                raise Malformed
        else:
            data = body[4:]
        if len(data) > room or masked(crc32c(data)) != int.from_bytes(body[:4], "little"):
            raise Malformed
        output += bytes(data)
    return output, len(stream) - at


def answer(cap, stream):
    try:
        output, left = receive(cap, stream)
        return f"done {left} " + " ".join(map(str, output))
    except Short as short:
        return f"waiting {short.missing} " + " ".join(map(str, short.output))
    except Malformed:
        return "rejected"


def varint(value, padding=0):
    out = bytearray()
    while value >= 128:
        out.append(value & 127 | 128)
        value >>= 7
    out.append(value)
    if padding:
        out[-1] |= 128
        out += b"\x80" * (padding - 1) + b"\0"
    return bytes(out)


def frame(kind, body):
    return bytes([kind]) + len(body).to_bytes(3, "little") + body


def data_frame(rng, data):
    checksum = masked(crc32c(data)).to_bytes(4, "little")
    if rng.random() < 0.4:
        return frame(1, checksum + data)
    block = bytearray(varint(len(data), rng.choice([0, 0, 0, 1])))
    at = 0
    while at < len(data):
        run = 1
        while run < 64 and at + run < len(data) and at and data[at + run - 1] == data[at - 1]:
            run += 1
        if at and run > 1 and data[at] == data[at - 1]:
            run = min(run, 64)
            while any(data[at + i] != data[at - 1] for i in range(run)):
                run -= 1
            block += bytes([(run - 1) << 2 | 2, 1, 0])
        else:
            run = min(len(data) - at, rng.randrange(1, 61))
            block += bytes([(run - 1) << 2]) + data[at:at + run]
        at += run
    return frame(0, checksum + bytes(block))


def message(rng, data):
    out = bytearray(varint(len(data), rng.choice([0, 0, 0, 1, 2]) if len(data) < 1 << 40 else 0))
    out += MAGIC
    at = 0
    while at < len(data):
        pick = rng.random()
        if pick < 0.1:
            out += frame(rng.randrange(128, 255), rng.randbytes(rng.choice([0, 1, 5, 40])))
        elif pick < 0.15:
            out += MAGIC
        elif pick < 0.2:
            out += data_frame(rng, b"")
        else:
            size = min(len(data) - at, rng.choice([1, 7, 64, 200, 1000]))
            out += data_frame(rng, data[at:at + size])
            at += size
    return bytes(out)


def streams(count, seed=0x52454356):
    """Messages whole, cut, changed, followed by others, and over the cap."""
    rng = random.Random(seed)
    for _ in range(count):
        size = rng.choice([0, 1, 8, 92, 200, 700, 1500])
        data = bytes(rng.choice([rng.randrange(256), 7, 7]) for _ in range(size))
        stream, cap = message(rng, data), rng.choice([size, size + 1, 1 << 20])
        yield cap, stream
        yield cap, stream + rng.randbytes(rng.randrange(1, 9))
        yield cap, stream[:rng.randrange(len(stream))]
        if size:
            yield size - 1, stream
        for _ in range(4):
            changed = bytearray(stream)
            changed[rng.randrange(min(len(changed), rng.choice([12, 30, 2000])))] = rng.randrange(256)
            yield cap, bytes(changed)
    cap = (1 << 63) - 1
    for prefix in (b"\x80" * 10, b"\xff" * 9 + b"\x01", b"\xff" * 9 + b"\x02", b"\xff" * 8 + b"\x7f",
                   b"\x80" * 9 + b"\x00", b"\x80" * 10 + b"\x00", b""):
        yield cap, prefix + MAGIC
