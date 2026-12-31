#!/usr/bin/env python3
"""Guard both ends of real input/output spans for unproved decoder candidates."""
import argparse
import ctypes as C
from pathlib import Path

PAGE = 4096
LIBC = C.CDLL(None, use_errno=True)
LIBC.mmap.restype = C.c_void_p
LIBC.mmap.argtypes = [C.c_void_p, C.c_size_t, C.c_int, C.c_int, C.c_int, C.c_size_t]
LIBC.mprotect.argtypes = [C.c_void_p, C.c_size_t, C.c_int]
LIBC.munmap.argtypes = [C.c_void_p, C.c_size_t]


class Span:
    def __init__(self, data, at_end):
        self.base = LIBC.mmap(None, PAGE * 3, 0, 0x22, -1, 0)
        assert self.base != C.c_void_p(-1).value
        assert LIBC.mprotect(self.base + PAGE, PAGE, 3) == 0
        self.address = self.base + (PAGE * 2 - len(data) if at_end else PAGE)
        C.memmove(self.address, data, len(data))

    def close(self):
        assert LIBC.munmap(self.base, PAGE * 3) == 0


def varint(value):
    result = bytearray()
    while value >= 128:
        result.append((value & 127) | 128)
        value >>= 7
    result.append(value)
    return bytes(result)


def cases():
    for size in range(128):
        tag = bytes([(size - 1) << 2]) if 0 < size <= 60 else bytes([240, max(0, size - 1)])
        encoded = varint(size) + (tag + bytes(range(size)) if size else b'')
        yield encoded, size
        for cut in range(min(len(encoded), 8)):
            yield encoded[:cut], size
    for offset in range(1, 33):
        for length in range(1, 65):
            encoded = varint(offset + length) + bytes([(offset - 1) << 2]) + bytes(range(offset))
            encoded += bytes([((length - 1) << 2) | 2, offset, 0])
            yield encoded, offset + length


def run(library):
    entries = ['nyx_snappy_v1_decompress_block'] + ['prototype_' + name for name in
               ('strict', 'wild', 'table', 'fast', 'fast_table', 'rep', 'period', 'vector',
               'merged16', 'merged32', 'merged64', 'shuffled16', 'shuffled32', 'shuffled64')]
    calls = [getattr(library, name) for name in entries]
    for call in calls:
        call.argtypes, call.restype = [C.POINTER(C.c_uint64)], C.c_uint64
    count = 0
    for encoded, capacity in cases():
        for at_end in (False, True):
            input_span, output = Span(encoded, at_end), Span(bytes(capacity), at_end)
            assert LIBC.mprotect(input_span.base + PAGE, PAGE, 1) == 0
            for call in calls:
                context = (C.c_uint64 * 32)()
                context[10:14] = [input_span.address, len(encoded), output.address, capacity]
                call(context)
                assert list(context[:10]) == [0] * 10 and list(context[14:]) == [0] * 18
                assert context[13] == capacity
                count += 1
            input_span.close()
            output.close()
    print(f'{count} calls with input/output placed against inaccessible pages passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('library', type=Path)
    run(C.CDLL(str(parser.parse_args().library.resolve())))
