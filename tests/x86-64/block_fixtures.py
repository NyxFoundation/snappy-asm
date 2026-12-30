"""Pinned upstream testdata and malformed-file regressions, never runtime code."""

import ctypes
from pathlib import Path
import subprocess

from build_google import COMMIT
from block_model import reference, header

DATA = ("alice29.txt", "asyoulik.txt", "lcet10.txt", "plrabn12.txt", "urls.10K", "kppkn.gtb",
        "html_x_4", "geo.protodata", "paper-100k.pdf", "fireworks.jpeg", "html")
BAD = ("baddata1.snappy", "baddata2.snappy", "baddata3.snappy")


def verify_source(source):
    source = Path(source).resolve()
    assert subprocess.check_output(["git", "-C", str(source), "rev-parse", "HEAD"], text=True).strip() == COMMIT
    for name in (*DATA, *BAD):
        expected = subprocess.check_output(["git", "-C", str(source), "show", f"{COMMIT}:testdata/{name}"])
        assert (source / "testdata" / name).read_bytes() == expected, f"modified upstream fixture: {name}"
    return source / "testdata"


def samples(library, source):
    directory = verify_source(source)
    lib = ctypes.CDLL(str(library))
    lib.snappy_max_compressed_length.argtypes = [ctypes.c_size_t]
    lib.snappy_max_compressed_length.restype = ctypes.c_size_t
    lib.snappy_compress.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p,
                                   ctypes.POINTER(ctypes.c_size_t)]
    result = []
    for name in DATA:
        data = (directory / name).read_bytes()
        for start in range(0, len(data), 65536):
            chunk = data[start:start + 65536]
            size = ctypes.c_size_t(lib.snappy_max_compressed_length(len(chunk)))
            encoded = ctypes.create_string_buffer(size.value)
            assert lib.snappy_compress(chunk, len(chunk), encoded, ctypes.byref(size)) == 0
            encoded = encoded.raw[:size.value]
            assert reference(encoded, len(chunk)) == (0, chunk, len(encoded))
            result.extend([(encoded, len(chunk)), (encoded, len(chunk) - 1)])
    for name in BAD:
        encoded = (directory / name).read_bytes()
        status, length, _ = header(encoded)
        assert status == 0 and length < 1024 * 1024
        assert reference(encoded, length)[0] == 1, name
        result.append((encoded, length))
    return result
