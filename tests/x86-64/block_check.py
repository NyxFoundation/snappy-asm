#!/usr/bin/env python3
"""Compare the released raw decoder with Lean, snap, Google and a completed-tag model."""

import argparse
import ctypes
from pathlib import Path
import random
import resource
import subprocess
import tempfile

from block_cases import cases, varint
from block_model import reference, header
from block_fixtures import samples as fixture_samples

ROOT = Path(__file__).resolve().parents[2]
TEST = ROOT / "tests/x86-64"
ASM = ROOT / "asm/x86-64/generated"
CONTEXT = ctypes.c_uint64 * 32


def compile_native(cc, assembly, output, shared=False):
    flags = ["-shared", "-fPIC"] if shared else []
    sources = [] if shared else [str(TEST / "block_native.c")]
    subprocess.run([cc, "-O2", "-Wall", "-Wextra", "-Werror", *flags,
                    "-I", str(ROOT / "include"), *sources, str(TEST / "abi.s"),
                    *map(str, assembly), "-o", str(output)], check=True)


def check(lib, data, cap):
    expected, output, consumed = reference(data, cap)
    source = ctypes.create_string_buffer(b"\x55" + data + b"INPUT-GUARD")
    dest = ctypes.create_string_buffer(b"\x66" + bytes([0xaa]) * cap + b"OUTPUT-GUARD")
    words = [0x100000000 + i for i in range(32)]
    words[10:14] = [ctypes.addressof(source) + 1, len(data), ctypes.addressof(dest) + 1, cap]
    ctx = CONTEXT(*words)
    status = lib.nyx_snappy_test_abi(ctx, lib.nyx_snappy_v1_decompress_block)
    assert (status, ctx[10], ctx[11], ctx[12]) == (expected, expected, len(output), consumed), (data.hex(), cap)
    expected_header = header(data)
    # A rejected body leaves the bytes between its completed tags and the declared length open.
    written = expected_header[1] if expected != 2 and expected_header[0] == 0 else 0
    assert dest.raw[:1 + len(output)] == b"\x66" + output
    assert expected != 0 or written == len(output)
    assert dest.raw[1 + written:] == bytes([0xaa]) * (cap - written) + b"OUTPUT-GUARD\0"
    assert source.raw == b"\x55" + data + b"INPUT-GUARD\0"
    assert all(ctx[i] == words[i] for i in range(32) if i not in (10, 11, 12))
    ctx = CONTEXT(*words)
    assert lib.nyx_snappy_test_abi(ctx, lib.nyx_snappy_v1_block_length) == expected_header[0]
    assert tuple(ctx[10:13]) == expected_header
    assert all(ctx[i] == words[i] for i in range(32) if i not in (10, 11, 12))
    assert source.raw == b"\x55" + data + b"INPUT-GUARD\0"


def mixed(rng):
    """A valid block of many tags, so that most of them are far from both ends."""
    body, size = bytearray(), 0
    for _ in range(rng.randrange(8, 120)):
        kind = rng.randrange(6) if size else 0
        if kind < 3:
            count = rng.randrange(1, (61, 257, 700)[kind])
            head = [((count - 1) << 2)] if kind == 0 else [236 + 4 * kind, *(count - 1).to_bytes(kind, "little")]
            body += bytes(head) + rng.randbytes(count)
        else:
            offset = min(size, rng.choice([1, rng.randrange(1, 20), rng.randrange(1, 2048)]))
            count = rng.randrange(4, 12) if kind == 3 else rng.randrange(1, 65)
            body += (bytes([1 | (count - 4) << 2 | (offset >> 8) << 5, offset & 255]) if kind == 3 else
                     bytes([(count - 1) << 2 | (kind - 2)]) + offset.to_bytes(2 * (kind - 3), "little"))
        size += count
    return varint(size) + bytes(body), size


def corpus():
    samples = [(data, cap) for _, cap, data in cases]
    for offset in range(1, 130):
        prefix = bytes(i % 251 for i in range(offset))
        literal = bytes([(offset - 1) << 2]) if offset <= 60 else bytes([240, offset - 1])
        for count in range(1, 65):
            for kind, width in [(2, 2), (3, 4)]:
                data = varint(offset + count) + literal + prefix + bytes([((count - 1) << 2) | kind])
                data += offset.to_bytes(width, "little")
                samples.extend([(data, offset + count + 7), (data + b"\x00", offset + count + 7)])
    rng = random.Random(0x534e41505059)
    samples.extend((rng.randbytes(rng.randrange(0, 100)), 256) for _ in range(20000))
    for _ in range(20000):
        _, cap, data = rng.choice(cases[:-1])
        changed = bytearray(data)
        if changed:
            changed[rng.randrange(len(changed))] = rng.randrange(256)
        samples.append((bytes(changed), min(cap, 256)))
    for _ in range(3000):
        data, size = mixed(rng)
        changed = bytearray(data)
        changed[rng.randrange(len(changed))] = rng.randrange(256)
        samples += [(data, size), (data, size + rng.randrange(1, 9)), (bytes(changed), size + 8),
                    (data[:rng.randrange(len(data))], size)]
    return samples


def lean_differential(samples):
    selected = [item for item in samples[::31] if len(item[0]) < 4096]
    selected += [(data, cap) for _, cap, data in cases if len(data) < 256]
    payload = "".join(" ".join(map(str, [cap, *data])) + "\n" for data, cap in selected)
    process = subprocess.run([str(ROOT / ".lake/build/bin/oracle"), "--block"], input=payload,
                             capture_output=True, text=True, check=True, timeout=180)
    lines = process.stdout.splitlines()
    assert len(lines) == len(selected)
    for (data, cap), line in zip(selected, lines):
        status, size, consumed, *out = map(int, line.split())
        expected = reference(data, cap)
        assert (status, bytes(out), consumed) == expected, (data.hex(), cap, line)
        assert size == len(out)
    print(f"Lean/model differential: {len(selected)} exact rejection-prefix and success results")
    payload = "".join(" ".join(map(str, data)) + "\n" for data, _ in selected)
    process = subprocess.run([str(ROOT / ".lake/build/bin/oracle"), "--length"], input=payload,
                             capture_output=True, text=True, check=True, timeout=180)
    lengths = [tuple(map(int, line.split())) for line in process.stdout.splitlines()]
    assert lengths == [header(data) for data, _ in selected]
    print(f"Lean/model length query: {len(selected)} exact value/header-consumption results")


def snap_differential(samples):
    payload = "".join(" ".join(map(str, [cap, *data])) + "\n" for data, cap in samples)
    process = subprocess.run([str(ROOT / "tests/oracle/target/release/snappy-reference-oracle"), "--block"],
                             input=payload, capture_output=True, text=True, check=True, timeout=180)
    lines = process.stdout.splitlines()
    assert len(lines) == len(samples)
    for (data, cap), line in zip(samples, lines):
        header_ok, length, success, *out = map(int, line.split())
        ours_header = header(data)
        # snap's length query treats empty input as zero; the agreed API rejects it.
        assert (header_ok, length) == ((1, 0) if not data else (int(ours_header[0] == 0), ours_header[1]))
        expected, output, _ = reference(data, cap)
        assert bool(success) == (expected == 0), (data.hex(), cap, line)
        if success:
            assert bytes(out) == output
    print(f"snap 1.1.2 differential: {len(samples)} acceptance/decoded-output cases")


def google_differential(path, samples):
    lib = ctypes.CDLL(str(path))
    lib.snappy_uncompressed_length.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.POINTER(ctypes.c_size_t)]
    lib.snappy_uncompress.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p,
                                     ctypes.POINTER(ctypes.c_size_t)]
    for data, cap in samples:
        length = ctypes.c_size_t()
        result = lib.snappy_uncompressed_length(data, len(data), ctypes.byref(length))
        expected_header = header(data)
        assert (result == 0) == (expected_header[0] == 0), data.hex()
        if result == 0:
            assert length.value == expected_header[1]
        destination = ctypes.create_string_buffer(cap)
        size = ctypes.c_size_t(cap)
        result = lib.snappy_uncompress(data, len(data), destination, ctypes.byref(size))
        expected, output, _ = reference(data, cap)
        assert (result == 0) == (expected == 0), (data.hex(), cap)
        if result == 0:
            assert destination.raw[:size.value] == output
    print(f"google/snappy differential: {len(samples)} acceptance/decoded-output cases")


def mutations(cc, assembly, directory):
    changes = [
        ("block-length", "$15", "$16", "header-overflow"),
        ("decompress-block", "movdqu %xmm0, (%r8)", "movdqu %xmm0, 1(%r8)", "vector-overrun"),
        ("decompress-block", "movq %rax, (%r8)", "movq %rax, 1(%r8)", "copy-overrun"),
        ("decompress-block", ".Lsnappy_block_malformed:\n", ".Lsnappy_block_malformed:\nmovb $0, (%r8,%r10)\n", "rejection-overrun"),
        ("decompress-block", "cmpq $80, %rax", "cmpq $1, %rax", "fast-input-guard"),
        ("decompress-block", "cmpq $80, %r10", "cmpq $1, %r10", "fast-output-guard"),
        ("decompress-block", "cmpq $80, %rax", "cmpq $63, %rax", "fast-input-guard-by-one"),
        ("decompress-block", "cmpq $80, %r10", "cmpq $63, %r10", "fast-output-guard-by-one"),
        ("decompress-block", "cmpq $288, %rax", "cmpq $257, %rax", "long-input-guard-by-one"),
        ("decompress-block", "cmpq $288, %r10", "cmpq $255, %r10", "long-output-guard-by-one"),
        ("decompress-block", "cmpq $288, %rax", "cmpq $80, %rax", "long-input-guard"),
        ("decompress-block", "cmpq $288, %r10", "cmpq $80, %r10", "long-output-guard"),
        ("decompress-block", "cmpq $16, %rcx", "cmpq $15, %rcx", "short-offset"),
        ("decompress-block", "cmpq $33, %r11", "cmpq $34, %r11", "half-run"),
        ("decompress-block", "cmpq $129, %r11", "cmpq $130, %r11", "half-literal"),
        ("decompress-block", "movq %xmm5, %r15", "movq %xmm4, %r15", "parked-register"),
        ("decompress-block", ".byte 16, 0, 1, 0", ".byte 16, 0, 2, 0", "tag-table"),
        ("decompress-block", "\nret\n", "\nmovq $0, %rbx\nret\n", "block-callee-clobber"),
        ("decompress-block", "\nret\n", "\nmovq $0, 8(%rdi)\nret\n", "block-context-clobber"),
    ]
    for entry, old, new, label in changes:
        source = ASM / f"{entry}.s"
        text = source.read_text()
        assert old in text, (label, old)
        changed = directory / f"{label}.s"
        changed.write_text(text.replace(old, new, 1))
        files = [changed if path == source else path for path in assembly]
        binary = directory / label
        compile_native(cc, files, binary)
        result = subprocess.run([str(binary)], capture_output=True, timeout=30)
        assert result.returncode in (-6, -11), (label, result.returncode, result.stderr)
    print(f"Block native negative controls rejected: {len(changes)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", choices=["gcc", "clang"], required=True)
    parser.add_argument("--google-library", type=Path, required=True)
    parser.add_argument("--google-source", type=Path, required=True)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    names = subprocess.check_output([str(ROOT / ".lake/build/bin/emit"), "--list"], text=True).splitlines()
    assembly = [ASM / f"{name}.s" for name in names]
    with tempfile.TemporaryDirectory(prefix="snappy-block-") as directory:
        directory = Path(directory)
        binary, library = directory / "native", directory / "native.so"
        compile_native(args.cc, assembly, binary)
        compile_native(args.cc, assembly, library, shared=True)
        subprocess.run([str(binary)], check=True, timeout=180)
        lib = ctypes.CDLL(str(library))
        lib.nyx_snappy_test_abi.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_void_p]
        lib.nyx_snappy_test_abi.restype = ctypes.c_uint64
        samples = corpus()
        upstream = fixture_samples(args.google_library, args.google_source)
        samples.extend(upstream)
        print(f"Pinned Google testdata: {len(upstream)} valid/capacity/malformed regressions")
        for data, cap in samples:
            check(lib, data, cap)
        print(f"Block native: {len(samples)} completed-tag, untouched-rest, context, input and canary cases for both entries")
        lean_differential(samples)
        snap_differential(samples)
        google_differential(args.google_library, samples)
        mutations(args.cc, assembly, directory)


if __name__ == "__main__":
    main()
