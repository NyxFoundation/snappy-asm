#!/usr/bin/env python3
"""Test the released ELF assembly against Lean, snap, memory bounds and SysV."""

import argparse
import ctypes
from pathlib import Path
import random
import resource
import subprocess
import tempfile

from crc_vectors import KNOWN, masked

ROOT = Path(__file__).resolve().parents[2]
ASM = ROOT / "asm/x86-64/generated"
TEST = ROOT / "tests/x86-64"


def compile_native(cc, assembly, output, shared=False):
    flags = ["-shared", "-fPIC"] if shared else []
    sources = [] if shared else [str(TEST / "native.c")]
    subprocess.run([cc, "-O2", "-Wall", "-Wextra", "-Werror", *flags,
                    "-I", str(ROOT / "include"), *sources, str(TEST / "abi.s"),
                    *map(str, assembly), "-o", str(output)], check=True)


def corpus():
    rng = random.Random(0x534E41505059)
    values = [*(data for data, _ in KNOWN), *(bytes([x]) for x in range(256))]
    lengths = [2, 3, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128, 255, 256,
               1023, 1024, 4095, 4096, 32768, 65535, 65536]
    for length in lengths:
        values.extend([b"\0" * length, b"\xff" * length,
                       bytes(i & 255 for i in range(length)), rng.randbytes(length)])
    values.extend(rng.randbytes(rng.randrange(1, 2049)) for _ in range(1000))
    return values


def oracle(executable, values):
    payload = "".join(" ".join(map(str, data)) + "\n" for data in values)
    result = subprocess.run([str(executable)], input=payload, capture_output=True,
                            text=True, check=True, timeout=180)
    numbers = list(map(int, result.stdout.splitlines()))
    assert len(numbers) == len(values), result.stderr
    return numbers


def fold(lib, call, ctx_type, storage, data, expected):
    """Both folding entries agree with the specification; the copy stays inside its output."""
    for entry in (lib.nyx_snappy_v1_masked_crc32c_clmul, lib.nyx_snappy_v1_copy_crc32c_clmul):
        copies = entry == lib.nyx_snappy_v1_copy_crc32c_clmul
        output = ctypes.create_string_buffer(b"\x3c" * (len(data) + 2))
        ctx = ctx_type(*(0x7654321012345678 ^ i for i in range(32)))
        ctx[10], ctx[11] = ctypes.addressof(storage) + 1, len(data)
        if copies:
            ctx[12] = ctypes.addressof(output) + 1
        before = list(ctx)
        assert call(ctx, entry) == 0
        assert list(ctx)[10:13] == [0, expected, len(data)]
        assert all(ctx[i] == before[i] for i in range(32) if i not in (10, 11, 12))
        assert storage.raw == b"\x55" + data + b"\xaa\x00"
        written = data if copies else b"\x3c" * len(data)
        assert output.raw == b"\x3c" + written + b"\x3c\x00"


def differential(library):
    values = corpus()
    lean = oracle(ROOT / ".lake/build/bin/oracle", values)
    snap = oracle(ROOT / "tests/oracle/target/release/snappy-reference-oracle", values[1:])
    assert lean[:len(KNOWN)] == [masked(raw) for _, raw in KNOWN], "known CRC-32C answers"
    assert lean[1:] == snap, "Lean specification disagrees with snap 1.1.2 CRCs"
    lib = ctypes.CDLL(str(library))
    ctx_type = ctypes.c_uint64 * 32
    call = lib.nyx_snappy_test_abi
    call.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_void_p]
    call.restype = ctypes.c_uint64
    for data, expected in zip(values, lean):
        storage = ctypes.create_string_buffer(b"\x55" + data + b"\xaa")
        ctx = ctx_type(*(0x7654321012345678 ^ i for i in range(32)))
        ctx[10], ctx[11] = ctypes.addressof(storage) + 1, len(data)
        before = list(ctx)
        assert call(ctx, lib.nyx_snappy_v1_masked_crc32c) == 0
        assert list(ctx)[10:13] == [0, expected, len(data)]
        assert all(ctx[i] == before[i] for i in range(32) if i not in (10, 11, 12))
        assert storage.raw == b"\x55" + data + b"\xaa\x00"
        fold(lib, call, ctx_type, storage, data, expected)
    print(f"CRC differential: {len(values)} Lean/native cases for three entries, {len(snap)} snap cases")


def mutations(cc, original, temporary):
    changes = [
        ("read-u24", "2(%rsi)", "3(%rsi)", "read-overrun"),
        ("write-u24", "$16777216", "$16777217", "overflow-accepted"),
        ("write-u24", "movb %al, 2(%rdx)", "movb %al, 3(%rdx)", "write-overrun"),
        ("masked-crc32c", "xorl 15360(%r8,%rcx,4)", "xorl 14336(%r8,%rcx,4)", "slice-index"),
        ("masked-crc32c", "$2726488792", "$2726488793", "mask"),
        ("masked-crc32c", ".Lsnappy_crc_finish:\n", ".Lsnappy_crc_finish:\nmovzbq (%rsi), %rax\n", "crc-overrun"),
        ("masked-crc32c-clmul", "$7311508529481777152", "$7311508533776744448", "fold-constant"),
        ("masked-crc32c-clmul", "$4394350321", "$4394350323", "barrett-constant", 3),
        ("masked-crc32c-clmul", "pclmulqdq $16", "pclmulqdq $0", "barrett-quadword", 3),
        ("masked-crc32c-clmul", "jb .Lsnappy_fold_short", "nop", "fold-overrun"),
        ("masked-crc32c-clmul", "cmpq $16, %r11\njb .Lsnappy_fold_reduce",
         "cmpq $15, %r11\njb .Lsnappy_fold_reduce", "single-overrun"),
        ("masked-crc32c-clmul", "jmp .Lsnappy_fold_single\n.Lsnappy_fold_short", ".Lsnappy_fold_short", "lanes-lost"),
        ("masked-crc32c-clmul", "cmpq $8, %r11", "cmpq $7, %r11", "word-overrun"),
        ("masked-crc32c-clmul", "cmpq $8, 88(%rdi)", "cmpq $7, 88(%rdi)", "part-before-input"),
        ("masked-crc32c-clmul", "shlq $8, %r9", "shlq $7, %r9", "part-byte"),
        ("masked-crc32c-clmul", "negq %rcx", "nop", "part-shift"),
        ("masked-crc32c-clmul", "xorq %r8, %r10", "nop", "part-register"),
        ("copy-crc32c-clmul", "movq %rax, (%rdx)", "movq %rax, 1(%rdx)", "copy-word"),
        ("copy-crc32c-clmul", "movq %r9, -8(%rdx)", "movq %r9, -7(%rdx)", "copy-overrun"),
        ("copy-crc32c-clmul", "movq %r9, -8(%rdx)", "nop", "copy-end-lost"),
        ("copy-crc32c-clmul", "movb %al, (%rdx)", "movb %al, 1(%rdx)", "copy-byte-overrun"),
        ("copy-crc32c-clmul", ".Lsnappy_copy_finish:\n", ".Lsnappy_copy_finish:\nmovq $0, %rbx\n", "copy-callee-clobber"),
        ("read-u24", "ret", "movq $0, 8(%rdi)\nret", "context-clobber"),
        ("read-u24", "ret", "movq $0, %rbx\nret", "callee-clobber"),
    ]
    for name, old, new, label, *count in changes:
        source = ASM / f"{name}.s"
        text = source.read_text()
        assert text.count(old) == (count or [1])[0], (label, old)
        changed = temporary / f"{label}.s"
        changed.write_text(text.replace(old, new))
        assembly = [changed if path == source else path for path in original]
        binary = temporary / label
        compile_native(cc, assembly, binary)
        result = subprocess.run([str(binary), "quick"], capture_output=True, timeout=30)
        assert result.returncode != 0, f"surviving mutation: {label}"
        assert result.returncode in (-6, -11), (label, result.returncode, result.stderr)
    print(f"Native negative controls rejected: {len(changes)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", choices=["gcc", "clang"], required=True)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    names = subprocess.check_output([str(ROOT / ".lake/build/bin/emit"), "--list"], text=True).splitlines()
    assembly = [ASM / f"{name}.s" for name in names]
    assert set(assembly) == set(ASM.glob("*.s")), "source/release inventory mismatch"
    with tempfile.TemporaryDirectory(prefix="snappy-native-") as directory:
        temporary = Path(directory)
        binary, library = temporary / "native", temporary / "native.so"
        compile_native(args.cc, assembly, binary)
        compile_native(args.cc, assembly, library, shared=True)
        subprocess.run([str(binary)], check=True, timeout=180)
        differential(library)
        mutations(args.cc, assembly, temporary)


if __name__ == "__main__":
    main()
