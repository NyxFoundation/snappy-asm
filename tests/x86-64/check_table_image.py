#!/usr/bin/env python3
"""Check every linked table byte, RIP address, permissions and relocations."""

import argparse
import ctypes
from dataclasses import dataclass, field
import os
from pathlib import Path
import re
import resource
import signal
import struct
import subprocess
import tempfile

from crc_vectors import masked

ROOT = Path(__file__).resolve().parents[2]
EMIT = ROOT / ".lake/build/bin/emit"
ASM = ROOT / "asm/x86-64/generated"
DIGITS = b"123456789"


@dataclass(frozen=True)
class Entry:
    """A function whose object carries a table, and a call of it with nine output bytes.

    The input, its size, the output and its capacity are in four words from `at` on."""
    source: Path
    register: str
    input: bytes
    expect: dict
    at: int = 10
    preset: dict = field(default_factory=dict)
    context: str = "nyx_snappy_context"
    words: int = 32


# The declared length, a literal tag and its nine bytes.
BLOCK = bytes([9, 8 << 2]) + DIGITS
SOURCES = {
    "nyx_snappy_v1_masked_crc32c": Entry(
        ASM / "masked-crc32c.s", "%r8", DIGITS, {10: 0, 11: masked(0xE3069283), 12: 9}),
    "nyx_snappy_v1_decompress_block": Entry(
        ASM / "decompress-block.s", "%r15", BLOCK, {10: 0, 11: 9, 12: 11}),
    # The body of the one frame of a message of nine bytes, after its header.
    "nyx_snappy_v1_receive_step": Entry(
        ASM / "receive-step.s", "%r15", masked(0xE3069283).to_bytes(4, "little") + BLOCK, {4: 9},
        at=8, preset={0: 2, 1: 9, 2: 9, 5: 29, 7: 15}, context="nyx_snappy_receive_context", words=44),
}


@dataclass(frozen=True)
class Symbol:
    value: int
    size: int
    section: int


class Elf:
    def __init__(self, path):
        self.path = path
        self.data = path.read_bytes()
        header = struct.unpack_from("<16sHHIQQQIHHHHHH", self.data)
        assert header[0][:6] == b"\x7fELF\x02\x01" and header[2] == 62
        assert header[1] == 3, "expected PIE or shared ELF"
        self.sections = [struct.unpack_from("<IIQQQQIIQQ", self.data, header[6] + i * header[11])
                         for i in range(header[12])]
        self.segments = [struct.unpack_from("<IIQQQQQQ", self.data, header[5] + i * header[9])
                         for i in range(header[10])]

    def symbols(self, section):
        strings = self.sections[section[6]]
        names = self.data[strings[4]:strings[4] + strings[5]]
        assert section[9] == 24
        for at in range(section[4], section[4] + section[5], 24):
            name, _, _, index, value, size = struct.unpack_from("<IBBHQQ", self.data, at)
            end = names.index(b"\0", name)
            yield names[name:end].decode(), Symbol(value, size, index)

    def symbol(self, name):
        """The function or table. The receive step holds other entries too, as labels without a size."""
        matches = [symbol for section in self.sections if section[1] == 2
                   for key, symbol in self.symbols(section) if key == name and symbol.size]
        assert len(matches) == 1, (name, matches)
        return matches[0]

    def after(self, name, function):
        """The symbol `name` that starts where `function` ends; other objects have their own."""
        end = self.symbol(function)
        matches = [symbol for section in self.sections if section[1] == 2
                   for key, symbol in self.symbols(section)
                   if key == name and symbol.value == end.value + end.size]
        assert len(matches) == 1, (name, function, matches)
        return matches[0]

    def offset(self, symbol):
        section = self.sections[symbol.section]
        assert section[3] <= symbol.value and symbol.value + symbol.size <= section[3] + section[5]
        return section[4] + symbol.value - section[3]

    def readonly(self, symbol):
        assert not self.sections[symbol.section][2] & 1, "table section is writable"
        segments = [p for p in self.segments if p[0] == 1 and
                    p[3] <= symbol.value and symbol.value + symbol.size <= p[3] + p[6]]
        assert len(segments) == 1 and segments[0][1] & 4 and not segments[0][1] & 2

    def no_image_relocations(self, function, table):
        for section in self.sections:
            if section[1] == 6:
                for at in range(section[4], section[4] + section[5], 16):
                    tag, value = struct.unpack_from("<qQ", self.data, at)
                    assert tag != 22 and not (tag == 30 and value & 4), "text relocation"
            if section[1] not in (4, 9):
                continue
            symbols = list(self.symbols(self.sections[section[6]]))
            for at in range(section[4], section[4] + section[5], section[9]):
                address, info = struct.unpack_from("<QQ", self.data, at)
                for symbol in (function, table):
                    assert not symbol.value <= address < symbol.value + symbol.size
                assert symbols[info >> 32][1] not in (function, table), "runtime symbol relocation"


def check_bytes(elf, names, expected):
    table = elf.after(names[1], names[0])
    assert table.size == len(expected), "table size"
    offset = elf.offset(table)
    assert elf.data[offset:offset + table.size] == expected, "linked table differs from Lean"
    return table


def check_image(path, names, expected):
    elf = Elf(path)
    function = names[0]
    table = check_bytes(elf, names, expected)
    code = elf.symbol(function)
    assert code.value + code.size == table.value, "table does not follow the emitted Program"
    elf.readonly(table)
    elf.no_image_relocations(code, table)
    disassembly = subprocess.check_output(
        ["objdump", "-d", f"--disassemble={function}", str(path)], text=True)
    register = SOURCES[function].register
    address = re.findall(rf"lea\s+[^\n]*\(%rip\),{register}\s+#\s*([0-9a-f]+)", disassembly)
    assert len(address) == 1 and int(address[0], 16) == table.value, "RIP address differs from table"
    changed = bytearray(elf.data)
    changed[elf.offset(table) + table.size - 1] ^= 1
    mutant = path.with_name(path.name + "-mutant")
    mutant.write_bytes(changed)
    try:
        check_bytes(Elf(mutant), names, expected)
    except AssertionError as error:
        assert "differs from Lean" in str(error)
    else:
        raise AssertionError("one-byte table mutation survived")
    return code, table


def shared_runtime(path, function, code, table, expected):
    copied = ctypes.create_string_buffer(9)
    library = ctypes.CDLL(str(path))
    call = getattr(library, function)
    call.argtypes = [ctypes.POINTER(ctypes.c_uint64)]
    call.restype = ctypes.c_uint64
    address = ctypes.cast(call, ctypes.c_void_p).value + table.value - code.value
    assert ctypes.string_at(address, len(expected)) == expected
    entry = SOURCES[function]
    data = ctypes.create_string_buffer(entry.input)
    context = (ctypes.c_uint64 * entry.words)()
    for index, value in entry.preset.items():
        context[index] = value
    context[entry.at:entry.at + 4] = [ctypes.addressof(data), len(entry.input), ctypes.addressof(copied), 9]
    assert call(context) == 0 and all(context[index] == value for index, value in entry.expect.items())
    child = os.fork()
    if child == 0:
        ctypes.c_ubyte.from_address(address).value ^= 1
        os._exit(99)
    _, status = os.waitpid(child, 0)
    assert os.WIFSIGNALED(status) and os.WTERMSIG(status) == signal.SIGSEGV


def code_size(cc, function, directory):
    """The table starts this many bytes after the function, in the object and in every link."""
    obj = directory / f"{function}.o"
    subprocess.run([cc, "-c", str(SOURCES[function].source), "-o", str(obj)], check=True)
    symbols = subprocess.check_output(["nm", "-S", str(obj)], text=True)
    size, = re.findall(rf"^\w+ (\w+) T {function}$", symbols, re.M)
    return int(size, 16)


def pie_source(function, size, length):
    entry = SOURCES[function]
    data = ", ".join(map(str, entry.input))
    preset = "\n".join(f"    context.words[{index}] = {value};" for index, value in entry.preset.items())
    wrong = " || ".join(f"context.words[{index}] != {value}u" for index, value in entry.expect.items())
    return f'''#include "nyx_snappy.h"
#include <stdio.h>
int main(int argc, char **argv) {{
    (void)argv;
    const unsigned char *table = (const unsigned char *)(uintptr_t){function} + {size};
    static unsigned char copied[9];
    {entry.context} context = {{0}};
    static const unsigned char data[] = {{{data}}};
{preset}
    context.words[{entry.at}] = (uintptr_t)data;
    context.words[{entry.at + 1}] = sizeof data;
    context.words[{entry.at + 2}] = (uintptr_t)copied;
    context.words[{entry.at + 3}] = sizeof copied;
    if ({function}(&context) != 0 || {wrong}) return 2;
    if (argc > 1) ((volatile unsigned char *)(uintptr_t)table)[0] ^= 1;
    return fwrite(table, 1, {length}, stdout) == {length} ? 0 : 3;
}}
'''


def rust_source(function, size, length):
    entry = SOURCES[function]
    preset = "\n".join(f"    context[{index}] = {value};" for index, value in entry.preset.items())
    right = "\n".join(f"    assert_eq!(context[{index}], {value});" for index, value in entry.expect.items())
    return f'''use std::io::Write;
unsafe extern "C" {{
    fn {function}(context: *mut u64) -> u64;
}}
fn main() {{
    let table = unsafe {{ ({function} as *const () as *const u8).add({size}) }};
    let mut copied = [0u8; 9];
    let mut context = [0u64; {entry.words}];
    let data = {list(entry.input)}.map(|byte: u32| byte as u8);
{preset}
    context[{entry.at}] = data.as_ptr() as u64;
    context[{entry.at + 1}] = data.len() as u64;
    context[{entry.at + 2}] = copied.as_mut_ptr() as u64;
    context[{entry.at + 3}] = 9;
    assert_eq!(unsafe {{ {function}(context.as_mut_ptr()) }}, 0);
{right}
    if std::env::args().len() > 1 {{
        unsafe {{ std::ptr::write_volatile(table.cast_mut(), 1) }};
    }}
    std::io::stdout().write_all(unsafe {{ std::slice::from_raw_parts(table, {length}) }}).unwrap();
}}
'''


def check_rust(cc, directory, names, expected, size):
    function = names[0]
    source, binary = directory / f"{function}.rs", directory / f"{cc}-{function}-rust-pie"
    source.write_text(rust_source(function, size, len(expected)))
    archive = directory / "libnyx_snappy.a"
    archive.unlink(missing_ok=True)
    subprocess.run(["ar", "crs", str(archive), str(directory / f"{function}.o")], check=True)
    subprocess.run(["rustc", "+1.97.1", "--edition=2021", "-O", "-C", "lto=fat",
                    "-C", "codegen-units=1", "-C", f"linker={cc}", "-L", f"native={directory}",
                    "-l", "static=nyx_snappy", str(source), "-o", str(binary)], check=True)
    check_image(binary, names, expected)
    assert subprocess.check_output([str(binary)]) == expected
    assert subprocess.run([str(binary), "write"], capture_output=True).returncode == -signal.SIGSEGV


def check_compiler(cc, directory, names, expected):
    function = names[0]
    size = code_size(cc, function, directory)
    source = directory / f"{function}.c"
    source.write_text(pie_source(function, size, len(expected)))
    # All the objects are linked, so that each has to find its own table.
    assemblies = [str(entry.source) for entry in SOURCES.values()]
    common = [cc, "-O2", "-Wall", "-Wextra", "-Werror", "-I", str(ROOT / "include")]
    pie, shared = directory / f"{cc}-{function}-pie", directory / f"{cc}-{function}-shared.so"
    subprocess.run([*common, "-fPIE", "-pie", str(source), *assemblies, "-o", str(pie)], check=True)
    subprocess.run([*common, "-fPIC", "-shared", *assemblies, "-o", str(shared)], check=True)
    check_image(pie, names, expected)
    assert subprocess.check_output([str(pie)]) == expected
    assert subprocess.run([str(pie), "write"], capture_output=True).returncode == -signal.SIGSEGV
    code, table = check_image(shared, names, expected)
    shared_runtime(shared, function, code, table, expected)
    check_rust(cc, directory, names, expected, size)
    print(f"{cc}, {function}: C PIE/DSO and Rust static PIE (fat LTO), {len(expected)} bytes, RIP, readonly, no image relocations, runtime and mutations pass")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", choices=("gcc", "clang"), required=True)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    pairs = [line.split() for line in
             subprocess.check_output([str(EMIT), "--tables"], text=True).splitlines()]
    assert [function for function, _ in pairs] == list(SOURCES), "a program with a table is not checked"
    assert all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name) for pair in pairs for name in pair)
    with tempfile.TemporaryDirectory(prefix="snappy-table-") as directory:
        for function, table in pairs:
            expected = subprocess.check_output([str(EMIT), "--table", function])
            check_compiler(args.cc, Path(directory), (function, table), expected)


if __name__ == "__main__":
    main()
