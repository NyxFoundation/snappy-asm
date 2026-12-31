#!/usr/bin/env python3
"""Check every linked table byte, RIP address, permissions and relocations."""

import argparse
import ctypes
from dataclasses import dataclass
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
ASM = ROOT / "asm/x86-64/generated/masked-crc32c.s"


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
        matches = [symbol for section in self.sections if section[1] == 2
                   for key, symbol in self.symbols(section) if key == name]
        assert len(matches) == 1, (name, matches)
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


def check_bytes(elf, name, expected):
    table = elf.symbol(name)
    assert table.size == len(expected) == 16384, "table size"
    offset = elf.offset(table)
    assert elf.data[offset:offset + table.size] == expected, "linked table differs from Lean"
    return table


def check_image(path, names, expected):
    elf = Elf(path)
    function, table_name = names
    table = check_bytes(elf, table_name, expected)
    code = elf.symbol(function)
    assert code.value + code.size == table.value, "table does not follow the emitted Program"
    elf.readonly(table)
    elf.no_image_relocations(code, table)
    disassembly = subprocess.check_output(
        ["objdump", "-d", f"--disassemble={function}", str(path)], text=True)
    address = re.findall(r"lea\s+[^\n]*\(%rip\),%r8\s+#\s*([0-9a-f]+)", disassembly)
    assert len(address) == 1 and int(address[0], 16) == table.value, "RIP address differs from table"
    changed = bytearray(elf.data)
    changed[elf.offset(table) + 16383] ^= 1
    mutant = path.with_name(path.name + "-mutant")
    mutant.write_bytes(changed)
    try:
        check_bytes(Elf(mutant), table_name, expected)
    except AssertionError as error:
        assert "differs from Lean" in str(error)
    else:
        raise AssertionError("one-byte table mutation survived")
    return code, table


def shared_runtime(path, function, code, table, expected):
    library = ctypes.CDLL(str(path))
    call = getattr(library, function)
    call.argtypes = [ctypes.POINTER(ctypes.c_uint64)]
    call.restype = ctypes.c_uint64
    address = ctypes.cast(call, ctypes.c_void_p).value + table.value - code.value
    assert ctypes.string_at(address, 16384) == expected
    data = ctypes.create_string_buffer(b"123456789")
    context = (ctypes.c_uint64 * 32)()
    context[10], context[11] = ctypes.addressof(data), 9
    assert call(context) == 0 and list(context)[10:13] == [0, masked(0xE3069283), 9]
    child = os.fork()
    if child == 0:
        ctypes.c_ubyte.from_address(address).value ^= 1
        os._exit(99)
    _, status = os.waitpid(child, 0)
    assert os.WIFSIGNALED(status) and os.WTERMSIG(status) == signal.SIGSEGV


def pie_source(names):
    function, table = names
    return f'''#include "nyx_snappy.h"
#include <stdio.h>
extern const unsigned char {table}[16384];
int main(int argc, char **argv) {{
    (void)argv;
    nyx_snappy_context context = {{0}};
    context.words[10] = (uintptr_t)"123456789";
    context.words[11] = 9;
    if ({function}(&context) != 0 || context.words[11] != {masked(0xE3069283)}u) return 2;
    if (argc > 1) ((volatile unsigned char *)(uintptr_t){table})[0] ^= 1;
    return fwrite({table}, 1, 16384, stdout) == 16384 ? 0 : 3;
}}
'''


def rust_source(names):
    function, table = names
    return f'''use std::io::Write;
unsafe extern "C" {{
    fn {function}(context: *mut u64) -> u64;
    static {table}: [u8; 16384];
}}
fn main() {{
    let mut context = [0u64; 32];
    context[10] = b"123456789".as_ptr() as u64;
    context[11] = 9;
    assert_eq!(unsafe {{ {function}(context.as_mut_ptr()) }}, 0);
    assert_eq!(context[11], {masked(0xE3069283)});
    if std::env::args().len() > 1 {{
        unsafe {{ std::ptr::write_volatile(std::ptr::addr_of!({table}).cast_mut().cast::<u8>(), 1) }};
    }}
    std::io::stdout().write_all(unsafe {{ &{table} }}).unwrap();
}}
'''


def check_rust(cc, directory, names, expected):
    source, binary = directory / "image.rs", directory / f"{cc}-rust-pie"
    source.write_text(rust_source(names))
    obj, archive = directory / "crc.o", directory / "libnyx_snappy.a"
    subprocess.run([cc, "-c", str(ASM), "-o", str(obj)], check=True)
    subprocess.run(["ar", "crs", str(archive), str(obj)], check=True)
    subprocess.run(["rustc", "+1.97.1", "--edition=2021", "-O", "-C", "lto=fat",
                    "-C", "codegen-units=1", "-C", f"linker={cc}", "-L", f"native={directory}",
                    "-l", "static=nyx_snappy", str(source), "-o", str(binary)], check=True)
    check_image(binary, names, expected)
    assert subprocess.check_output([str(binary)]) == expected
    assert subprocess.run([str(binary), "write"], capture_output=True).returncode == -signal.SIGSEGV


def check_compiler(cc, directory, names, expected):
    source = directory / "image.c"
    source.write_text(pie_source(names))
    common = [cc, "-O2", "-Wall", "-Wextra", "-Werror", "-I", str(ROOT / "include")]
    pie, shared = directory / f"{cc}-pie", directory / f"{cc}-shared.so"
    subprocess.run([*common, "-fPIE", "-pie", str(source), str(ASM), "-o", str(pie)], check=True)
    subprocess.run([*common, "-fPIC", "-shared", str(ASM), "-o", str(shared)], check=True)
    check_image(pie, names, expected)
    assert subprocess.check_output([str(pie)]) == expected
    assert subprocess.run([str(pie), "write"], capture_output=True).returncode == -signal.SIGSEGV
    code, table = check_image(shared, names, expected)
    shared_runtime(shared, names[0], code, table, expected)
    check_rust(cc, directory, names, expected)
    print(f"{cc}: C PIE/DSO and Rust static PIE (fat LTO), 16384 bytes, RIP, readonly, no image relocations, runtime and mutations pass")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", choices=("gcc", "clang"), required=True)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    names = subprocess.check_output([str(EMIT), "--crc-table-symbols"], text=True).splitlines()
    assert len(names) == 2 and all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name) for name in names)
    expected = subprocess.check_output([str(EMIT), "--crc-table"])
    with tempfile.TemporaryDirectory(prefix="snappy-table-") as directory:
        check_compiler(args.cc, Path(directory), names, expected)


if __name__ == "__main__":
    main()
