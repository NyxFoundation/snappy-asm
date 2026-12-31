#!/usr/bin/env python3
"""Build original CRC scheduling probes; never modifies the shipped code."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tests/x86-64'))
from benchmark import MANIFEST, reference_sources


def byte(crc, value=0):
    crc ^= value
    for _ in range(8):
        crc = (crc >> 1) ^ (0x82f63b78 if crc & 1 else 0)
    return crc


def emit_table(name, values):
    return f'static const uint32_t {name}[{len(values)}][256] = {{\n' + ',\n'.join(
        '{' + ','.join(str(x) + 'u' for x in row) + '}' for row in values) + '\n};\n'


def generate(directory):
    tables = [[byte(n) for n in range(256)]]
    for _ in range(31):
        tables.append([byte(value) for value in tables[-1]])
    advance = []
    for position in range(4):
        row = []
        for value in range(256):
            crc = value << (8 * position)
            for _ in range(256): crc = byte(crc)
            row.append(crc)
        advance.append(row)
    (directory / 'crc-tables.h').write_text(emit_table('tables', tables) + emit_table('advance', advance))
    (directory / 'crc-clmul-constants.h').write_text(clmul_constants())
    software = []
    for count in (8, 16, 32):
        terms = [f'tables[{count - 1 - i}][(v{i // 4} >> {i % 4 * 8}) & 255]' for i in range(count)]
        loads = '\n'.join(f'        const uint32_t v{i} = word32(p + {i * 4})' + (' ^ crc;' if i == 0 else ';') for i in range(count // 4))
        software.append(f'''uint32_t prototype_crc_{count}(const uint8_t *p, size_t size) {{
    uint32_t crc = UINT32_MAX;
    while (size >= {count}) {{
{loads}
        crc = {' ^ '.join(terms)};
        p += {count}; size -= {count};
    }}
    return tail(crc, p, size);
}}
''')
    (directory / 'crc-software.h').write_text('\n'.join(software))


def clmul_constants():
    """Folding constants, computed from the polynomial rather than copied."""
    polynomial = 0x11edc6f41

    def power(exponent):
        value = 1
        for _ in range(exponent):
            value <<= 1
            if value >> 32:
                value ^= polynomial
        return value

    def reflect(value, width):
        return int(format(value, f'0{width}b')[::-1], 2)

    def fold(count):
        return [reflect(power(8 * count + 63), 64), reflect(power(8 * count - 1), 64)]

    quotient, remainder = 0, 1 << 64
    for bit in range(32, -1, -1):
        if remainder >> (bit + 32) & 1:
            quotient |= 1 << bit
            remainder ^= polynomial << bit
    values = {'FOLD_16': fold(16), 'FOLD_2': fold(32), 'FOLD_4': fold(64), 'FOLD_6': fold(96),
              'FOLD_8': fold(128), 'FOLD_16_LANES': fold(256),
              'REDUCE_128': [reflect(power(95), 64), reflect(power(31), 64)],
              'REDUCE_96': [reflect(power(63), 64), 0],
              'BARRETT': [reflect(quotient, 33), reflect(polynomial, 33)]}
    return ''.join(f'static const uint64_t {name}[2] __attribute__((unused)) = '
                   f'{{{a:#x}ull, {b:#x}ull}};\n' for name, (a, b) in values.items())


def reference():
    source = reference_sources()
    output = subprocess.check_output(['cargo', '+1.97.1', 'build', '--locked', '--release',
                                      '--message-format=json', '--manifest-path', str(MANIFEST)], text=True)
    rows = [json.loads(line) for line in output.splitlines() if line.startswith('{')]
    out = next(row['out_dir'] for row in rows if row['reason'] == 'build-script-executed' and 'snap' in row['package_id'])
    prefix = '#![allow(dead_code)]\n' + '\n'.join(f'#[path = {json.dumps(str(source / (name + ".rs")))}] mod {name};' for name in ('bytes', 'crc32_table'))
    prefix += f'\nmod reference {{ include!({json.dumps(str(source / "crc32.rs"))});\n'
    prefix += 'pub fn software(b: &[u8]) -> u32 { CheckSummer { sse42: false }.crc32c_masked(b) }\n'
    prefix += 'pub fn automatic(b: &[u8]) -> u32 { CheckSummer::new().crc32c_masked(b) } }\n'
    return prefix, out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    directory = args.directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    generate(directory)
    flags = ['gcc', '-O3', '-march=x86-64', '-fcf-protection=none', '-fno-tree-vectorize', '-fno-tree-slp-vectorize',
             '-fno-tree-loop-distribute-patterns', '-Wall', '-Wextra', '-Werror', '-I', str(directory)]
    folded = [directory / 'crc-clmul.o', directory / 'crc-wide.o']
    for target in folded:
        subprocess.run([*flags, '-c', str(HERE / (target.stem + '.c')), '-o', str(target)], check=True)
    obj = directory / 'crc-prototypes.o'
    subprocess.run(['gcc', '-O3', '-march=x86-64', '-fcf-protection=none', '-fno-tree-vectorize', '-fno-tree-slp-vectorize',
                    '-I', str(directory), '-c', str(HERE / 'crc.c'), '-o', str(obj)], check=True)
    proved = directory / 'crc-proved.o'
    subprocess.run(['gcc', '-c', str(ROOT / 'asm/x86-64/generated/masked-crc32c.s'), '-o', str(proved)], check=True)
    prefix, out = reference()
    rust = directory / 'crc-probe.rs'
    rust.write_text(prefix + (HERE / 'crc_probe.rs').read_text())
    subprocess.run(['rustc', '+1.97.1', '--edition=2024', '-O', str(rust), *[arg for item in [obj, *folded] for arg in ['-C', f'link-arg={item}']],
                    '-C', f'link-arg={proved}', '-o', str(directory / 'crc-probe')], env=dict(os.environ, OUT_DIR=out), check=True)


if __name__ == '__main__':
    main()
