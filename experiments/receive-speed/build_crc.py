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
    obj = directory / 'crc-prototypes.o'
    subprocess.run(['gcc', '-O3', '-march=x86-64', '-fcf-protection=none', '-fno-tree-vectorize', '-fno-tree-slp-vectorize',
                    '-I', str(directory), '-c', str(HERE / 'crc.c'), '-o', str(obj)], check=True)
    proved = directory / 'crc-proved.o'
    subprocess.run(['gcc', '-c', str(ROOT / 'asm/x86-64/generated/masked-crc32c.s'), '-o', str(proved)], check=True)
    prefix, out = reference()
    rust = directory / 'crc-probe.rs'
    rust.write_text(prefix + (HERE / 'crc_probe.rs').read_text())
    subprocess.run(['rustc', '+1.97.1', '--edition=2024', '-O', str(rust), '-C', f'link-arg={obj}',
                    '-C', f'link-arg={proved}', '-o', str(directory / 'crc-probe')], env=dict(os.environ, OUT_DIR=out), check=True)


if __name__ == '__main__':
    main()
