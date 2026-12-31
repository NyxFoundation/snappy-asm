#!/usr/bin/env python3
"""Compile unproved experiments separately from the distributed crate."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tests/x86-64'))
from benchmark import MANIFEST, reference_sources


def tags(directory):
    values = []
    for tag in range(256):
        kind = tag & 3
        length = 4 + ((tag >> 2) & 7) if kind == 1 else 1 + (tag >> 2)
        width = 1 if kind == 1 else (2 if kind == 2 else 4)
        high = (tag & 224) << 3 if kind == 1 else 0
        values.append(length | (width << 8) | (high << 16))
    (directory / 'tags.h').write_text('static const uint32_t tags[256] = {\n' + ',\n'.join(
        ', '.join(str(x) for x in values[i:i + 8]) for i in range(0, 256, 8)) + '\n};\n')

    merged = []
    for tag in range(256):
        kind = tag & 3
        if kind == 0:
            length = 1 + (tag >> 2)
            merged.append(length | (0 if length > 60 else 16 << 16))
        else:
            length = 4 + ((tag >> 2) & 7) if kind == 1 else 1 + (tag >> 2)
            high = (tag & 224) << 3 if kind == 1 else 0
            merged.append(length | (high << 16))
    periods = [[index % offset if offset else 0 for index in range(64)] for offset in range(16)]
    (directory / 'merged.h').write_text(
        'static const uint32_t merged[256] = {' + ','.join(map(str, merged)) + '};\n'
        'static const uint8_t periods[16][64] __attribute__((unused)) = {'
        + ','.join('{' + ','.join(map(str, row)) + '}' for row in periods) + '};\n')


def objects(directory, cc):
    output = []
    flags = ['-O3', '-march=x86-64', '-fno-tree-vectorize', '-fno-tree-slp-vectorize',
             '-fno-tree-loop-distribute-patterns', '-fno-jump-tables', '-fno-stack-protector',
             '-fno-asynchronous-unwind-tables', '-fcf-protection=none', '-fPIC', '-Wall', '-Wextra', '-Werror']
    variants = [('strict', 0, 0, 0, 0, 0), ('wild', 1, 0, 0, 0, 0), ('table', 1, 1, 0, 0, 0),
                ('fast', 1, 0, 1, 0, 0), ('fast_table', 1, 1, 1, 0, 0), ('rep', 1, 1, 1, 1, 0),
                ('period', 1, 1, 1, 0, 1), ('vector', 1, 1, 1, 0, 0)]
    for name, wild, table, fast, rep, period in variants:
        target = directory / f'{name}.o'
        args = [cc, *flags, f'-DENTRY=prototype_{name}', f'-DWILD={wild}', f'-DTABLE={table}', f'-DFAST={fast}', f'-DREP={rep}', f'-DPERIOD={period}', f'-DVECTOR={int(name == "vector")}',
                '-I', str(directory), '-c', str(HERE / 'decode.c'), '-o', str(target)]
        subprocess.run(args, check=True)
        output.append(target)
    for name, chunk, shuffle in [('merged16', 16, 0), ('merged32', 32, 0), ('merged64', 64, 0),
                                 ('shuffled16', 16, 1), ('shuffled32', 32, 1), ('shuffled64', 64, 1)]:
        target = directory / f'{name}.o'
        subprocess.run([cc, *flags, f'-DENTRY=prototype_{name}', '-DWILD=1', '-DTABLE=1', '-DVECTOR=1',
                        f'-DMERGED={chunk}', f'-DSHUFFLE={shuffle}', '-I', str(directory), '-c',
                        str(HERE / 'decode.c'), '-o', str(target)], check=True)
        output.append(target)
    target = directory / 'proved.o'
    subprocess.run([cc, '-c', str(ROOT / 'asm/x86-64/generated/decompress-block.s'), '-o', str(target)], check=True)
    output.append(target)
    subprocess.run([cc, '-shared', *map(str, output), '-o', str(directory / 'decoders.so')], check=True)
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--cc', default='gcc')
    args = parser.parse_args()
    directory = args.directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    tags(directory)
    compiled = objects(directory, args.cc)
    reference_sources()
    build = subprocess.check_output(['cargo', '+1.97.1', 'build', '--locked', '--release',
                                     '--message-format=json', '--manifest-path', str(MANIFEST)], text=True)
    rows = [json.loads(line) for line in build.splitlines() if line.startswith('{')]
    snap = next(row for row in rows if row['reason'] == 'compiler-artifact' and row['target']['name'] == 'snap')
    library = next(Path(path) for path in snap['filenames'] if path.endswith('.rlib'))
    subprocess.run(['rustc', '+1.97.1', '--edition=2024', '-O', str(HERE / 'probe.rs'),
                    '--extern', f'snap={library}', '-L', f'dependency={library.parent}',
                    *[arg for obj in compiled for arg in ['-C', f'link-arg={obj}']],
                    '-o', str(directory / 'probe')], check=True)


if __name__ == '__main__':
    main()
