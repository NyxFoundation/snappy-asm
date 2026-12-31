#!/usr/bin/env python3
"""Check that prototype objects use only instructions Kraken's own parser accepts.

clmul_scope.py ATT2INTEL OBJECT...: disassembles each object, turns branch targets into
labels, and gives the result to Kraken's `att2intel`. This settles instruction forms and
operand kinds, not semantics or refinement. A legacy SSE memory operand that is not
`movdqu` or `movups` is refused as well: Kraken, like the CPU, faults on one that is not
16-byte aligned, and no prototype may assume alignment.
"""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

LINE = re.compile(r'^\s*([0-9a-f]+):\s+(.*?)\s*$')
# Names objdump gives to one instruction by its immediate.
QUADWORDS = {'pclmullqlqdq': '0x00', 'pclmulhqlqdq': '0x01', 'pclmullqhqdq': '0x10', 'pclmulhqhqdq': '0x11'}
TARGET = re.compile(r'^([0-9a-f]+) <([^>]+)>$')


def instructions(path):
    text = subprocess.check_output(['objdump', '-dr', '-j', '.text', '--no-show-raw-insn', str(path)], text=True)
    rows, targets = [], set()
    for line in text.splitlines():
        found = LINE.match(line)
        if not found or found[2].startswith('R_X86_64'):
            continue
        address, body = found[1], found[2].split('#')[0].strip()
        operation, _, operands = body.partition(' ')
        operands = operands.strip()
        while operation in {'cs', 'data16', 'rex.W'}:
            operation, _, operands = operands.partition(' ')
            operands = operands.strip()
        if operation.startswith('nop') or body == 'xchg %ax,%ax':
            continue
        if operation in QUADWORDS:
            operation, operands = 'pclmulqdq', f'${QUADWORDS[operation]},{operands}'
        jump = TARGET.match(operands)
        if jump:
            targets.add(jump[1])
            operands = 'L' + jump[1]
        rows.append((address, operation, operands))
    return rows, targets


def check_alignment(rows, name):
    for _, operation, operands in rows:
        if '%xmm' in operands and '(' in operands and operation not in {'movdqu', 'movups', 'movq', 'movd'}:
            assert '(%rip)' in operands, f'{name}: alignment assumed by {operation} {operands}'


def source(rows, targets):
    lines = []
    for address, operation, operands in rows:
        if address in targets:
            lines.append(f'L{address}:')
        lines.append(f'{operation} {operands}'.strip())
    missing = targets - {row[0] for row in rows}
    # A jump to dropped padding lands on the next kept instruction.
    assert not missing, f'branch into padding: {missing}'
    return '\n'.join(lines) + '\n'


def accepted(parser, text):
    with tempfile.TemporaryDirectory(prefix='kraken-scope-') as directory:
        path = Path(directory) / 'probe.S'
        path.write_text(text)
        result = subprocess.run([str(parser), str(path)], capture_output=True, text=True)
        return result.returncode == 0, result.stderr.strip()


def main():
    parser = sys.argv[1]
    assert accepted(parser, 'pclmulqdq $0x11,%xmm1,%xmm2\nret\n')[0]
    assert not accepted(parser, 'crc32q %rax,%rdx\nret\n')[0], 'control: Kraken has no crc32'
    try:
        check_alignment([('0', 'pxor', '(%rax),%xmm0')], 'control')
    except AssertionError:
        pass
    else:
        raise AssertionError('control: aligned operand accepted')
    for name in sys.argv[2:]:
        rows, targets = instructions(name)
        assert rows
        check_alignment(rows, name)
        good, message = accepted(parser, source(rows, targets))
        assert good, f'{name}: {message}'
        vector = sorted({row[1] for row in rows if '%xmm' in row[2]})
        print(f'{Path(name).name}: {len(rows)} instructions parsed by Kraken; SSE: {" ".join(vector)}')


if __name__ == '__main__':
    main()
