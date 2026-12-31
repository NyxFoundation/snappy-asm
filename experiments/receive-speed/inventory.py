#!/usr/bin/env python3
"""Reject out-of-scope prototype opcodes or external implementation calls."""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

# Disassembler spellings for operations in pinned X64/Syntax.lean. This checks
# instruction eligibility, not operands, encoding or refinement.
SCALAR = set('add addq and andq call cmp cmpb cmpl cmpq dec inc lea mov movabs movb movl movq movw movzbl movzbq movzwl movzwq movslq movsbl movsbq neg nop nopl nopw not or pop push ret rol ror sal sar seta setae setb setbe sete setne shl shr sub test testb testl testq xchg xor'.split())
SCALAR |= {base + width for base in 'add and cmp dec inc lea mov neg not or pop push rol ror sal sar shl shr sub test xchg xor'.split() for width in 'bwlq'}
JUMPS = {'j' + suffix for suffix in 'a ae b be c e g ge l le na nae nb nbe nc ne ng nge nl nle no np ns nz o p pe po s z mp'.split()}
CONDITIONAL = {'cmov' + suffix for suffix in 'a ae b be e ne g ge l le s ns'.split()}
VECTOR = {'movdqu', 'movdqa', 'movups', 'movaps'}


def inspect(path):
    unresolved = subprocess.check_output(['nm', '-u', str(path)], text=True).strip()
    assert not unresolved, f'external call/reference in {path.name}: {unresolved}'
    symbols = subprocess.check_output(['readelf', '--syms', '--wide', str(path)], text=True)
    names = [parts[7] for line in symbols.splitlines() if len(parts := line.split()) == 8 and parts[3] == 'FUNC' and parts[6] != 'UND']
    assert names
    text = '\n'.join(subprocess.check_output(['objdump', '-d', '--no-show-raw-insn',
                                             '--disassemble=' + name, str(path)], text=True) for name in names)
    seen = Counter()
    for line in text.splitlines():
        match = re.match(r'\s*[0-9a-f]+:\s+([a-z][a-z0-9]*)\s*(.*)', line)
        if not match:
            continue
        operation, operands = match.groups()
        if operation in {'cs', 'data16'}:
            assert 'nop' in operands, line
        elif operation == 'rep':
            assert operands.startswith(('movsb', 'movsq')), line
        elif operation in {'crc32', 'crc32b', 'crc32w', 'crc32l', 'crc32q'}:
            assert path.name == 'crc-prototypes.o', line
        else:
            assert operation in SCALAR | JUMPS | CONDITIONAL | VECTOR, line
        seen[operation] += 1
    assert seen
    return dict(sorted(seen.items()))


def self_test():
    with tempfile.TemporaryDirectory(prefix='prototype-opcodes-') as temporary:
        directory = Path(temporary)
        for label, operation, accepted in [('width', 'subq $8, -8(%rsp)', True),
                                           ('unknown', 'ud2', False), ('external', 'call puts', False),
                                           ('decoder-hardware', 'crc32q %rax, %rax', False)]:
            source, obj = directory / (label + '.s'), directory / (label + '.o')
            source.write_text('.text\n.globl probe\n.type probe, @function\nprobe:\n' + operation + '\nret\n.size probe, .-probe\n.section .note.GNU-stack,"",@progbits\n')
            subprocess.run(['gcc', '-c', str(source), '-o', str(obj)], check=True)
            try:
                inspect(obj)
            except AssertionError:
                assert not accepted, 'valid operand-width spelling rejected'
            else:
                assert accepted, f'{label} inventory negative control survived'


if __name__ == '__main__':
    self_test()
    directory = Path(sys.argv[1])
    # clmul_scope.py checks these with Kraken's own parser; crc-wide is a reference only.
    skipped = {'crc-clmul', 'crc-wide', 'shuffled16', 'shuffled32', 'shuffled64'}
    objects = [path for part in ('decode', 'crc') for path in sorted((directory / part).glob('*.o'))
               if path.stem not in skipped]
    result = {str(path.relative_to(directory)): inspect(path) for path in objects}
    assert len(result) >= 10
    (directory / 'instruction-inventory.json').write_text(json.dumps(result, indent=2) + '\n')
    print('No external implementation calls; decoder opcodes use existing Kraken operations; CRC32 isolated to the hardware probe')
