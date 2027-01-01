#!/usr/bin/env python3
"""Build a temporary unchanged Verity baseline plus an unproved native entry."""
import argparse
import hashlib
import importlib.util
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import tarfile
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REVISION = 'f8838987e5d830e900ca1aad1551361f4d1ac002'


def helper(name):
    spec = importlib.util.spec_from_file_location(name, HERE.parent / 'receive-speed' / (name + '.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def source(directory):
    target = directory / 'verity'
    if target.exists():
        return target
    archive = directory / 'verity.tar.gz'
    urllib.request.urlretrieve('https://codeload.github.com/NyxFoundation/verity/tar.gz/' + REVISION, archive)
    with tarfile.open(archive) as contents:
        contents.extractall(directory, filter='data')
    (directory / ('verity-' + REVISION)).rename(target)
    return target


def compile_objects(directory):
    decode, crc = directory / 'decode', directory / 'crc'
    decode.mkdir(exist_ok=True)
    crc.mkdir(exist_ok=True)
    builder = helper('build')
    builder.tags(decode)
    builder.objects(decode, 'gcc')
    helper('build_crc').generate(crc)
    flags = ['gcc', '-O3', '-march=x86-64', '-fcf-protection=none', '-fno-tree-vectorize',
             '-fno-tree-slp-vectorize', '-fno-tree-loop-distribute-patterns']
    crc_object = crc / 'crc.o'
    subprocess.run([*flags, '-I', str(crc), '-c', str(HERE.parent / 'receive-speed/crc.c'), '-o', str(crc_object)], check=True)
    disassembly = subprocess.check_output(['objdump', '-d', '--no-show-raw-insn',
        '--disassemble=prototype_crc_32', str(crc_object)], text=True)
    assert not re.search(r'\bcrc32[bwlq]?\s', disassembly), 'hardware instruction in software CRC'
    message = directory / 'message.o'
    subprocess.run([*flags, '-Wall', '-Wextra', '-Werror', '-c', str(HERE / 'message.c'), '-o', str(message)], check=True)
    resume = directory / 'resume.o'
    subprocess.run([*flags, '-Wall', '-Wextra', '-Werror', '-c', str(HERE / 'resume.c'), '-o', str(resume)], check=True)
    proved = [directory / 'resume-proved-crc.o']
    subprocess.run([*flags, '-Wall', '-Wextra', '-Werror', '-DPROVED_CRC', '-DSTEP=proved_crc_receive_step',
                    '-c', str(HERE / 'resume.c'), '-o', str(proved[0])], check=True)
    for name in ('masked-crc32c-clmul', 'copy-crc32c-clmul'):
        proved.append(directory / (name + '.o'))
        subprocess.run(['gcc', '-c', str(ROOT / f'asm/x86-64/generated/{name}.s'), '-o', str(proved[-1])], check=True)
    proved.append(directory / 'fast-decode-step.o')
    subprocess.run([*flags, '-DPROVED_CRC', '-DSTEP=fast_decode_receive_step', '-DDECODER=prototype_fast_decode', '-c', str(HERE / 'resume.c'), '-o', str(proved[-1])], check=True)
    proved.append(directory / 'short-tail-step.o')
    subprocess.run([*flags, '-DSTEP=short_tail_receive_step', '-DDECODER=prototype_fast_decode', '-c', str(HERE / 'resume.c'), '-o', str(proved[-1])], check=True)
    proved.append(directory / 'fold-only-step.o')
    subprocess.run([*flags, '-DFOLD_ONLY', '-DSTEP=fold_only_receive_step', '-DDECODER=prototype_fast_decode', '-c', str(HERE / 'resume.c'), '-o', str(proved[-1])], check=True)
    proved.append(directory / 'tail-crc-step.o')
    subprocess.run([*flags, '-DPROVED_CRC', '-DTAIL_CRC', '-DSTEP=tail_crc_receive_step', '-DDECODER=prototype_fast_decode', '-c', str(HERE / 'resume.c'), '-o', str(proved[-1])], check=True)
    for name in ('crc-masked', 'crc-copy'):
        proved.append(directory / (name + '.o'))
        subprocess.run(['gcc', '-c', str(HERE / (name + '.s')), '-o', str(proved[-1])], check=True)
    proved.append(directory / 'receive-step.o')
    subprocess.run(['gcc', '-c', str(HERE / 'receive-step.s'), '-o', str(proved[-1])], check=True)
    for size in (2048, 4096, 8192):
        proved.append(directory / f'pieces-{size}-step.o')
        subprocess.run([*flags, '-DFOLD_ONLY', f'-DPIECE={size}', f'-DSTEP=pieces_{size}_receive_step', '-DDECODER=prototype_fast_decode', '-c', str(HERE / 'resume.c'), '-o', str(proved[-1])], check=True)
    proved.append(directory / 'fast-decode.o')
    subprocess.run([*flags, '-c', str(HERE / 'fast-decode.s'), '-o', str(proved[-1])], check=True)
    folded = []
    for name in ('crc-clmul', 'crc-wide', 'crc-fold-only'):
        folded.append(crc / (name + '.o'))
        subprocess.run([*flags, '-Wall', '-Wextra', '-Werror', '-I', str(crc), '-c',
                        str(HERE.parent / 'receive-speed' / (name + '.c')), '-o', str(folded[-1])], check=True)
    return [*(decode / (name + '.o') for name in ('vector', 'merged32', 'shuffled32')), crc_object, *folded, message, resume, *proved]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--verity-source', type=Path)
    parser.add_argument('--target-dir', type=Path)
    args = parser.parse_args()
    directory = args.directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    verity = args.verity_source.resolve() if args.verity_source else source(directory)
    paths = ['Cargo.lock', 'crates/verity-p2p/src/beacon/codec.rs',
             'crates/verity-p2p/src/wire/snappy.rs', 'crates/verity-p2p/src/wire/varint.rs']
    hashes = {path: hashlib.sha256((verity / path).read_bytes()).hexdigest() for path in paths}
    expected = json.loads((HERE / 'baseline-pin.json').read_text())
    assert expected == {'revision': REVISION, 'hashes': hashes}, 'Verity baseline changed'
    (directory / 'baseline.json').write_text(json.dumps({'revision': REVISION, 'hashes': hashes}, indent=2) + '\n')
    examples = verity / 'crates/verity-p2p/examples'
    module = examples / 'adapter'
    module.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / 'bench.rs', examples / 'message_receive.rs')
    shutil.copyfile(HERE / 'adapter.rs', module / 'mod.rs')
    shutil.copyfile(HERE / 'receive.rs', module / 'receive.rs')
    validation = examples / 'validation'
    validation.mkdir(exist_ok=True)
    shutil.copyfile(HERE / 'validation.rs', validation / 'mod.rs')
    # The released crate, as a dependency of the benchmark only.
    manifest = verity / 'crates/verity-p2p/Cargo.toml'
    text = manifest.read_text()
    if 'snappy-asm' not in text:
        assert '[dev-dependencies]\n' in text
        manifest.write_text(text.replace('[dev-dependencies]\n', '[dev-dependencies]\nsnappy-asm = { git = "https://github.com/NyxFoundation/snappy-asm", rev = "d335a5d04f55ac725b0c7c10d8a14b728422df33" }\n', 1))
        before = (verity / 'Cargo.lock').read_text().split('[[package]]')
        subprocess.run(['cargo', '+1.97.1', 'metadata', '--format-version', '1'], cwd=verity, check=True,
                       stdout=subprocess.DEVNULL)
        after = (verity / 'Cargo.lock').read_text().split('[[package]]')
        changed = [entry for entry in before if entry not in after and 'name = "verity-p2p"' not in entry]
        assert not changed, 'the crate moved other dependencies of the baseline'
    objects = compile_objects(directory)
    # The crate brings the same entries under their own names.
    for name in ('receive_step', 'masked_crc32c_clmul', 'copy_crc32c_clmul'):
        for obj in objects:
            subprocess.run(['objcopy', '--redefine-sym', f'nyx_snappy_v1_{name}=bench_{name}', str(obj)], check=True)
    target = (args.target_dir or directory / 'target').resolve()
    subprocess.run(['cargo', '+1.97.1', 'rustc', '--locked', '--release', '-p', 'verity-p2p',
                    '--example', 'message_receive', '--', *[arg for obj in objects for arg in ['-C', f'link-arg={obj}']]],
                   cwd=verity, env=dict(os.environ, CARGO_TARGET_DIR=str(target)), check=True)
    shutil.copyfile(target / 'release/examples/message_receive', directory / 'message-receive')
    (directory / 'message-receive').chmod(0o755)
    print(directory / 'message-receive')


if __name__ == '__main__':
    main()
