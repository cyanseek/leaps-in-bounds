"""Regenerate both candidate lists and replay every part. Python 3.9+."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
EXPECTED = {
    'six':  '94f046b1512b0bae140fe66362d46e443b28b368342744b28fcb80db2edb0c85',
    'five': 'b39e2250eba371d4493d7696193869219d3b6c30aa0016fbcbd09c669683e6bb',
}


def check(out, cxx, name, args=(), emit=False):
    start = time.monotonic()
    flags = ['-std=c++20', '-O3', '-Wall', '-Wextra', '-Wpedantic']
    if os.environ.get('NATIVE') == '1':
        flags += ['-march=native']
    exe = out / name
    print(f'[{name}]', flush=True)
    subprocess.run([cxx, *flags, str(ROOT / (name + '.cpp')), '-o', str(exe)], check=True)
    dest = out / (name + '.txt')
    if emit:
        with dest.open('wb') as stream:
            subprocess.run([str(exe)], check=True, stdout=stream)
        data = dest.read_bytes().replace(b'\r\n', b'\n')
        actual = hashlib.sha256(data).hexdigest()
        if actual != EXPECTED[name]:
            raise ValueError(f'{name} list differs: {actual}')
        print(f'{data.count(bytes([10]))} rows, SHA-256 {actual}', flush=True)
    else:
        result = subprocess.run([str(exe), *args], check=True, stdout=subprocess.PIPE, text=True)
        text = result.stdout
        print(text, end='', flush=True)
        if name != 'lift':
            reference = (ROOT / (name + '.out')).read_text(encoding='ascii')
            if reference != text:
                raise ValueError(f'Unexpected output from {name}')
    print('ok (%.1f s including compilation)' % (time.monotonic() - start), flush=True)


def main():
    if sys.argv[1:] not in ([], ['--controls']):
        raise SystemExit('usage: python3 replay.py [--controls]')
    cxx = shutil.which(os.environ.get('CXX', 'g++'))
    if not cxx:
        raise SystemExit('Set CXX to the name or path of a C++20 compiler')
    print(subprocess.check_output([cxx, '--version'], text=True).splitlines()[0], flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        check(out, cxx, 'controls')
        if sys.argv[1:]:
            print('Controls only. No negative search was run.')
            return
        for name in EXPECTED:
            check(out, cxx, name, emit=True)
        check(out, cxx, 'lift', (out/'six.txt', out/'five.txt'))
        for name in ['sparse', 'nine', 'ten']:
            check(out, cxx, name)
    print('All controls, lists, lifts and exclusions checked.')


if __name__ == '__main__':
    main()
