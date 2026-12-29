#!/usr/bin/env python3
"""Decode the public JSON files into an integer stream for the C++ checker."""
from fractions import Fraction
from pathlib import Path
import argparse
import gzip
import json
import os
import subprocess
import tempfile

if not __debug__:
    raise SystemExit('Run the decoder without -O.')

HERE = Path(__file__).resolve().parent
CERT = HERE.parent / 'certificates'


def read(name):
    with gzip.open(CERT / (name + '.json.gz'), 'rt') as file:
        return json.load(file)


def eighteenths(weight):
    a = 18*Fraction(weight)
    assert a.denominator == 1
    return a.numerator


def encode(stream, mutate):
    with open(CERT / 'ordering.json') as file:
        cone = json.load(file)
    print(len(cone), file=stream)
    for monomial, (edges, squares) in cone.items():
        assert len(monomial) == 8
        print(*monomial, len(edges), len(squares), file=stream)
        for i, q in edges:
            print(i, eighteenths(q), file=stream)
        for w, q in squares:
            print(*w, eighteenths(q), file=stream)
    p = read('projection')
    if mutate == 'projection':
        p['numerators'][0][1][1] += 1
    print(p['denominator'], file=stream)
    assert len(p['numerators']) == 4
    for layer in p['numerators']:
        assert len(layer) == 480
        for row in layer:
            assert len(row) == 480
            print(*row, file=stream)
    s = read('squares')
    print(s['scale'], s['denominator'], file=stream)
    if mutate == 'identity':
        s['blocks'][-1]['upper'][0] += 1
    if mutate == 'sign':
        s['blocks'][0]['upper'][0] = -s['scale']
    factors = [[], [], [2], [2], [3, 1], [4]]
    assert len(s['blocks']) == 6
    for b, f in zip(s['blocks'], factors):
        polys = b['polynomials']
        n = len(polys)
        assert b['elementary'] == f and len(b['upper']) == n*(n+1)//2
        print(n, b['degree'], b['charge'], len(b['corrections']), file=stream)
        for p in polys:
            print(len(p), file=stream)
            for m, a, c in p:
                assert len(m) == b['degree']
                print(*m, a, c, file=stream)
        for correction in b['corrections']:
            print(*correction, file=stream)
        for i in range(0, len(b['upper']), 1000):
            print(*b['upper'][i:i+1000], file=stream)
    print('END', file=stream)


def build(output):
    cmd = [os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', '-ftrapv']
    if Path('/opt/homebrew/include/boost').is_dir():
        cmd += ['-I/opt/homebrew/include']
    cmd += [str(HERE/'recheck.cpp'), '-o', str(output)]
    subprocess.run(cmd, check=True)


def run(program, mutate=None):
    with tempfile.TemporaryFile(mode='w+t') as stream:
        encode(stream, mutate)
        stream.seek(0)
        return subprocess.run([program], stdin=stream, check=False)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutate', choices=['projection', 'identity', 'sign'])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / 'independent'
        build(exe)
        run(exe, args.mutate).check_returncode()
