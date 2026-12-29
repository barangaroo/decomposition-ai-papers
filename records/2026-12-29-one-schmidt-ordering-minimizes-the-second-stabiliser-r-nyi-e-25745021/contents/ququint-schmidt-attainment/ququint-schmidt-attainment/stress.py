#!/usr/bin/env python3
"""Adversarial tests on the quantum inputs and copies of the finite certificates."""
from itertools import combinations, permutations, product
from pathlib import Path
from math import prod
import os
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Stress tests require assertions. Run without -O.")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE/'independent'))
import recheck

F = range(5)
WORDS = list(product(F, repeat=4))


def reflection(x):
    return tuple((3*sum(x)-v) % 5 for v in x)


def aligned(a):
    return sum(prod(a[j] for j in x+reflection(x)) for x in WORDS)


def score(a):
    return sum(sum(a[j]*a[(j+s) % 5]*a[(j+t) % 5]*a[(j+s+t) % 5]
                   for j in F)**2 for s, t in product(F, repeat=2))


def all_spectra():
    chosen = (0, 1, 3, 4, 2)
    alternatives = [(0, 1)+v for v in permutations((2, 3, 4))]
    for g in product(range(3), repeat=5):
        l = [sum(g[i:]) for i in F]
        q = sum(v*v for v in l)
        a = [l[j] for j in chosen]
        maximum = max(score([l[j] for j in order]) for order in alternatives)
        assert maximum == aligned(a) == score(a)
        assert 11*q**4 <= 27*maximum <= 27*q**4
        assert (11*q**4 == 27*maximum) == (l[0] == l[1] == l[2] and l[3] == 0)
        assert (maximum == q**4) == (l[0] == l[4] or l[1] == 0)
    assert score([5,4,3,2,1]) < score([5,4,2,1,3])


def partial_maps():
    # Compare compressed reflections on all bijections between supports.
    tests = 0
    for size in range(1, 6):
        for domain in combinations(F, size):
            pairs = [(x, reflection(x)) for x in product(domain, repeat=4)
                     if set(reflection(x)) <= set(domain)]
            if size <= 3:
                assert all(sorted(x) == sorted(y) for x, y in pairs)
            if size == 4:
                e, = set(F) - set(domain)
                differences = {tuple(x.count((j+e) % 5) - y.count((j+e) % 5)
                                     for j in (1, 2, 3, 4)) for x, y in pairs}
                assert differences == {(0,0,0,0), (3,1,-1,-3), (-3,-1,1,3),
                                       (1,-3,3,-1), (-1,3,-3,1)}
            affine = {tuple((a*j+b) % 5 for j in domain) for a in range(1,5) for b in F}
            for target in permutations(F, size):
                f = dict(zip(domain, target))
                respects = all(reflection(tuple(map(f.get, x))) == tuple(map(f.get, y))
                               for x, y in pairs)
                assert respects == (target in affine)
                tests += 1
    return tests


# Entries (n,k) stand for n times a fifth root of unity to the power k.
def multiply(x, y):
    z = [0]*5
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[(i+j) % 5] += a*b
    return z


def real(v, denominator):
    assert v[1] == v[4] and v[2] == v[3]
    a, b = v[0]-v[2], v[1]-v[2]
    assert a % denominator == b % denominator == 0
    return a//denominator, b//denominator


def less(p, q):
    # Sign of (q0-p0)+(q1-p1)(sqrt(5)-1)/2.
    b = q[1]-p[1]
    x = 2*(q[0]-p[0])-b
    if b == 0:
        return x > 0
    if b > 0:
        return x >= 0 or x*x < 5*b*b
    return x > 0 and x*x > 5*b*b


def pauli(x):
    total = [0]*5
    for a, b, c, d in product(F, repeat=4):
        v = [0]*5
        for (i, j), (m, r) in x.items():
            n, s = x.get(((i+a) % 5, (j+c) % 5), (0,0))
            v[(b*i+d*j+r-s) % 5] += n*m
        p = multiply(v, [v[-j] for j in F])
        total = [a+b for a, b in zip(total, multiply(p, p))]
    return real(total, 25)


def reflected(x):
    total = [0]*5
    for w in product(x, repeat=4):
        u, v = zip(*w)
        z, k = 1, 0
        for t, s in zip(w, zip(reflection(u), reflection(v))):
            a, b = x[t]
            c, d = x.get(s, (0, 0))
            z *= a*c
            k += b-d
        total[k % 5] += z
    return real(total, 1)


def quantum_inputs():
    # Real and complex vectors, a non-symmetric coefficient matrix and
    # an unrelated pair of rotations with singular amplitudes 25*l.
    cases = [{(0,1): (2,3)}, {(1,2): (1,1), (4,3): (4,0)},
             {(i,j): (i+j+1, i*j+j) for i in F for j in F if (2*i+j) % 4 == 1}]
    l = (5,4,2,1,3)
    u = [[5*int(i == j) for j in F] for i in F]
    v = [row[:] for row in u]
    u[0][0], u[0][1], u[1][0], u[1][1] = 3,4,-4,3
    v[1][1], v[1][4], v[4][1], v[4][4] = 4,3,-3,4
    rotated = {}
    for i, j in product(F, repeat=2):
        value = sum(u[i][k]*l[k]*v[j][k] for k in F)
        if value:
            rotated[i,j] = (value, i**3+j)
    assert less(pauli(rotated), (25**8*score(l), 0))
    cases.append(rotated)
    # A phase pattern allowed at rank four includes a tenth root.
    def phased(exps):
        return {(i,i): ((-1)**v, 3*v) for i, v in enumerate(exps, 1)}
    special = phased((1,7,0,0))
    broken = phased((1,6,0,0))
    assert less(pauli(broken), pauli(special))
    assert pauli(special) == (score((0,1,1,1,1)), 0)
    cases.extend([special, broken])
    for x in cases:
        assert pauli(x) == reflected(x)
    return len(cases)


def corruptions():
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    for name in ('checks/verify.py', 'independent/recheck.py', 'stress.py'):
        r = subprocess.run([sys.executable, '-O', HERE/name], capture_output=True, env=env)
        assert r.returncode and b'without -O' in r.stderr
    r = subprocess.run([sys.executable, HERE/'checks/verify.py', '--mutate'],
                       capture_output=True, env=env)
    assert r.returncode and b'AssertionError' in r.stderr and b'Ordering mismatch' in r.stderr
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder)/'test'
        recheck.build(exe)
        for name, mark in [('projection','z-divisor'), ('sign','a[k][k]>0'), ('identity','g==')]:
            with tempfile.TemporaryFile(mode='w+t') as stream:
                recheck.encode(stream, name)
                stream.seek(0)
                run = subprocess.run([exe], stdin=stream, capture_output=True, text=True)
            assert run.returncode == 42 and mark in run.stderr, (name, run.stderr)
    print('Four corrupted certificates rejected. Three optimized Python invocations refused.')


if __name__ == '__main__':
    all_spectra()
    print('243 gap vectors checked, including the zero vector.')
    print('Partial bijections checked', partial_maps())
    print('Direct purity and reflection comparisons', quantum_inputs(), flush=True)
    corruptions()
