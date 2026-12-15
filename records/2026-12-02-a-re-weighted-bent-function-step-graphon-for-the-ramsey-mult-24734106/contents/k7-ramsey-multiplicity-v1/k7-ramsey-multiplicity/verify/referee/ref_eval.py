#!/usr/bin/env python3
"""Referee evaluator (independent of the attacker's V1/V2).

t(W) = t(K7, W) + t(K7, 1-W) for the Cayley XOR step graphon on F_2^k with red density
A[x^y]/D, computed exactly by clique enumeration in the support of each colour:
  hom(K7, f) = sum over vertex sets S (cliques of the support, |S| = m) of
               sum over surjections [7] -> S of prod f(.)^(multiplicities),
  using translation invariance (fix 0) and a linear automorphism group G of A (orbits of x2).
"""
import json, sys, subprocess, os
from fractions import Fraction
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, 'cliq')

def apply_perm(perm_images, x):
    # perm_images[i] = image of basis vector e_i (as integer)
    y = 0; i = 0
    while x:
        if x & 1: y ^= perm_images[i]
        x >>= 1; i += 1
    return y

def group_orbits(N, gens, vals):
    for g in gens:
        img = [apply_perm(g, x) for x in range(N)]
        assert sorted(img) == list(range(N)), 'generator not bijective'
        assert all(vals[img[x]] == vals[x] for x in range(N)), 'generator is not an automorphism'
    seen = [False]*N; orbits = []
    imgs = [[apply_perm(g, x) for x in range(N)] for g in gens]
    for x in range(N):
        if seen[x]: continue
        orb = [x]; seen[x] = True; st = [x]
        while st:
            u = st.pop()
            for im in imgs:
                v = im[u]
                if not seen[v]: seen[v] = True; orb.append(v); st.append(v)
        orbits.append(orb)
    return orbits

def hom_numerator(vals, D, gens, log=sys.stderr):
    """Return hom(K7, vals/D) * D^21 as an exact integer (sum over all N^7 tuples)."""
    N = len(vals)
    fr = sorted(set(v for v in vals if 0 < v < D))
    assert len(fr) <= 10
    cls = {v: i for i, v in enumerate(fr)}
    inc = [(1 << (6*cls[v])) if v in cls else 0 for v in vals]
    supp = [1 if v > 0 else 0 for v in vals]
    f0flag = 1 if vals[0] > 0 else 0
    orbits = group_orbits(N, gens, vals)
    reps = [(o[0], len(o)) for o in orbits if 0 not in o and supp[o[0]]]
    inp = [f'{N} {f0flag}'] + [f'{supp[i]} {inc[i]}' for i in range(N)] + [str(len(reps))] + [str(r) for r, _ in reps]
    out = subprocess.run([BIN], input='\n'.join(inp)+'\n', capture_output=True, text=True, check=True)
    size = dict(reps)
    tot = defaultdict(int)  # m -> sum over x2 of sum over cliques of Phi * D^21
    for line in out.stdout.split('\n'):
        if not line: continue
        r, m, key, c = map(int, line.split())
        e = [(key >> (6*i)) & 63 for i in range(len(fr))]
        se = sum(e); assert se <= 21
        w = D**(21 - se)
        for i, ei in enumerate(e): w *= fr[i]**ei
        tot[m] += size[r] * c * w
    num = Fraction(N * vals[0]**21)  # m = 1: all 7 points in one block
    for m, s in tot.items():
        num += Fraction(N, m*(m-1)) * s
    assert num.denominator == 1
    print(f'  N={N} classes={fr} orbits(x2)={len(reps)} per-m={{{", ".join(f"{m}:{tot[m]:.3e}" for m in sorted(tot))}}}', file=log)
    return int(num)

def mono_density(A, D, gens):
    N = len(A)
    red = hom_numerator(list(A), D, gens)
    blue = hom_numerator([D - a for a in A], D, gens)
    return Fraction(red + blue, N**7 * D**21)

if __name__ == '__main__':
    cert = json.load(open(sys.argv[1]))
    A = [int(a) for a in cert['A']]; D = int(cert['D'])
    gens = cert.get('symmetry_generators', [])
    if isinstance(gens, str): gens = json.loads(gens)
    if len(sys.argv) > 2 and sys.argv[2] == 'nogroup': gens = []
    t = mono_density(A, D, gens)
    ratio = t * 2**20
    print('t =', t.numerator, '/', t.denominator)
    print('ratio t*2^20 =', ratio.numerator, '/', ratio.denominator)
    from decimal import Decimal, getcontext
    getcontext().prec = 60
    print('ratio decimal =', Decimal(ratio.numerator) / Decimal(ratio.denominator))
