#!/usr/bin/env python3
"""Independent replay (2026-12-05) of K(6,0) <= 54 from the 54 minimal vectors of E6*.

Route, different from check_e6.py (Dynkin coordinates, Weyl orbits, chamber generators):
 * E8 roots in R^8 (integer coordinates doubled), A2 = <alpha, beta> with two roots of product -1.
 * E6* = orthogonal projection of E8 onto A2-perp (E8 unimodular); its 54 minimal vectors
   (norm 4/3) are found as projections of E8 roots, no Weyl group used.
 * For EVERY one of the 54 sites s, the normal cone {x in A2-perp : <x,s> >= <x,y> for all sites y}
   is computed by an exact double-description method (integer arithmetic), and all pairs of its
   extreme rays are checked to have inner product >= 0 (a polyhedral cone is nonobtuse iff its
   extreme rays pairwise are).  Cones cover A2-perp because every x has a maximising site.
All arithmetic is integer/Fraction.  Asserts on every claim.
"""
from itertools import product, combinations
from fractions import Fraction as F

def dot(a, b): return sum(x * y for x, y in zip(a, b))

# E8 roots, coordinates x2
roots = set()
for i, j in combinations(range(8), 2):
    for si, sj in product((2, -2), repeat=2):
        v = [0] * 8; v[i] = si; v[j] = sj; roots.add(tuple(v))
for s in product((1, -1), repeat=8):
    if s.count(-1) % 2 == 0: roots.add(s)
roots = sorted(roots)
assert len(roots) == 240 and all(dot(r, r) == 8 for r in roots)
alpha = (2, -2, 0, 0, 0, 0, 0, 0); beta = (0, 2, -2, 0, 0, 0, 0, 0)
assert alpha in roots and beta in roots and dot(alpha, beta) == -4  # i.e. -1 in true scale
e6 = [r for r in roots if dot(r, alpha) == 0 and dot(r, beta) == 0]
assert len(e6) == 72

# projection onto A2-perp: Gram of (alpha,beta) is [[8,-4],[-4,8]] (x4 scale)
def proj(r):
    a, b = F(dot(r, alpha)), F(dot(r, beta))
    # solve [[8,-4],[-4,8]] [u,v] = [a,b]
    det = 48
    u = (8 * a + 4 * b) / det; v = (4 * a + 8 * b) / det
    return tuple(F(r[k]) - u * alpha[k] - v * beta[k] for k in range(8))
P = {}
for r in roots:
    p = proj(r)
    if any(p): P.setdefault(p, 0); P[p] += 1
# true norm = dot/4 ; minimal vectors of E6* have true norm 4/3
norms = sorted(set(dot(p, p) / 4 for p in P))
sites = [p for p in P if dot(p, p) / 4 == F(4, 3)]
assert norms[0] == F(4, 3) and len(sites) == 54, (norms, len(sites))
# scale to integers
L = 6
sites = [tuple(int(x * L) for x in s) for s in sites]
assert all(dot(s, s) == dot(sites[0], sites[0]) for s in sites)

# integer basis of A2-perp in R^8: use 6 independent E6 roots
def rank(vs):
    if not vs: return 0
    M = [list(map(F, v)) for v in vs]; r = 0; n = len(M[0])
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r
basis = []
for r in e6:
    if rank(basis + [r]) > len(basis): basis.append(r)
    if len(basis) == 6: break
assert len(basis) == 6 and rank(sites) == 6
# coordinates: x = sum c_k basis_k ; inequality <x, s-y> >= 0 becomes integer row on c
def row(s, y): return [dot(b, tuple(a - c for a, c in zip(s, y))) for b in basis]

def solve_null(rows, n=6):
    """integer vector spanning the 1-dim nullspace of rows (rank n-1)."""
    M = [list(map(F, r)) for r in rows]; piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; M[r] = [x / M[r][c] for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]
    assert len(free) == 1
    f = free[0]; v = [F(0)] * n; v[f] = F(1)
    for i, c in enumerate(piv): v[c] = -M[i][f]
    from math import lcm, gcd
    den = 1
    for x in v: den = lcm(den, x.denominator)
    w = [int(x * den) for x in v]; g = 0
    for x in w: g = gcd(g, abs(x))
    return tuple(x // g for x in w)

def dd(A):
    """extreme rays of {c : A c >= 0} (pointed, full-dim) by double description."""
    n = 6
    # initial: n independent rows
    init = []
    for i, a in enumerate(A):
        if rank([A[j] for j in init] + [a]) > len(init): init.append(i)
        if len(init) == n: break
    rays = []
    for k in range(n):
        others = [A[init[j]] for j in range(n) if j != k]
        v = solve_null(others)
        if dot(A[init[k]], v) < 0: v = tuple(-x for x in v)
        rays.append(v)
    done = list(init)
    for i in range(len(A)):
        if i in init: continue
        a = A[i]
        val = [dot(a, r) for r in rays]
        pos = [r for r, x in zip(rays, val) if x > 0]; zer = [r for r, x in zip(rays, val) if x == 0]
        neg = [r for r, x in zip(rays, val) if x < 0]
        tight = {r: frozenset(j for j in done if dot(A[j], r) == 0) for r in rays}
        new = []
        for p in pos:
            for q in neg:
                common = tight[p] & tight[q]
                if rank([A[j] for j in common]) != n - 2: continue
                if any(t != p and t != q and common <= tight[t] for t in rays): continue
                ap, aq = dot(a, p), dot(a, q)
                w = tuple(ap * y - aq * x for x, y in zip(p, q))
                from math import gcd
                g = 0
                for x in w: g = gcd(g, abs(x))
                new.append(tuple(x // g for x in w))
        rays = pos + zer + new
        done.append(i)
    return rays

def emb(c): return tuple(sum(c[k] * basis[k][t] for k in range(6)) for t in range(8))
worst = None; counts = []
for s in sites:
    A = [row(s, y) for y in sites if y != s]
    R = dd(A)
    for r in R:
        assert all(dot(a, r) >= 0 for a in A)
    X = [emb(r) for r in R]
    assert any(dot(x, s) > 0 for x in X)
    m = min(dot(x, y) for x, y in combinations(X, 2))
    assert m >= 0, ('obtuse pair in cone of', s, m)
    worst = m if worst is None else min(worst, m)
    counts.append(len(R))
print('sites', len(sites), 'extreme rays per cone', sorted(set(counts)), 'min pairwise ray product', worst)
print('VERDICT PASS: all 54 normal cones of the E6* minimal vectors are nonobtuse, so K(6,0) <= 54')
