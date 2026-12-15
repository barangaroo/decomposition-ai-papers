#!/usr/bin/env python3
"""Independent replay (2026-12-05) of the roots-and-axes construction, K(m,0) <= 2^{m-1} + 2m^2,
for a given m, by exact double description of the normal cones (integer arithmetic).
Sites: half-cube sign vectors (even number of -1), roots +-2e_i+-2e_j, axes +-3e_i.
The site set is invariant under coordinate permutations and even sign changes, which act
transitively on each of the three site types (m >= 3), so one cone per type suffices.
Usage: replay_roots_dd.py m
"""
import sys
from itertools import product, combinations
from fractions import Fraction as F
from math import gcd

m = int(sys.argv[1])
def dot(a, b): return sum(x * y for x, y in zip(a, b))
H = [s for s in product((1, -1), repeat=m) if s.count(-1) % 2 == 0]
R = []
for i, j in combinations(range(m), 2):
    for a, b in product((2, -2), repeat=2):
        v = [0] * m; v[i] = a; v[j] = b; R.append(tuple(v))
X = []
for i in range(m):
    for a in (3, -3):
        v = [0] * m; v[i] = a; X.append(tuple(v))
sites = H + R + X
assert len(set(sites)) == 2 ** (m - 1) + 2 * m * m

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
        if r == len(M): break
    return r

def null1(rows, n):
    M = [list(map(F, r)) for r in rows]; piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; M[r] = [x / M[r][c] for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]; assert len(free) == 1
    f = free[0]; v = [F(0)] * n; v[f] = F(1)
    for i, c in enumerate(piv): v[c] = -M[i][f]
    from math import lcm
    den = 1
    for x in v: den = lcm(den, x.denominator)
    w = [int(x * den) for x in v]; g = 0
    for x in w: g = gcd(g, abs(x))
    return tuple(x // g for x in w)

def dd(A, n):
    A = sorted(set(A))
    init = []
    for i, a in enumerate(A):
        if rank([A[j] for j in init] + [a]) > len(init): init.append(i)
        if len(init) == n: break
    rays = []
    for k in range(n):
        v = null1([A[init[j]] for j in range(n) if j != k], n)
        if dot(A[init[k]], v) < 0: v = tuple(-x for x in v)
        rays.append(v)
    done = list(init)
    for i in range(len(A)):
        if i in init: continue
        a = A[i]
        val = {r: dot(a, r) for r in rays}
        pos = [r for r in rays if val[r] > 0]; zer = [r for r in rays if val[r] == 0]; neg = [r for r in rays if val[r] < 0]
        if not neg:
            done.append(i); continue
        tight = {r: frozenset(j for j in done if dot(A[j], r) == 0) for r in rays}
        new = set()
        for p in pos:
            for q in neg:
                common = tight[p] & tight[q]
                if len(common) < n - 2: continue
                if any(t != p and t != q and common <= tight[t] for t in rays): continue
                if rank([A[j] for j in common]) != n - 2: continue
                ap, aq = val[p], val[q]
                w = tuple(ap * y - aq * x for x, y in zip(p, q)); g = 0
                for x in w: g = gcd(g, abs(x))
                new.add(tuple(x // g for x in w))
        rays = pos + zer + sorted(new)
        done.append(i)
    return rays

reps = {'half-cube': tuple([1] * m), 'root': tuple([2, 2] + [0] * (m - 2)), 'axis': tuple([3] + [0] * (m - 1))}
for name, s in reps.items():
    assert s in sites
    A = [tuple(a - b for a, b in zip(s, y)) for y in sites if y != s]
    rays = dd(A, m)
    assert all(dot(a, r) >= 0 for a in A for r in rays)
    mn = min(dot(x, y) for x, y in combinations(rays, 2))
    print('m=%d %s cone: %d extreme rays, min pairwise product %d' % (m, name, len(rays), mn), flush=True)
    assert mn >= 0, 'obtuse'
print('VERDICT PASS m=%d: %d nonobtuse cones' % (m, len(sites)))
