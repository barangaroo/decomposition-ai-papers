#!/usr/bin/env python3
"""Split of a row root type by the degrees of the columns outside the root, with exact LP pruning.  See SPLIT.md.
Setting: one degree pair (R,C) with column degrees 3 and 4.  Root type ty of a row of degree D: per root column j its degree k and the degrees t of its k-1 further rows.
VECTOR: for every inner row (degree d) the number c of degree-4 columns among its d-1 child columns; f = number of degree-4 columns among the 'far' columns.
A vector fixes the full root type (in the sense of rooted.types) of every root column, and the own column degrees of every inner row."""
import itertools
from collections import Counter
import numpy as np
from scipy.optimize import linprog
import bounds, nbhd_lp as L
from run_rooted import pairs, fmt

M, N, E, LINE = 28, 30, 101, 5
R, C = pairs(M, N, E)[LINE]
V, KEYS, h, A = L.model(R, C, M, N, E)
A = A.toarray().astype(int); h = [int(x) for x in h]; NV = len(V)
IDX = {(v[0], v[1], v[2]): i for i, v in enumerate(V) if v[0] != 'slack'}
NAME = {i: '%s %d %s' % (('row', 'col')[v[0]], v[1], fmt(v[2])) for i, v in enumerate(V) if v[0] != 'slack'}
BYNAME = {b: a for a, b in NAME.items()}
U = [max(h) if v[0] == 'slack' else max(M, N) for v in V]          # upper bounds: a slack is at most its cap, a count at most the number of rows or columns
OWN = [None if v[0] == 'slack' else (v[0], v[1], tuple(sorted(k for k, _ in v[2]))) for v in V]


def certificate(zero, lo, need):
    """Exact proof that no integer v has A v = h, v >= lo, v = 0 on zero, and #(rows of degree d with own column degrees o) >= x for (d,o):x in need.
    Returns (y, w) integers, w >= 0, or None.  With v = lo + u, 0 <= u <= U: y.(h - A lo) + w.(x - G lo) = or <= (y.A + w.G).u <= sum max(0, .) U."""
    if any(lo[i] > 0 for i in zero): return [], []
    G = np.array([[int(o is not None and o == (0,) + k) for o in OWN] for k in need], dtype=int).reshape(len(need), NV)
    lo = np.array(lo, dtype=int); b = np.array(h, dtype=int) - A @ lo; g = np.array(list(need.values()), dtype=int) - G @ lo
    live = [i for i in range(NV) if i not in zero]
    # maximise y.b + w.g  subject to  (y.A + w.G)_i <= 0 on live, -1 <= y <= 1, 0 <= w <= 1
    r = linprog(np.r_[-b, -g].astype(float), A_ub=np.hstack([A[:, live].T, G[:, live].T]).astype(float), b_ub=np.zeros(len(live)),
                bounds=[(-1, 1)] * len(b) + [(0, 1)] * len(g), method='highs')
    if r.status != 0 or r.fun > -1e-7: return None
    for s in (60, 1000, 10 ** 5, 10 ** 7):
        y = [int(round(x * s)) for x in r.x[:len(b)]]; w = [max(0, int(round(x * s))) for x in r.x[len(b):]]
        if check(zero, lo, need, y, w): return y, w
    return None


def check(zero, lo, need, y, w):
    if any(lo[i] > 0 for i in zero): return True
    lo = [int(x) for x in lo]; keys = list(need); lhs = 0; rhs = 0
    for a, c in zip(y, range(len(h))):
        if a: lhs += a * (h[c] - sum(int(A[c, i]) * lo[i] for i in range(NV) if lo[i]))
    for a, k in zip(w, keys):
        assert a >= 0
        if a: lhs += a * (need[k] - sum(lo[i] for i in range(NV) if OWN[i] == (0,) + k))
    ya = np.array(y, dtype=object); nz = [c for c in range(len(h)) if y[c]]
    for i in range(NV):
        if i in zero: continue
        q = sum(int(ya[c]) * int(A[c, i]) for c in nz) + sum(a for a, k in zip(w, keys) if OWN[i] == (0,) + k)
        if q > 0: rhs += q * U[i]
    return lhs > rhs


def killed_by_lp(i, zero):
    lo = [0] * NV; lo[i] = 1; return certificate(zero, lo, {}) is not None


def close(zero, log=None):
    """add every type whose count is 0 by an exact certificate, until nothing changes"""
    ch = True
    while ch:
        ch = False
        for i in NAME:
            if i not in zero and killed_by_lp(i, zero): zero.add(i); ch = True; log is not None and log.append(NAME[i])
    return zero


def vectors(ty, zero):
    """vectors not excluded: (per root column a tuple of (d,c) sorted), f.  Root columns of equal (k,t) are taken in non-decreasing order (names of columns are free)."""
    D = len(ty); four = Counter(C)[4] - sum(k == 4 for k, _ in ty); own = sorted(k for k, _ in ty); far = N - D - sum(d - 1 for _, t in ty for d in t); out = []; opt = []
    for k, t in ty:
        o = set(); rest = list(own); rest.remove(k)
        for c in itertools.product(*(range(d) for d in t)):
            p = tuple(sorted(zip(t, c)))
            i = IDX.get((1, k, tuple(sorted([(D, tuple(rest))] + [(d, tuple([3] * (d - 1 - q) + [4] * q)) for d, q in p]))))
            if i is not None and i not in zero: o.add((p, i))
        opt.append(sorted(o))
    root = IDX[0, D, ty]

    def rec(j, acc, used):
        if used > four: return
        if j == D:
            if four - used > far: return
            lo = [0] * NV; lo[root] = 1
            for _, i in acc: lo[i] += 1
            need = Counter((d, tuple(sorted([ty[a][0]] + [3] * (d - 1 - q) + [4] * q))) for a, (p, _) in enumerate(acc) for d, q in p); need[D, tuple(own)] += 1
            if certificate(zero, lo, need) is None: out.append((tuple(p for p, _ in acc), four - used))
            return
        for o in opt[j]:
            if j and ty[j] == ty[j - 1] and o[0] < acc[-1][0]: continue
            rec(j + 1, acc + [o], used + sum(q for _, q in o[0]))
    rec(0, [], 0)
    return out
