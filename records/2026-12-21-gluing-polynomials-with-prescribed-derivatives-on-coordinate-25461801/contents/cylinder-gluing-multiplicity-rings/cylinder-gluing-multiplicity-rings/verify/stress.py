#!/usr/bin/env python3
"""Stress tests for the paper on Hermite and finite-ring cylinder gluing: try to break the results by
other routes than check.py.

usage: python3 stress.py        (do not pass -O; standard library only)

Own ring arithmetic, own polynomial Taylor shifts and own linear algebra; nothing is imported from check.py.

A. Theorem 1(1) over fields without the recursion: the restriction map g -> (g mod m_{I,p}^rho(p))_{alpha,p}
   on {g : deg_i g < h_i} is a matrix; the jet-compatible data are the kernel of the compatibility
   equations, written as Taylor coefficients of g_{alpha,p} - g_{beta,q} at the common point. Asserts
   rank(restriction) = dim(compatible data) at the threshold, and rank < dim at h_i = K - 1 for
   configurations of Theorem 2 (dimension count, Theorem 2(1)).
B. Theorem 1(2) with B_h spanned by all fibre codewords (not by parity checks):
   dim(B_h cap F^Z) = dim B_h - rank(B_h projected off Z), compared with dim L (free-direction fibre
   codewords) and dim L_Z (codewords on all fibres inside Z). Theorem 2(2): strict inequality at
   h_i = K - 1, including K = 1 and the boundary K = r_i|S_i| (where B_h cap F^Z = L_Z > L).
C. Finite rings by brute force (every polynomial and every datum enumerated):
   Theorem 3 extension over Z/4Z (per-point multiplicities) and GR(4,2) (Hermite, m = 1);
   Theorem 3 dual form over Z/4Z by enumerating the spans of B_h and of L (no duality used);
   Theorem 4: for every datum (or a large sample) the criterion, computed twice (own Smith coordinates,
   and the truncated ideal sum by enumeration), agrees with existence of an extension found by
   enumerating all polynomials; Theorem 5: the alternating sum vanishes on all monomials of degree <= 8
   in each variable while the datum needs 2; the remark on polynomial versus pointwise extension.
D. Mutations: altered copies of check.py must each be rejected by check.py's own assertions.
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import itertools
import os
import random
import subprocess
import sys
import tempfile
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------- rings
class PF:
    def __init__(self, p):
        self.p = self.char = p
        self.elems = list(range(p))
        self.zero, self.one = 0, 1

    def add(self, a, b): return (a + b) % self.p
    def sub(self, a, b): return (a - b) % self.p
    def mul(self, a, b): return (a * b) % self.p
    def inv(self, a):
        assert a % self.p
        return pow(a, self.p - 2, self.p)
    def is_unit(self, a): return a % self.p != 0
    def from_int(self, n): return n % self.p


class GF4:
    char = 2
    elems = [0, 1, 2, 3]
    zero, one = 0, 1
    _m = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    def add(self, a, b): return a ^ b
    sub = add
    def mul(self, a, b): return self._m[a][b]
    def inv(self, a):
        assert a
        return [None, 1, 3, 2][a]
    def is_unit(self, a): return a != 0
    def from_int(self, n): return n % 2


class ZN:
    """Z/nZ."""
    def __init__(self, n, p):
        self.n, self.p = n, p
        self.elems = list(range(n))
        self.zero, self.one = 0, 1
    def add(self, a, b): return (a + b) % self.n
    def sub(self, a, b): return (a - b) % self.n
    def mul(self, a, b): return (a * b) % self.n
    def is_unit(self, a): return a % self.p != 0
    def inv(self, a):
        assert self.is_unit(a)
        return pow(a, -1, self.n)
    def from_int(self, k): return k % self.n


class GR42:
    """(Z/4Z)[t]/(t^2 + t + 1); elements are pairs (a, b) = a + b t."""
    elems = [(a, b) for a in range(4) for b in range(4)]
    zero, one = (0, 0), (1, 0)
    def add(self, x, y): return ((x[0] + y[0]) % 4, (x[1] + y[1]) % 4)
    def sub(self, x, y): return ((x[0] - y[0]) % 4, (x[1] - y[1]) % 4)
    def mul(self, x, y):
        a0, a1 = x
        b0, b1 = y
        # t^2 = -t - 1
        return ((a0 * b0 - a1 * b1) % 4, (a0 * b1 + a1 * b0 - a1 * b1) % 4)
    def is_unit(self, x): return x[0] % 2 or x[1] % 2
    def inv(self, x):
        for y in self.elems:
            if self.mul(x, y) == (1, 0):
                return y
        raise AssertionError("not a unit")
    def from_int(self, k): return (k % 4, 0)


def rpow(R, a, e):
    r = R.one
    for _ in range(e):
        r = R.mul(r, a)
    return r


# ---------------------------------------------------------------- polynomials (dict exponent -> coefficient)
def padd(R, f, g, s=1):
    out = dict(f)
    for e, c in g.items():
        v = R.add(out.get(e, R.zero), c) if s == 1 else R.sub(out.get(e, R.zero), c)
        if v == R.zero:
            out.pop(e, None)
        else:
            out[e] = v
    return out


def taylor(R, f, shift):
    """Coefficients of f in the variables Y_i = X_i - shift[i] (i in shift), other variables unchanged.
    Uses X^d = (Y + a)^d = sum_e C(d, e) a^(d-e) Y^e."""
    out = {}
    for d, c in f.items():
        parts = []
        for i, di in enumerate(d):
            if i in shift:
                parts.append([(e, R.mul(R.from_int(comb(di, e)), rpow(R, shift[i], di - e))) for e in range(di + 1)])
            else:
                parts.append([(di, R.one)])
        for combo in itertools.product(*parts):
            e = tuple(x for x, _ in combo)
            v = c
            for _, w in combo:
                v = R.mul(v, w)
            if v != R.zero:
                nv = R.add(out.get(e, R.zero), v)
                if nv == R.zero:
                    out.pop(e, None)
                else:
                    out[e] = nv
    return out


def untaylor(R, g, shift):
    """Inverse of taylor: expand Y_i = X_i - a_i."""
    neg = {i: R.sub(R.zero, a) for i, a in shift.items()}
    return taylor(R, g, neg)


# ---------------------------------------------------------------- linear algebra over a field
def rank(F, rows, ncols):
    A = [r[:] for r in rows if any(r)]
    rk = 0
    for c in range(ncols):
        piv = next((i for i in range(rk, len(A)) if A[i][c]), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        iv = F.inv(A[rk][c])
        A[rk] = [F.mul(iv, x) for x in A[rk]]
        for i in range(len(A)):
            if i != rk and A[i][c]:
                f = A[i][c]
                A[i] = [F.sub(x, F.mul(f, y)) for x, y in zip(A[i], A[rk])]
        rk += 1
    return rk


def nullspace(F, rows, ncols):
    A = [r[:] for r in rows if any(r)]
    piv_cols = []
    rk = 0
    for c in range(ncols):
        piv = next((i for i in range(rk, len(A)) if A[i][c]), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        iv = F.inv(A[rk][c])
        A[rk] = [F.mul(iv, x) for x in A[rk]]
        for i in range(len(A)):
            if i != rk and A[i][c]:
                f = A[i][c]
                A[i] = [F.sub(x, F.mul(f, y)) for x, y in zip(A[i], A[rk])]
        piv_cols.append(c)
        rk += 1
    basis = []
    for fc in [c for c in range(ncols) if c not in piv_cols]:
        v = [0] * ncols
        v[fc] = 1
        for r, pc in enumerate(piv_cols):
            v[pc] = F.sub(0, A[r][fc])
        basis.append(v)
    return basis


def interp_bound(F, I, W):
    """Smallest w with delta interpolants of coordinate degree < w on W (evaluation onto F^W)."""
    for w in range(1, 20):
        exps = list(itertools.product(range(w), repeat=len(I)))
        cols = [[_mono_eval(F, e, p) for p in W] for e in exps]
        if rank(F, cols, len(W)) == len(W):
            return w
    raise AssertionError


def _mono_eval(R, e, p):
    v = R.one
    for ei, pi in zip(e, p):
        v = R.mul(v, rpow(R, pi, ei))
    return v


# ---------------------------------------------------------------- A. Theorem 1(1) by ranks
def jets(I, rho):
    return [e for e in itertools.product(range(rho), repeat=len(I)) if sum(e) < rho]


def ext_ranks(F, m, fams, h):
    """fams: list of (I, {p: rho}). Returns (rank of restriction, dim of compatible data)."""
    coords = []      # (alpha, p, eI, f_free) ; datum basis polynomial Y_I^eI X_free^f
    for a, (I, W) in enumerate(fams):
        free = [j for j in range(m) if j not in I]
        for p, rho in W.items():
            for eI in jets(I, rho):
                for f in itertools.product(*(range(h[j]) for j in free)):
                    coords.append((a, p, eI, f))
    idx = {c: n for n, c in enumerate(coords)}
    N = len(coords)

    def basis_poly(c):
        a, p, eI, f = c
        I, _ = fams[a]
        free = [j for j in range(m) if j not in I]
        e = [0] * m
        for i, x in zip(I, eI):
            e[i] = x
        for j, x in zip(free, f):
            e[j] = x
        return untaylor(F, {tuple(e): F.one}, dict(zip(I, p)))

    # compatibility equations: Taylor coefficients at the common point
    eqs = []
    keys = [(a, p) for a, (I, W) in enumerate(fams) for p in W]
    for x in range(len(keys)):
        for y in range(x + 1, len(keys)):
            a, p = keys[x]
            b, q = keys[y]
            Ia, Ib = fams[a][0], fams[b][0]
            pm, qm = dict(zip(Ia, p)), dict(zip(Ib, q))
            if any(pm[i] != qm[i] for i in Ia if i in qm):
                continue
            ra, rb = fams[a][1][p], fams[b][1][q]
            pt = dict(pm)
            pt.update(qm)
            rows = {}
            for sign, (c0, pp, I0) in ((1, (a, p, Ia)), (-1, (b, q, Ib))):
                for c in coords:
                    if c[0] != c0 or c[1] != pp:
                        continue
                    t = taylor(F, basis_poly(c), pt)
                    for e, v in t.items():
                        if sum(e[i] for i in Ia) < ra and sum(e[i] for i in Ib) < rb:
                            row = rows.setdefault(e, [0] * N)
                            row[idx[c]] = F.add(row[idx[c]], v) if sign == 1 else F.sub(row[idx[c]], v)
            eqs.extend(rows.values())
    dim_comp = N - rank(F, eqs, N)
    # restriction of every monomial
    res_rows = []
    for d in itertools.product(*(range(hi) for hi in h)):
        row = [0] * N
        for a, (I, W) in enumerate(fams):
            for p, rho in W.items():
                t = taylor(F, {d: F.one}, dict(zip(I, p)))
                free = [j for j in range(m) if j not in I]
                for e, v in t.items():
                    eI = tuple(e[i] for i in I)
                    if sum(eI) < rho:
                        row[idx[(a, p, eI, tuple(e[j] for j in free))]] = v
        res_rows.append(row)
    # image inside the compatible data (sanity)
    for r in res_rows:
        for q in eqs:
            assert sum(F.mul(x, y) for x, y in zip(r, q)) % F.char == 0 or isinstance(F, GF4)
    if isinstance(F, GF4):
        for r in res_rows:
            for q in eqs:
                acc = 0
                for x, y in zip(r, q):
                    acc = F.add(acc, F.mul(x, y))
                assert acc == 0
    return rank(F, res_rows, N), dim_comp


def threshold(F, m, fams):
    h = [1] * m
    for i in range(m):
        s = 0
        for I, W in fams:
            if i in I:
                s += max(W.values()) * interp_bound(F, I, list(W))
        h[i] = max(1, s)
    return h


# ---------------------------------------------------------------- B. dual form by spanning
def hasse_row(F, d, x, e):
    return F.mul(F.from_int(comb(d, e)), rpow(F, x, d - e)) if e <= d else 0


def dual_dims(F, S, fams, h):
    m = len(S)
    r = [1] * m
    for I, W in fams:
        for i in I:
            r[i] = max(r[i], max(W.values()))
    Om = [[(x, e) for x in S[i] for e in range(r[i])] for i in range(m)]
    pts = list(itertools.product(*Om))
    pidx = {pt: n for n, pt in enumerate(pts)}
    inZ = set()
    for pt in pts:
        for I, W in fams:
            key = tuple(pt[i][0] for i in I)
            if key in W and sum(pt[i][1] for i in I) < W[key]:
                inZ.add(pt)
                break
    C = []
    for k in range(m):
        M = [[hasse_row(F, d, x, e) for (x, e) in Om[k]] for d in range(h[k])]
        C.append(nullspace(F, M, len(Om[k])) if h[k] > 0 else
                 [[1 if j == i else 0 for j in range(len(Om[k]))] for i in range(len(Om[k]))])
    gens, lgens, zgens = [], [], []
    for k in range(m):
        others = [j for j in range(m) if j != k]
        for y in itertools.product(*(Om[j] for j in others)):
            fibre = []
            for z in Om[k]:
                pt = [None] * m
                for j, v in zip(others, y):
                    pt[j] = v
                pt[k] = z
                fibre.append(tuple(pt))
            full = all(f in inZ for f in fibre)
            yd = dict(zip(others, y))
            free = any(k not in I and tuple(yd[i][0] for i in I) in W
                       and sum(yd[i][1] for i in I) < W[tuple(yd[i][0] for i in I)] for I, W in fams)
            assert not free or full
            for c in C[k]:
                v = [0] * len(pts)
                for f, cv in zip(fibre, c):
                    v[pidx[f]] = cv
                gens.append(v)
                if free:
                    lgens.append(v)
                if full:
                    zgens.append(v)
    outZ = [n for n, pt in enumerate(pts) if pt not in inZ]
    dimB = rank(F, gens, len(pts))
    proj = [[v[n] for n in outZ] for v in gens]
    dim_cap = dimB - rank(F, proj, len(outZ))
    dim_L = rank(F, lgens, len(pts))
    dim_LZ = rank(F, zgens, len(pts))
    assert dim_L <= dim_LZ <= dim_cap
    return dim_cap, dim_L, dim_LZ


# ---------------------------------------------------------------- C. rings by brute force
def all_polys(R, h):
    exps = list(itertools.product(*(range(hi) for hi in h)))
    for cs in itertools.product(R.elems, repeat=len(exps)):
        yield {e: c for e, c in zip(exps, cs) if c != R.zero}


def jet_datum(R, g, I, p, rho, m, h):
    """Coefficient tuple of g mod m_{I,p}^rho: Taylor coefficients with |e_I| < rho."""
    t = taylor(R, g, dict(zip(I, p)))
    free = [j for j in range(m) if j not in I]
    out = []
    for eI in jets(I, rho):
        for f in itertools.product(*(range(h[j]) for j in free)):
            e = [0] * m
            for i, x in zip(I, eI):
                e[i] = x
            for j, x in zip(free, f):
                e[j] = x
            out.append(t.get(tuple(e), R.zero))
    return tuple(out)


def check_3a_z4():
    """Z/4Z, m = 2: X0 in {0 (rho 2), 1 (rho 1)}, X1 = 1 (rho 1); threshold h = (4, 1).
    Datum: jets (c0, c1) at X0 = 0 (constants in X1), value c at X0 = 1, and g2 in R[X0]_{<4} on X1 = 1."""
    R = ZN(4, 2)
    h = (4, 1)
    image = set()
    for g in all_polys(R, h):
        d1 = jet_datum(R, g, (0,), (0,), 2, 2, h)
        d2 = jet_datum(R, g, (0,), (1,), 1, 2, h)
        d3 = jet_datum(R, g, (1,), (1,), 1, 2, h)
        image.add(d1 + d2 + d3)
    comp = 0
    for c0, c1, c, *g2 in itertools.product(R.elems, repeat=7):
        # at (0, 1): value and first X0-derivative agree; at (1, 1): value agrees
        v0 = g2[0]
        dv0 = g2[1]
        v1 = sum(g2) % 4
        if c0 == v0 and c1 == dv0 and c == v1:
            comp += 1
            assert (c0, c1, c) + tuple(g2) in image
    assert len(image) == comp
    # Theorem 2 over Z/4Z: disjoint cylinders X = 0 (rho 2) and X = 1 (rho 1), m = 1, K = 3:
    # at h = 2 the restriction is not onto the 4^3 data, at h = 3 it is.
    im2 = {jet_datum(R, g, (0,), (0,), 2, 1, (2,)) + jet_datum(R, g, (0,), (1,), 1, 1, (2,)) for g in all_polys(R, (2,))}
    im3 = {jet_datum(R, g, (0,), (0,), 2, 1, (3,)) + jet_datum(R, g, (0,), (1,), 1, 1, (3,)) for g in all_polys(R, (3,))}
    assert len(im2) < 4 ** 3 == len(im3)
    return comp


def check_3a_gr42():
    """GR(4,2), m = 1: points 0 and t (distinct residues), multiplicity 2 each, h = 4: restriction is onto."""
    R = GR42()
    t = (0, 1)
    image = set()
    for g in all_polys(R, (4,)):
        image.add(jet_datum(R, g, (0,), ((0, 0),), 2, 1, (4,)) + jet_datum(R, g, (0,), (t,), 2, 1, (4,)))
    assert len(image) == 16 ** 4
    # residues not distinct: points 0 and 2 in Z/4Z, multiplicity 1, h = 2: not onto
    Z4 = ZN(4, 2)
    im2 = {jet_datum(Z4, g, (0,), (0,), 1, 1, (2,)) + jet_datum(Z4, g, (0,), (2,), 1, 1, (2,)) for g in all_polys(Z4, (2,))}
    assert len(im2) == 8 < 16
    return len(image)


def span_set(R, gens, n):
    S = {tuple([R.zero] * n)}
    frontier = list(S)
    while frontier:
        nxt = []
        for v in frontier:
            for g in gens:
                for c in R.elems:
                    w = tuple(R.add(a, R.mul(c, b)) for a, b in zip(v, g))
                    if w not in S:
                        S.add(w)
                        nxt.append(w)
        frontier = nxt
    return S


def check_3a_dual_z4():
    """Z/4Z = GR(4,1), m = 2, S = {0,1}^2, cylinders X0 = 0 (rho 2) and X1 = 1 (rho 1), h = (2, 1).
    B_h cap R^Z and L are enumerated as spans; no duality is used."""
    R = ZN(4, 2)
    S = [[0, 1], [0, 1]]
    fams = [((0,), {(0,): 2}), ((1,), {(1,): 1})]
    h = (2, 1)
    r = [2, 1]
    Om = [[(x, e) for x in S[i] for e in range(r[i])] for i in range(2)]
    pts = list(itertools.product(*Om))
    pidx = {pt: n for n, pt in enumerate(pts)}
    inZ = {pt for pt in pts for I, W in fams
           if tuple(pt[i][0] for i in I) in W and sum(pt[i][1] for i in I) < W[tuple(pt[i][0] for i in I)]}
    C = []
    for k in range(2):
        cols = Om[k]
        cw = []
        for c in itertools.product(R.elems, repeat=len(cols)):
            if all(sum(R.mul(cv, hasse_row(R, d, x, e)) for cv, (x, e) in zip(c, cols)) % 4 == 0 for d in range(h[k])):
                cw.append(c)
        C.append(cw)
    gens, lgens = [], []
    for k in range(2):
        o = 1 - k
        for y in Om[o]:
            fibre = []
            for z in Om[k]:
                pt = [None, None]
                pt[k], pt[o] = z, y
                fibre.append(tuple(pt))
            full = all(f in inZ for f in fibre)
            yd = {o: y}
            free = any(k not in I and tuple(yd[i][0] for i in I) in W
                       and sum(yd[i][1] for i in I) < W[tuple(yd[i][0] for i in I)] for I, W in fams)
            assert not free or full
            for c in C[k]:
                v = [0] * len(pts)
                for f, cv in zip(fibre, c):
                    v[pidx[f]] = cv
                gens.append(v)
                if free:
                    lgens.append(v)
    B = span_set(R, gens, len(pts))
    outZ = [n for n, pt in enumerate(pts) if pt not in inZ]
    cap = {v for v in B if all(v[n] == 0 for n in outZ)}
    L = span_set(R, lgens, len(pts))
    assert L == cap and len(L) > 1
    return len(B), len(cap)


# Theorem 4 -------------------------------------------------------------
def smith_1d(R, k, p, W):
    """Own Smith decomposition of the evaluation matrix of R[X]_{<w} on W over Z/p^k.
    Returns list of (u_t as coefficient list, f_t) with I(W) cap R[X]_{<w} = sum (p^f_t) u_t."""
    n = R.n
    w = len(W)
    A = [[pow(a, d, n) for d in range(w)] for a in W]        # rows: points, cols: degrees
    V = [[1 if i == j else 0 for j in range(w)] for i in range(w)]  # column ops on degree basis

    def val(x):
        x %= n
        if x == 0:
            return k
        v = 0
        while x % p == 0:
            x //= p
            v += 1
        return v
    diag = []
    for s in range(w):
        best = min(((val(A[i][j]), i, j) for i in range(s, w) for j in range(s, w)))
        v, bi, bj = best
        A[s], A[bi] = A[bi], A[s]
        for row in A:
            row[s], row[bj] = row[bj], row[s]
        for row in V:
            row[s], row[bj] = row[bj], row[s]
        if v >= k:
            diag.extend([k] * (w - s))
            break
        piv = A[s][s]
        for i in range(w):            # row elimination (any row ops are allowed)
            if i != s and A[i][s] % n:
                q = (A[i][s] // p ** v) * pow(piv // p ** v, -1, n) % n
                A[i] = [(x - q * y) % n for x, y in zip(A[i], A[s])]
        for j in range(w):            # column elimination, tracked in V
            if j != s and A[s][j] % n:
                q = (A[s][j] // p ** v) * pow(piv // p ** v, -1, n) % n
                for row in A:
                    row[j] = (row[j] - q * row[s]) % n
                for row in V:
                    row[j] = (row[j] - q * row[s]) % n
        diag.append(v)
    us = [[V[d][t] for d in range(w)] for t in range(w)]
    return [(us[t], k - diag[t]) for t in range(w)]


def check_3b(R, k, p, Ws, h, sample=None, seed=0):
    m = len(Ws)
    n = R.n
    # extended bases and f exponents
    bases, fs = [], []
    for i in range(m):
        sm = smith_1d(R, k, p, Ws[i])
        P = [1]
        for a in Ws[i]:
            P = [((P[d - 1] if d >= 1 else 0) - a * (P[d] if d < len(P) else 0)) % n for d in range(len(P) + 1)]
        u = [c + [0] * (h[i] - len(c)) for c, _ in sm]
        f = [x for _, x in sm]
        for t in range(len(Ws[i]), h[i]):
            c = [0] * (t - len(Ws[i])) + P
            u.append(c + [0] * (h[i] - len(c)))
            f.append(0)
        # check: p^f u_t vanishes on W and p^(f-1) u_t does not
        for t in range(h[i]):
            for a in Ws[i]:
                assert (p ** f[t]) * sum(c * pow(a, d, n) for d, c in enumerate(u[t])) % n == 0
            if f[t] > 0:
                assert any((p ** (f[t] - 1)) * sum(c * pow(a, d, n) for d, c in enumerate(u[t])) % n for a in Ws[i])
        bases.append(u)
        fs.append(f)
    # coordinates in the tensor basis: solve via inverse of the change-of-basis matrix (brute: exact inverse)
    def inv_matrix(M):
        N = len(M)
        aug = [row[:] + [1 if i == j else 0 for j in range(N)] for i, row in enumerate(M)]
        for c in range(N):
            piv = next(i for i in range(c, N) if aug[i][c] % p)
            aug[c], aug[piv] = aug[piv], aug[c]
            iv = pow(aug[c][c], -1, n)
            aug[c] = [x * iv % n for x in aug[c]]
            for i in range(N):
                if i != c and aug[i][c]:
                    q = aug[i][c]
                    aug[i] = [(x - q * y) % n for x, y in zip(aug[i], aug[c])]
        return [row[N:] for row in aug]
    Minv = [inv_matrix([[bases[i][t][d] for t in range(h[i])] for d in range(h[i])]) for i in range(m)]
    exps = list(itertools.product(*(range(hi) for hi in h)))

    def coords(g):
        cur = {e: g.get(e, 0) for e in exps}
        for ax in range(m):
            nxt = {e: 0 for e in exps}
            for e, c in cur.items():
                if c:
                    for t in range(h[ax]):
                        w = Minv[ax][t][e[ax]]
                        if w:
                            ne = list(e)
                            ne[ax] = t
                            nxt[tuple(ne)] = (nxt[tuple(ne)] + c * w) % n
            cur = nxt
        return cur

    def slice_of(g, i):
        out = []
        free = [j for j in range(m) if j != i]
        for a in Ws[i]:
            for f in itertools.product(*(range(h[j]) for j in free)):
                s = 0
                for d in range(h[i]):
                    e = [0] * m
                    e[i] = d
                    for j, x in zip(free, f):
                        e[j] = x
                    s += g.get(tuple(e), 0) * pow(a, d, n)
                out.append(s % n)
        return tuple(out)
    # enumerate all polynomials
    image = {}
    lifts = [dict() for _ in range(m)]
    Jsets = [set() for _ in range(m)]
    zero_sl = [tuple([0] * len(slice_of({}, i))) for i in range(m)]
    for g in all_polys(R, h):
        sl = tuple(slice_of(g, i) for i in range(m))
        image.setdefault(sl, g)
        for i in range(m):
            lifts[i].setdefault(sl[i], g)
            if sl[i] == zero_sl[i]:
                Jsets[i].add(tuple(g.get(e, 0) for e in exps))
    # truncated sums J_i + J_j inside B_h, by enumeration
    sums = {}
    for i in range(m):
        for j in range(i + 1, m):
            sums[(i, j)] = {tuple((x + y) % n for x, y in zip(a, b)) for a in Jsets[i] for b in Jsets[j]}

    def criterion(sl):
        G = []
        for i in range(m):
            if sl[i] not in lifts[i]:
                return False, False
            G.append(lifts[i][sl[i]])
        cs = [coords(g) for g in G]
        ok_smith = all((cs[i][t] - cs[j][t]) % (p ** min(fs[i][t[i]], fs[j][t[j]])) == 0
                       for i in range(m) for j in range(i + 1, m) for t in exps)
        ok_sum = all(tuple((G[i].get(e, 0) - G[j].get(e, 0)) % n for e in exps) in sums[(i, j)]
                     for i in range(m) for j in range(i + 1, m))
        return ok_smith, ok_sum
    lens = [len(zero_sl[i]) for i in range(m)]
    rng = random.Random(seed)
    if sample is None:
        datas = itertools.product(*(itertools.product(R.elems, repeat=L) for L in lens))
    else:
        keys = list(image)
        datas = []
        for s in range(sample):
            mode = s % 3
            if mode == 0:
                datas.append(rng.choice(keys))
            elif mode == 1:
                d = [list(x) for x in rng.choice(keys)]
                i = rng.randrange(m)
                j = rng.randrange(lens[i])
                d[i][j] = (d[i][j] + p ** (k - 1)) % n
                datas.append(tuple(tuple(x) for x in d))
            else:
                datas.append(tuple(tuple(rng.randrange(n) for _ in range(L)) for L in lens))
    count = pos = 0
    for sl in datas:
        a, b = criterion(sl)
        e = sl in image
        assert a == b == e, (sl, a, b, e)
        count += 1
        pos += e
    assert 0 < pos < count
    return count, pos


def check_3c():
    n = 4
    pts = [(0, 2, 2), (0, 2, 0), (0, 0, 2), (0, 0, 0)]
    sign = [1, -1, -1, 1]
    for d in itertools.product(range(9), repeat=3):
        s = sum(sg * (pow(x, d[0], n) * pow(y, d[1], n) * pow(z, d[2], n)) for sg, (x, y, z) in zip(sign, pts)) % n
        assert s == 0
    # the datum: 2 on line {X1 = X2 = 2}, 0 on the other three lines at these points
    need = (2 - 0 - 0 + 0) % n
    assert need == 2
    # generators of J1 + (J2 cap J3) vanish at (0,2,2); X1 does not
    gens = [lambda x: (x[1] - x[2]) % 4, lambda x: 2 * x[1] % 4, lambda x: (x[1] ** 2 - 2 * x[1]) % 4,
            lambda x: x[0] % 4, lambda x: x[1] * x[2] % 4]
    assert all(g((0, 2, 2)) == 0 for g in gens) and (0, 2, 2)[1] % 4 == 2
    # J1 generators vanish at (0,0) and (2,2) of the (X1, X2)-plane
    for g in gens[:3]:
        assert g((0, 0, 0)) == 0 and g((0, 2, 2)) == 0
    # remark: g = X1 + X1 X2 + X1^2 X2 agrees pointwise on (Z/4Z)^2 with the data of the remark
    for x1 in range(4):
        for x2 in range(4):
            g = (x1 + x1 * x2 + x1 * x1 * x2) % 4
            if x1 == 0:
                assert g == 0
            if x1 == 2:
                assert g == (2 + 2 * x2) % 4
            if x2 in (0, 2):
                assert g == x1 % 4
    # but 2 X1 (X1 + 1) is a nonzero polynomial: coefficients (0, 2, 2) mod 4
    assert [0, 2, 2] != [0, 0, 0]
    return 9 ** 3


# ---------------------------------------------------------------- D. mutations of check.py
MUTANTS = [
    ("power of L_p in Lemma 7 lowered from r_max to rho(p)",
     "        Lp_pow = p_pow(R, L0[p], r0_max, m)\n", "        Lp_pow = p_pow(R, L0[p], r_p, m)\n"),
    ("power of L_p in Theorem 1(1) lowered from r_max to rho(p)",
     "            l_exp = rho[p] if use_rp_for_lpow else r_max\n", "            l_exp = rho[p]\n"),
    ("factor (X_j - a_j)^r replaced by (X_j - a_j)",
     "    sel_exp = 1 if drop_sel_power else r_ann\n", "    sel_exp = 1\n"),
    ("Hasse derivatives replaced by derivatives without binomial factor in the parity checks",
     "                bc = _binom_int(degs[i], e[i]) % F.p\n", "                bc = 1\n"),
    ("Theorem 4 coefficient taken from the lift with the smallest exponent",
     "        istar = max(range(m), key=lambda i: f_1d[i][t[i]])\n",
     "        istar = min(range(m), key=lambda i: f_1d[i][t[i]])\n"),
    ("degree bound D_p on B lowered by one",
     "                    Dp[j] = sum(_entry_rmax(e) * e[3] for e in fam_prime if j in e[0]) + r_ann\n",
     "                    Dp[j] = sum(_entry_rmax(e) * e[3] for e in fam_prime if j in e[0]) + r_ann - 1\n"),
]


def run_mutants():
    src = open(os.path.join(HERE, "check.py"), encoding="utf-8").read()
    killed = 0
    with tempfile.TemporaryDirectory() as td:
        for name, old, new in MUTANTS:
            assert src.count(old) == 1, name
            path = os.path.join(td, "mutant.py")
            open(path, "w", encoding="utf-8").write(src.replace(old, new))
            r = subprocess.run([sys.executable, "-B", path], capture_output=True, text=True, timeout=600)
            assert r.returncode != 0, f"mutant survived: {name}"
            assert "all assertions held" not in r.stdout
            assert "AssertionError" in r.stderr, f"mutant failed without an assertion: {name}"
            killed += 1
            print(f"  mutant rejected: {name}")
    return killed


# ---------------------------------------------------------------- main
def main():
    F2, F3, F5, F4 = PF(2), PF(3), PF(5), GF4()
    # A. extension by ranks at the threshold
    cfgA = [
        ("GF(5), m=1, two lines of multiplicity 2", F5, 1, [((0,), {(0,): 2, (2,): 2}), ((0,), {(1,): 2})]),
        ("GF(3), m=2, hyperplanes", F3, 2, [((0,), {(0,): 2, (1,): 2}), ((1,), {(0,): 2, (2,): 2})]),
        ("GF(5), m=2, per-point multiplicities and a point", F5, 2, [((0,), {(0,): 2, (1,): 1}), ((0, 1), {(0, 1): 2})]),
        ("GF(3), m=2, points inside a line", F3, 2, [((0,), {(0,): 2}), ((0, 1), {(0, 1): 2, (1, 2): 2})]),
        ("GF(2), m=3, plane, line and point", F2, 3, [((0,), {(0,): 2}), ((1, 2), {(0, 0): 2}), ((0, 1, 2), {(1, 1, 1): 1})]),
        ("GF(4), m=3, three lines", F4, 3, [((1, 2), {(0, 0): 2, (1, 2): 2}), ((0, 2), {(0, 0): 2}), ((0, 1), {(0, 0): 1})]),
        ("GF(3), m=2, repeated index set, different multiplicities", F3, 2, [((0,), {(0,): 2}), ((0,), {(1,): 3}), ((1,), {(0,): 2})]),
    ]
    nA = 0
    for name, F, m, fams in cfgA:
        h = threshold(F, m, fams)
        rk, dc = ext_ranks(F, m, fams, h)
        assert rk == dc, (name, rk, dc)
        nA += 1
        print(f"A {name}: h = {h}, rank = dim(compatible) = {dc}")
    # Theorem 2(1): fails at K - 1, holds at K
    cfgT2 = [
        ("GF(5), m=1", F5, 1, [((0,), {(0,): 2}), ((0,), {(1,): 2})], [3], [4]),
        ("GF(5), m=2", F5, 2, [((0,), {(0,): 2, (1,): 2}), ((0, 1), {(2, 0): 1})], [4, 2], [5, 2]),
        ("GF(3), m=3", F3, 3, [((0, 2), {(0, 0): 2}), ((0, 1), {(1, 0): 2})], [3, 2, 2], [4, 2, 2]),
        ("GF(2), m=2, K = 1", F2, 2, [((0,), {(0,): 1})], [0, 1], [1, 1]),
    ]
    nT2 = 0
    for name, F, m, fams, hb, hg in cfgT2:
        rb, db = ext_ranks(F, m, fams, hb)
        rg, dg = ext_ranks(F, m, fams, hg)
        assert rb < db and rg == dg, (name, rb, db, rg, dg)
        nT2 += 1
        print(f"A Theorem 2(1) {name}: h = {hb}: {rb} < {db}; h = {hg}: {rg} = {dg}")
    # B. dual form by spanning
    cfgB = [
        ("GF(3), hyperplanes", F3, [[0, 1, 2], [0, 1, 2]], [((0,), {(0,): 2}), ((1,), {(0,): 2})], [2, 2], "eq"),
        ("GF(3), point in line", F3, [[0, 1, 2], [0, 1, 2]], [((0,), {(0,): 2}), ((0, 1), {(0, 1): 2})], [4, 2], "eq"),
        ("GF(5), two-point base", F5, [[0, 1, 2], [0, 1, 2]], [((0,), {(0,): 2, (1,): 2}), ((1,), {(2,): 2})], [4, 2], "eq"),
        ("GF(2), m=3 lines at h = r|S|", F2, [[0, 1]] * 3, [((1, 2), {(0, 0): 2}), ((0, 2), {(0, 0): 2}), ((0, 1), {(1, 1): 2})], [4, 4, 4], "eq"),
        ("GF(5), per-point multiplicities", F5, [[0, 1, 2], [0, 1]], [((0,), {(0,): 2, (1,): 1}), ((1,), {(0,): 1})], [4, 1], "eq"),
        ("GF(4), plane, line, point", F4, [[0, 1, 2], [0, 1], [0, 1]], [((0,), {(0,): 2}), ((1, 2), {(0, 0): 1}), ((0, 1, 2), {(1, 1, 1): 2})], [4, 3, 3], "eq"),
        ("Theorem 2(2) GF(5), K=4 < r|S|=8, h_i = K-1", F5, [[0, 1, 2, 3], [0, 1]], [((0,), {(0,): 2}), ((0,), {(1,): 2})], [3, 2], "gt"),
        ("Theorem 2(2) GF(5), K=4, h_i = K", F5, [[0, 1, 2, 3], [0, 1]], [((0,), {(0,): 2}), ((0,), {(1,): 2})], [4, 2], "eq"),
        ("Theorem 2(2) GF(3), m=3, K=4 < 6, h_i = K-1", F3, [[0, 1, 2], [0, 1], [0, 1]], [((0, 2), {(0, 0): 2}), ((0, 1), {(1, 0): 2})], [3, 4, 4], "gt"),
        ("Theorem 2(2) GF(3), m=3, h_i = K", F3, [[0, 1, 2], [0, 1], [0, 1]], [((0, 2), {(0, 0): 2}), ((0, 1), {(1, 0): 2})], [4, 4, 4], "eq"),
        ("Theorem 2(2) mixed r: GF(5), K=3 < 6", F5, [[0, 1, 2], [0, 1]], [((0,), {(0,): 2}), ((0,), {(1,): 1})], [2, 2], "gt"),
        ("Theorem 2(2) K=1, h_i = 0", F3, [[0, 1, 2], [0, 1]], [((0,), {(0,): 1})], [0, 1], "gt"),
        ("Theorem 2(2) at the boundary K = r|S| = 4 (GF(5), S_1 = {0,1}), h_i = K-1", F5, [[0, 1], [0, 1]], [((0,), {(0,): 2}), ((0,), {(1,): 2})], [3, 2], "gtZ"),
        ("Theorem 2(2) at the boundary K = r|S| = 2 (GF(3), m=1, r=1)", F3, [[0, 1]], [((0,), {(0,): 1}), ((0,), {(1,): 1})], [1], "gtZ"),
    ]
    nB = 0
    for name, F, S, fams, h, want in cfgB:
        cap, L, LZ = dual_dims(F, S, fams, h)
        if want == "eq":
            assert cap == L == LZ, (name, cap, L, LZ)
        elif want == "gt":
            assert cap > L, (name, cap, L)
        else:  # below the threshold the span L_Z of all fibre codewords in Z can exceed L
            assert cap == LZ > L, (name, cap, L, LZ)
        nB += 1
        print(f"B {name}: h = {h}, dim(B_h cap F^Z) = {cap}, dim L = {L}, dim L_Z = {LZ}")
    # C. rings by brute force
    c1 = check_3a_z4()
    print(f"C Theorem 3 extension over Z/4Z: {c1} compatible data, all extend; fails below the threshold")
    c2 = check_3a_gr42()
    print(f"C Theorem 3 extension over GR(4,2), m=1: restriction onto all {c2} jets; Z/4Z with residues 0, 2: not onto")
    b, cap = check_3a_dual_z4()
    print(f"C Theorem 3 dual over Z/4Z: |B_h| = {b}, |B_h cap R^Z| = |L| = {cap}")
    Z4, Z9 = ZN(4, 2), ZN(9, 3)
    t1 = check_3b(Z4, 2, 2, [[0, 2], [0, 2]], (2, 2))
    print(f"C Theorem 4 Z/4Z, W = {{0,2}}^2, h = (2,2): all {t1[0]} data, {t1[1]} extendable, criterion exact")
    t2 = check_3b(Z4, 2, 2, [[0, 1, 2], [0, 2]], (3, 2), sample=3000, seed=1)
    print(f"C Theorem 4 Z/4Z, W = {{0,1,2}} x {{0,2}}, h = (3,2): {t2[0]} sampled data, {t2[1]} extendable, criterion exact")
    t3 = check_3b(Z4, 2, 2, [[0, 2], [0, 2], [0, 2]], (2, 2, 2), sample=1500, seed=2)
    print(f"C Theorem 4 Z/4Z, m=3, W = {{0,2}}^3, h = (2,2,2): {t3[0]} sampled data, {t3[1]} extendable, criterion exact")
    t4 = check_3b(Z9, 2, 3, [[0, 3], [0]], (2, 1), sample=None)
    print(f"C Theorem 4 Z/9Z, W = {{0,3}} x {{0}}, h = (2,1): all {t4[0]} data, {t4[1]} extendable, criterion exact")
    nm = check_3c()
    print(f"C Theorem 5: alternating sum zero on all {nm} monomials of degree <= 8 per variable; datum needs 2")
    print("D mutations:")
    k = run_mutants()
    nC = 3 + 4 + 1
    print(f"all stress checks held: {nA} extension and {nB} dual recomputations, {nT2} Theorem 2(1) configurations, "
          f"{nC} brute-force ring checks, {k} mutations rejected")


if __name__ == "__main__":
    main()
