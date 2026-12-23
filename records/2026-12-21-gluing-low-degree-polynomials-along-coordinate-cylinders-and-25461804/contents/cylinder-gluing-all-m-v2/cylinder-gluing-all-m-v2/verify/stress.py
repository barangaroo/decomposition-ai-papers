#!/usr/bin/env python3
"""Stress tests for the paper (version 2): try to break the results by other routes.

usage: python3 stress.py        (do not pass -O)

1. Independent recomputation of Theorem 1(1). No recursion: for each configuration the restriction
   map from {g : deg_i g < h_i} to cylinder data is written as a matrix, the space of polynomially
   compatible cylinder data is written as the kernel of the compatibility equations, and the
   script asserts rank(restriction) = dim(compatible data). Own field arithmetic and own linear algebra.
2. Independent recomputation of Theorem 1(2): dim(B_h cap F^Z) = dim B_h + |Z| - dim(B_h + F^Z), with
   B_h spanned by all line codewords (a different route from the parity checks used in check.py),
   compared with the dimension of the span of the free-direction line codewords in the cylinders.
3. Boundary cases: random configurations of Theorem 2 fail at h_i = K - 1 and pass at h_i = K
   (other h_j = |S_j|); K = 1 (h_i = 0); m = 1; |S_i| = 1; a repeated subset; overlapping bases.
4. Corollary 3: kappa_m recomputed by enumerating the subsets of step (III) (no binomial coefficients), K''_m
   (version 1) and K'_m (the manuscript) by closed forms; all compared with check.py's table.
4b. Theorem 9: the formula evaluated pointwise on skew12 and skew18 (restrictions at every point of every line;
   degree bound on random lines by finite differences), and the least uniform extension degrees recomputed from
   the coefficients of the restrictions (flats.py uses point values), compared with flats.py.
4c. Lemma 7 on random polynomials, with GF(p^D) implemented separately (polynomials modulo an irreducible).
5. Mutations: thirteen, each rejected by an assertion: four in the recursion of Lemma 4 / Theorem 1(1) and one in
   the parity weights (altered copies of check.py), the weaker threshold max_alpha w_alpha on a Theorem 2
   configuration, two in the recursion for kappa_m (check.py), three in Theorem 9 (flats.py) and two in
   Lemma 7 (charp.py).
"""
from __future__ import annotations

import itertools
import json
import os
import random
import subprocess
import sys
import time
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------- fields: prime fields and GF(4) = F2[t]/(t^2+t+1) ----------
class PF:
    def __init__(self, p):
        self.q = p
        self.p = p
        self.elems = list(range(p))

    def add(self, a, b):
        return (a + b) % self.p

    def sub(self, a, b):
        return (a - b) % self.p

    def mul(self, a, b):
        return (a * b) % self.p

    def inv(self, a):
        assert a % self.p
        return pow(a, self.p - 2, self.p)


class GF4:
    q = 4
    elems = [0, 1, 2, 3]
    _mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]

    def add(self, a, b):
        return a ^ b

    sub = add

    def mul(self, a, b):
        return self._mul[a][b]

    def inv(self, a):
        assert a
        return [None, 1, 3, 2][a]


def fpow(F, a, e):
    r = 1
    for _ in range(e):
        r = F.mul(r, a)
    return r


def rank(F, rows, ncols):
    A = [list(r) for r in rows]
    rk = 0
    for c in range(ncols):
        piv = None
        for i in range(rk, len(A)):
            if A[i][c]:
                piv = i
                break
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


# ---------- interpolation bound of a base W in S_I ----------
def interp_bound(F, W):
    """Least w >= 1 such that monomials with all exponents < w restrict onto F^W."""
    if not W:
        return 0
    k = len(W[0])
    w = 1
    while True:
        mons = list(itertools.product(range(w), repeat=k))
        rows = [[_mono(F, p, e) for e in mons] for p in W]
        if rank(F, rows, len(mons)) == len(W):
            return w
        w += 1


def _mono(F, pt, e):
    v = 1
    for x, d in zip(pt, e):
        v = F.mul(v, fpow(F, x, d))
    return v


# ---------- Theorem 1(1) by dimensions ----------
def extension_holds(F, m, fams, h):
    """fams: list of (I tuple, W list). Returns (rank of restriction map, dim of compatible data)."""
    fams = [(I, W) for I, W in fams if W]
    gmons = list(itertools.product(*[range(hi) for hi in h]))           # monomials of g
    # coordinates of the data space: (alpha, p, exponent tuple on free variables)
    coords = []
    free = []
    for a, (I, W) in enumerate(fams):
        fr = [j for j in range(m) if j not in I]
        free.append(fr)
        for p in W:
            for e in itertools.product(*[range(h[j]) for j in fr]):
                coords.append((a, p, e))
    if not coords:
        return 0, 0
    cidx = {c: k for k, c in enumerate(coords)}
    # restriction matrix: column per monomial of g, row per data coordinate (transposed for rank)
    cols = []
    for gm in gmons:
        vec = [0] * len(coords)
        for a, (I, W) in enumerate(fams):
            fr = free[a]
            e = tuple(gm[j] for j in fr)
            for p in W:
                coef = 1
                for j, x in zip(I, p):
                    coef = F.mul(coef, fpow(F, x, gm[j]))
                vec[cidx[(a, p, e)]] = F.add(vec[cidx[(a, p, e)]], coef)
        cols.append(vec)
    r_img = rank(F, cols, len(coords))
    # compatibility equations: for alpha < beta, p in W_alpha, q in W_beta agreeing on I_a & I_b,
    # g_{a,p}|_{X_{I_b \ I_a} = q} == g_{b,q}|_{X_{I_a \ I_b} = p} as polynomials in the remaining variables.
    eqs = []
    for a, b in itertools.combinations(range(len(fams)), 2):
        Ia, Wa = fams[a]
        Ib, Wb = fams[b]
        rest = [j for j in range(m) if j not in Ia and j not in Ib]
        for p in Wa:
            pm = dict(zip(Ia, p))
            for q in Wb:
                qm = dict(zip(Ib, q))
                if any(pm[j] != qm[j] for j in Ia if j in qm):
                    continue
                for er in itertools.product(*[range(h[j]) for j in rest]):
                    row = [0] * len(coords)
                    erm = dict(zip(rest, er))
                    for (aa, pp, e), k in cidx.items():
                        if aa == a and pp == p:
                            em = dict(zip(free[a], e))
                            if all(em[j] == erm[j] for j in rest):
                                c = 1
                                for j in free[a]:
                                    if j in qm:
                                        c = F.mul(c, fpow(F, qm[j], em[j]))
                                row[k] = F.add(row[k], c)
                        elif aa == b and pp == q:
                            em = dict(zip(free[b], e))
                            if all(em[j] == erm[j] for j in rest):
                                c = 1
                                for j in free[b]:
                                    if j in pm:
                                        c = F.mul(c, fpow(F, pm[j], em[j]))
                                row[k] = F.sub(row[k], c)
                    if any(row):
                        eqs.append(row)
    dim_comp = len(coords) - (rank(F, eqs, len(coords)) if eqs else 0)
    return r_img, dim_comp


# ---------- Theorem 1(2) by spanning B_h ----------
def dual_dims(F, S, fams, h, D=None):
    m = len(S)
    fams = [(I, W) for I, W in fams if W]
    G = list(itertools.product(*S))
    gi = {x: k for k, x in enumerate(G)}
    Z = set()
    for I, W in fams:
        for p in W:
            pm = dict(zip(I, p))
            for x in G:
                if all(x[j] == pm[j] for j in I):
                    Z.add(x)
    Dm = D or [{x: 1 for x in S[i]} for i in range(m)]

    def line_words(i, rest_pt):
        """All codewords of C_i = D_i RS(S_i, n_i - h_i) on the direction-i line through rest_pt."""
        out = []
        for d in range(len(S[i]) - h[i]):
            v = [0] * len(G)
            for x in S[i]:
                pt = list(rest_pt)
                pt[i] = x
                v[gi[tuple(pt)]] = F.mul(Dm[i][x], fpow(F, x, d))
            out.append(v)
        return out

    Bgen = []
    for i in range(m):
        for x in G:
            if x[i] == S[i][0]:
                Bgen += line_words(i, x)
    dimB = rank(F, Bgen, len(G))
    FZ = [[1 if k == gi[z] else 0 for k in range(len(G))] for z in Z]
    dim_sum = rank(F, Bgen + FZ, len(G))
    dim_cap = dimB + len(Z) - dim_sum
    Lgen = []
    for I, W in fams:
        for p in W:
            pm = dict(zip(I, p))
            for i in range(m):
                if i in I:
                    continue
                for x in G:
                    if x[i] == S[i][0] and all(x[j] == pm[j] for j in I):
                        Lgen += line_words(i, x)
    dimL = rank(F, Lgen, len(G)) if Lgen else 0
    return dim_cap, dimL, len(Z)


def threshold(m, fams_w, floor=1):
    return [max(floor, sum(w for I, w in fams_w if i in I)) for i in range(m)]


def random_config(rng, F, m, nS, nfam, maxpts):
    S = [sorted(rng.sample(F.elems, nS)) for _ in range(m)]
    allI = [I for r in range(1, m + 1) for I in itertools.combinations(range(m), r)]
    fams = []
    for _ in range(nfam):
        I = rng.choice(allI)
        pts = list(itertools.product(*[S[j] for j in I]))
        W = rng.sample(pts, rng.randint(1, min(maxpts, len(pts))))
        fams.append((I, sorted(W)))
    return S, fams


def theorem5_config(m, i, subsets, ws, S):
    a = S[i][:sum(ws)]
    fams, pos = [], 0
    for I, w in zip(subsets, ws):
        fams.append((I, [tuple(x if j == i else S[j][0] for j in I) for x in a[pos:pos + w]]))
        pos += w
    return fams


# ---------- independent checks for Section 5 (disjoint affine flats), pointwise and by coefficients ----------
def solve_pf(p, A, b):
    """One solution of A x = b over GF(p) (own elimination), or None."""
    n = len(A[0])
    M = [list(r) + [bi % p] for r, bi in zip(A, b)]
    piv, r = [], 0
    for c in range(n):
        i = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if i is None:
            continue
        M[r], M[i] = M[i], M[r]
        iv = pow(M[r][c], p - 2, p)
        M[r] = [x * iv % p for x in M[r]]
        for i2 in range(len(M)):
            if i2 != r and M[i2][c] % p:
                f = M[i2][c]
                M[i2] = [(x - f * y) % p for x, y in zip(M[i2], M[r])]
        piv.append(c)
        r += 1
    if any(all(x == 0 for x in row[:n]) and row[n] for row in M):
        return None
    x = [0] * n
    for row, c in zip(M, piv):
        x[c] = row[n]
    return x


def skew_lines(name):
    """The arrangements skew12 and skew18 of the paper, spelled as lists of lines (base, direction, family,
    quotient functionals) independently of flats.py."""
    p = 101
    tri = [(a, b) for a in range(3) for b in range(3 - a)]
    # family x: lines (t, y, z) with (y, z) = (a, 2a + 3b); family d: direction (1,1,1) with (x - z, y - z) = (a, 10 + 3a + 4b)
    fx = [((0, a, (2 * a + 3 * b) % p), (1, 0, 0)) for a, b in tri]
    fd = [((a, (10 + 3 * a + 4 * b) % p, 0), (1, 1, 1)) for a, b in tri]
    fy = [((a, 0, (20 + a + 3 * b) % p), (0, 1, 0)) for a, b in tri]
    fd2 = [(((50 + a) % p, (10 + 3 * a + 4 * b) % p, 0), (1, 1, 1)) for a, b in tri]
    qx = [(0, 1, 0), (0, 0, 1)]
    qy = [(1, 0, 0), (0, 0, 1)]
    qd = [(1, 0, -1), (0, 1, -1)]
    if name == "skew12":
        return p, [(fx, qx), (fd, qd)]
    return p, [(fx, qx), (fy, qy), (fd2, qd)]


def lin(c, x, p):
    return sum(ci * xi for ci, xi in zip(c, x)) % p


def theorem9_pointwise(name, t, rng):
    """Theorem 9's formula evaluated pointwise; asserts G = g on every point of every line, and that G has
    degree <= t + W_tot - 1 on random lines (forward differences of order bound + 1 vanish)."""
    p, fams = skew_lines(name)
    w = 3
    monos2 = [(i, j) for i in range(w) for j in range(w - i)]
    fam_data = []
    for lines, q in fams:
        qpts = [(lin(q[0], b, p), lin(q[1], b, p)) for b, _ in lines]
        A = [[pow(u, i, p) * pow(v, j, p) % p for i, j in monos2] for u, v in qpts]
        coef = [solve_pf(p, A, [int(k == l) for l in range(len(qpts))]) for k in range(len(qpts))]
        assert all(c is not None for c in coef)
        fam_data.append((lines, q, coef))

    def L(fi, k, x):
        lines, q, coef = fam_data[fi]
        u, v = lin(q[0], x, p), lin(q[1], x, p)
        return sum(c * pow(u, i, p) * pow(v, j, p) for c, (i, j) in zip(coef[k], monos2)) % p

    seps = {}
    for fa, (la, _, _) in enumerate(fam_data):
        for ka, (ba, va) in enumerate(la):
            for fb, (lb, _, _) in enumerate(fam_data):
                if fb == fa:
                    continue
                for kb, (bb, vb) in enumerate(lb):
                    # c0 + c.x : c.va = 0, c.vb = 0, value 0 at ba, 1 at bb
                    A = [[0] + list(va), [0] + list(vb), [1] + list(ba), [1] + list(bb)]
                    sol = solve_pf(p, A, [0, 0, 0, 1])
                    assert sol is not None
                    seps[(fa, ka, fb, kb)] = sol

    def E(fa, ka, x):
        val = L(fa, ka, x)
        for fb, (lb, _, _) in enumerate(fam_data):
            if fb == fa:
                continue
            S = 1
            for kb in range(len(lb)):
                c = seps[(fa, ka, fb, kb)]
                S -= (c[0] + lin(c[1:], x, p)) * L(fb, kb, x)
            val = val * S % p
        return val

    keys = [(fa, ka) for fa, (la, _, _) in enumerate(fam_data) for ka in range(len(la))]
    monos3 = [e for e in itertools.product(range(t + 1), repeat=3) if sum(e) <= t]
    data = {k: [rng.randrange(p) for _ in monos3] for k in keys}

    def g(k, x):
        return sum(c * pow(x[0], e[0], p) * pow(x[1], e[1], p) * pow(x[2], e[2], p) for c, e in zip(data[k], monos3)) % p

    def G(x):
        return sum(g(k, x) * E(k[0], k[1], x) for k in keys) % p

    for fa, ka in keys:
        b, v = fam_data[fa][0][ka]
        for lam in range(p):
            x = tuple((bi + lam * vi) % p for bi, vi in zip(b, v))
            assert G(x) == g((fa, ka), x), (name, t, fa, ka, lam)
    bound = t + 3 * len(fam_data) - 1
    for _ in range(6):
        b = [rng.randrange(p) for _ in range(3)]
        v = [rng.randrange(p) for _ in range(3)]
        vals = [G(tuple((bi + lam * vi) % p for bi, vi in zip(b, v))) for lam in range(p)]
        for _ in range(bound + 1):
            vals = [(vals[i + 1] - vals[i]) % p for i in range(len(vals) - 1)]
        assert not any(vals), (name, t, "degree on a line exceeds the bound")
    return len(keys)


def least_degree_by_coefficients(name, t, kmax=20):
    """Smallest k with: every datum of degree <= t on the lines extends to total degree <= k. Formal
    restriction: coefficients in the line parameter of the composed monomials."""
    p, fams = skew_lines(name)
    lines = [bv for lines_, _ in fams for bv in lines_]
    for k in range(t, kmax + 1):
        monos = [e for e in itertools.product(range(k + 1), repeat=3) if sum(e) <= k]
        rows = [[0] * len(monos) for _ in range(len(lines) * (k + 1))]
        for li, (b, v) in enumerate(lines):
            for ci, e in enumerate(monos):
                poly = [1]                              # coefficients in lambda
                for i in range(3):
                    for _ in range(e[i]):
                        new = [0] * (len(poly) + 1)
                        for d, c in enumerate(poly):
                            new[d] = (new[d] + c * b[i]) % p
                            new[d + 1] = (new[d + 1] + c * v[i]) % p
                        poly = new
                for d, c in enumerate(poly):
                    rows[li * (k + 1) + d][ci] = c
        F = PF(p)
        r0 = rank(F, rows, len(monos))
        aug = [list(r) for r in rows]
        for li in range(len(lines)):
            for d in range(t + 1):
                for rr in range(len(rows)):
                    aug[rr].append(int(rr == li * (k + 1) + d))
        if rank(F, aug, len(aug[0])) == r0:
            return k
    return None


def lemma7_random(rng, n):
    """Lemma 7 on random polynomials, with GF(p^D) as polynomials modulo an irreducible (own arithmetic)."""
    from math import gcd as _g

    def pm(a, b, mod, p):
        r = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
        D = len(mod) - 1
        for i in range(len(r) - 1, D - 1, -1):
            c = r[i]
            if c:
                for j in range(D + 1):
                    r[i - D + j] = (r[i - D + j] - c * mod[j]) % p
        r = (r + [0] * D)[:D]
        return tuple(r)

    def ppow(a, e, mod, p):
        D = len(mod) - 1
        out, base = tuple([1] + [0] * (D - 1)), a
        while e:
            if e & 1:
                out = pm(out, base, mod, p)
            base = pm(base, base, mod, p)
            e >>= 1
        return out

    def irreducible(p, D):
        for tail in itertools.product(range(p), repeat=D):
            mod = list(tail) + [1]
            if tail[0] == 0:
                continue
            x = tuple([0, 1] + [0] * (D - 2))
            ok = ppow(x, p ** D, mod, p) == x
            for k in range(1, D):
                if D % k == 0 and ppow(x, p ** k, mod, p) == x:
                    ok = False
            if ok:
                return mod
        raise RuntimeError

    done = 0
    for p, f, ms, D in [(3, 1, (1, 2), 2), (3, 1, (2, 3), 6), (5, 1, (1, 2), 2), (2, 2, (1, 3), 6), (7, 1, (1, 2), 2),
                        (3, 2, (1, 2), 4), (2, 1, (1, 2, 3), 6)]:
        mod = irreducible(p, D)
        zero = tuple([0] * D)
        add = lambda a, b: tuple((x + y) % p for x, y in zip(a, b))
        allel = list(itertools.product(range(p), repeat=D))
        subs = [[a for a in allel if ppow(a, p ** (f * mi), mod, p) == a] for mi in ms]
        r = len(ms)
        for _ in range(n):
            j = rng.randrange(r)
            Fp = {}
            for _ in range(rng.randint(1, 4)):
                ex = [rng.choice([0, 1, 2, p, 2 * p, p * p]) for _ in range(r)]
                Fp[tuple(ex)] = tuple(rng.randrange(p) for _ in range(D))
            Fp = {e: c for e, c in Fp.items() if any(c)}
            if not any(e[j] for e in Fp):
                continue
            u = []
            for i in range(r):
                exps = [e[i] for e in Fp if e[i]]
                ui = 0
                while exps and all(x % p ** (ui + 1) == 0 for x in exps):
                    ui += 1
                u.append(ui)
            v = [0 if i == j else ((u[i] - u[j]) % f or f) for i in range(r)]
            M = f
            for mi in ms:
                M = M * mi // _g(M, mi)
            e_ = next(c for c in range(M * f) if all((c - u[i] + v[i]) % (f * ms[i]) == 0 for i in range(r)))
            sig = lambda c: ppow(c, p ** ((D - e_ % D) % D), mod, p) if any(c) else c
            Gp = {tuple(e[i] // p ** u[i] for i in range(r)): c for e, c in Fp.items()}
            R = {tuple(e[i] * p ** v[i] for i in range(r)): sig(c) for e, c in Gp.items()}
            dG = {}
            for e, c in Gp.items():
                if e[j] % p:
                    ne = list(e)
                    ne[j] -= 1
                    dG[tuple(ne)] = tuple(x * e[j] % p for x in c)
            b = {tuple(e[i] * p ** u[i] for i in range(r)): c for e, c in dG.items()}
            assert b, "b_j = 0"
            dR = {}
            for e, c in R.items():
                for i in range(r):
                    if i != j:
                        assert e[i] % p == 0          # (b): every X_i-exponent of R_j is divisible by p
                if e[j] % p:
                    ne = list(e)
                    ne[j] -= 1
                    dR[tuple(ne)] = tuple(x * e[j] % p for x in c)

            def evp(P_, x):
                s = zero
                for e, c in P_.items():
                    t_ = c
                    for xi, ei in zip(x, e):
                        if ei:
                            t_ = pm(t_, ppow(xi, ei, mod, p), mod, p)
                    s = add(s, t_)
                return s
            pts = list(itertools.product(*subs))
            for x in rng.sample(pts, min(len(pts), 150)):
                assert evp(R, x) == sig(evp(Fp, x))
                assert evp(dR, x) == sig(evp(b, x))
            done += 1
    return done


def main():
    t0 = time.time()
    rng = random.Random(1219)
    fields = [("GF(2)", PF(2)), ("GF(3)", PF(3)), ("GF(4)", GF4()), ("GF(5)", PF(5)), ("GF(7)", PF(7))]
    counts = {}

    # 1 + 2. random configurations at the threshold
    n_ext = n_dual = 0
    for name, F in fields:
        for _ in range(40):
            m = rng.choice([1, 2, 2, 3, 3])
            nS = rng.randint(1, min(F.q, 4))
            S, fams = random_config(rng, F, m, nS, rng.randint(1, 3), 3)
            fw = [(I, interp_bound(F, W)) for I, W in fams]
            h = threshold(m, fw)
            if max(h) <= 5:
                r_img, d_comp = extension_holds(F, m, fams, h)
                assert r_img == d_comp, ("Theorem 1(1) failed", name, S, fams, h, r_img, d_comp)
                n_ext += 1
            if all(h[i] <= len(S[i]) for i in range(m)):
                D = [{x: rng.choice([y for y in F.elems if y]) for x in S[i]} for i in range(m)]
                cap, dl, _ = dual_dims(F, S, fams, h, D)
                assert cap == dl, ("Theorem 1(2) failed", name, S, fams, h, cap, dl)
                n_dual += 1
    # a repeated subset with overlapping bases, and m = 4 point + flats
    F = PF(5)
    S = [[0, 1, 2, 3]] * 3
    fams = [((0, 1), [(0, 0), (1, 1)]), ((0, 1), [(1, 1), (2, 0)]), ((2,), [(3,)]), ((0, 1, 2), [(2, 2, 2)])]
    h = threshold(3, [(I, interp_bound(F, W)) for I, W in fams])
    r_img, d_comp = extension_holds(F, 3, fams, h)
    assert r_img == d_comp
    cap, dl, _ = dual_dims(F, S, fams, h)
    assert cap == dl
    F = PF(3)
    S = [[0, 1, 2]] * 4
    fams = [((0,), [(0,)]), ((1, 2), [(0, 1)]), ((0, 1, 2, 3), [(1, 2, 2, 1)])]
    h = threshold(4, [(I, interp_bound(F, W)) for I, W in fams])
    cap, dl, _ = dual_dims(F, S, fams, h)
    assert cap == dl
    n_ext += 1
    n_dual += 2
    counts["random_extension"] = n_ext
    counts["random_dual"] = n_dual

    # 3. Theorem 2 boundary: fails at K-1, holds at K
    n5 = 0
    for name, F in fields[1:]:
        for _ in range(10):
            m = rng.choice([1, 2, 3])
            i = rng.randrange(m)
            nS = min(F.q, 5)
            S = [list(F.elems[:nS])] * m
            withi = [I for r in range(1, m + 1) for I in itertools.combinations(range(m), r) if i in I]
            k = rng.randint(1, 3)
            subsets = [rng.choice(withi) for _ in range(k)]
            ws = [rng.randint(1, 2) for _ in range(k)]
            if sum(ws) > nS:
                continue
            fams = theorem5_config(m, i, subsets, ws, S)
            for (I, W), w in zip(fams, ws):
                assert interp_bound(F, W) == w
            K = sum(ws)
            hb = [K - 1 if j == i else nS for j in range(m)]
            hg = [K if j == i else nS for j in range(m)]
            r1, d1 = extension_holds(F, m, fams, hb)
            assert r1 < d1, ("Theorem 2 configuration extends below threshold", m, i, subsets, ws)
            r2, d2 = extension_holds(F, m, fams, hg)
            assert r2 == d2
            if K >= 2:
                c1, l1, _ = dual_dims(F, S, fams, hb)
                assert c1 > l1
                c2, l2, _ = dual_dims(F, S, fams, hg)
                assert c2 == l2
            n5 += 1
    # K = 1 (h_i = 0 is outside Theorem 1) and |S_i| = 1
    F = PF(2)
    S = [[1], [0, 1]]
    fams = [((0,), [(1,)])]
    r, d = extension_holds(F, 2, fams, [0, 2])
    assert r < d          # nonzero data cannot be matched by g = 0
    r, d = extension_holds(F, 2, fams, [1, 2])
    assert r == d
    cap, dl, _ = dual_dims(F, S, fams, [1, 2])
    assert cap == dl
    n5 += 1
    counts["theorem5_boundary"] = n5

    # 4. Corollary 3 numbers by other routes, compared with check.py: kappa_m by enumerating the subsets of
    #    step (III) (no binomial coefficients), K''_m (version 1) and K'_m (the manuscript) by closed forms.
    def kappa_enum(P, r):
        k = {1: 2, 2: 2 * P + 3}
        for mm in range(3, r + 1):
            k[mm] = sum(k[len(I)] for n in range(1, mm) for I in itertools.combinations(range(mm), n) if 0 in I) \
                + 2 * (mm - 1)
        return k[r]

    def K_v1_closed(P, r):
        if r == 1:
            return 2
        K2 = max(10, 2 * P + 3)
        e = lambda lo: sum(range(lo, r + 1))
        return 2 ** e(3) * K2 + sum(2 * (k - 1) * 2 ** e(k + 1) for k in range(3, r + 1))

    def K_old_closed(P, r):
        out = 2
        for k in range(2, r + 1):
            out = (k * k) * (2 ** (k + 1)) * (out + P + 1)
        return out

    proc = subprocess.run([sys.executable, "-B", os.path.join(HERE, "check.py")], capture_output=True, text=True)
    assert proc.returncode == 0, proc.stderr[-400:]
    js = json.loads(proc.stdout[:proc.stdout.rindex("}") + 1])
    for row in js["K_table"]:
        P, r = row["P"], row["r"]
        assert row["K_new"] == kappa_enum(P, r)
        assert str(Fraction(1, r) * (Fraction(1, 8) / kappa_enum(P, r)) ** r) == row["rho_new_exact"]
        if "K_manuscript" in row:
            assert row["K_manuscript"] == K_old_closed(P, r) and row["K_v1"] == K_v1_closed(P, r)
            assert str(Fraction(K_old_closed(P, r), kappa_enum(P, r)) ** r) == row["gain_manuscript_exact"]
            assert str(Fraction(K_v1_closed(P, r), kappa_enum(P, r)) ** r) == row["gain_v1_exact"]
    assert [kappa_enum(2, r) for r in (2, 3, 4, 5, 6)] == [7, 20, 89, 514, 3707]
    assert [K_v1_closed(2, r) for r in (2, 3, 4, 5, 6)] == [10, 84, 1350, 43208, 2765322]
    counts["corollary_rows"] = len(js["K_table"])

    # 4b. Section 5: Theorem 9 pointwise, least uniform degrees by coefficients, compared with flats.py
    procf = subprocess.run([sys.executable, "-B", os.path.join(HERE, "flats.py")], capture_output=True, text=True)
    assert procf.returncode == 0, procf.stderr[-400:]
    jf = json.loads(procf.stdout[:procf.stdout.rindex("}") + 1])
    n_pt = 0
    for name, ts in (("skew12", (0, 2)), ("skew18", (0,))):
        for t in ts:
            theorem9_pointwise(name, t, rng)
            n_pt += 1
    least = {f"{nm}_t{t}": least_degree_by_coefficients(nm, t) for nm in ("skew12", "skew18") for t in (0, 2)}
    assert least == jf["min_uniform_degree"] == {"skew12_t0": 5, "skew12_t2": 5, "skew18_t0": 8, "skew18_t2": 8}, least
    counts["theorem9_pointwise"] = n_pt
    # 4c. Lemma 7 on random polynomials with separate field arithmetic
    counts["lemma7_random"] = lemma7_random(rng, 12)

    # 5. Mutations: each must be rejected
    src = open(os.path.join(HERE, "check.py"), encoding="utf-8").read()
    killed = []

    def run_mutant(label, old, new):
        assert old in src, label
        ns = {"__name__": "mutant"}
        exec(compile(src.replace(old, new, 1), "mutant", "exec"), ns)
        Fm = ns["Field"](7)
        fams = [((0,), [(0,)]), ((1, 2), [(0, 0), (1, 1)]), ((0, 2), [(1, 0)]), ((0, 1, 2), [(2, 2, 2)])]
        ws = [(I, W, ns["compute_deltas"](Fm, 3, I, W)[0]) for I, W in fams]
        hb = [max(1, sum(w for I, _, w in ws if i in I)) for i in range(3)]
        basis = ns["compat_nullspace_all"](Fm, 3, fams, hb)
        try:
            for dp in basis[:12]:
                ns["extend_all_cylinders"](Fm, 3, fams, hb, dp)
        except AssertionError:
            killed.append(label)
            return
        raise AssertionError(f"mutant not rejected: {label}")

    run_mutant("drop the factor (X_j - a_j) in Lemma 4",
               "fac = p_scale(F, p_lin_factor(F, jp, a_map[jp], m), coeff)", "fac = p_const(coeff, m)")
    run_mutant("drop the delta interpolant in Theorem 1(1)",
               "gI = p_add(F, gI, p_mul(F, L[p], Fp))", "gI = p_add(F, gI, Fp)")
    run_mutant("skip the correction terms H_p",
               "        res = p_sub(F, res, term)\n", "        res = res\n")
    run_mutant("use the wrong base point a in the recursive call",
               "Hp = lift_all(F, m, R_prime, I0, pmap, hp, Dp)",
               "Hp = lift_all(F, m, R_prime, I0, {k: F.add(v, 1) for k, v in pmap.items()}, hp, Dp)")

    # weaker threshold max_alpha w_alpha in place of the sum: rejected on a Theorem 2 configuration
    F = PF(7)
    S = [list(range(5))] * 3
    fams = theorem5_config(3, 0, [(0,), (0, 1), (0, 1, 2)], [1, 1, 1], S)
    r, d = extension_holds(F, 3, fams, [1, 5, 5])
    assert r < d
    killed.append("threshold max_alpha w_alpha instead of the sum")
    # check.py's parity-check test with the rescaling D_i dropped from the parity weights: must report a mismatch
    old = "vw = {x: F.mul(vw[x], F.inv(D[i][x])) for x in S_list[i]}"
    assert old in src
    ns = {"__name__": "mutant"}
    exec(compile(src.replace(old, "vw = vw", 1), "mutant", "exec"), ns)
    Fm = ns["Field"](7)
    S4 = [0, 1, 2, 3]
    Dm = [{x: (x + 2) % 7 or 1 for x in S4} for _ in range(3)]
    fams = [((0,), [(0,)]), ((1, 2), [(0, 0)]), ((0, 2), [(1, 1)]), ((0, 1, 2), [(2, 2, 2)])]
    try:
        ns["check_dual_cylinders"](Fm, [S4] * 3, fams, (3, 2, 3), D=Dm)
        raise RuntimeError("mutant not rejected: parity weights without D_i")
    except AssertionError:
        killed.append("parity weights without the rescaling D_i")
    # mutants of check.py's recursion kappa_m: its own asserts on (A*), (B), (C*) must reject them
    def run_main_mutant(fname, label, old, new):
        src_m = open(os.path.join(HERE, fname), encoding="utf-8").read()
        assert old in src_m, label
        ns = {"__name__": "mutant"}
        exec(compile(src_m.replace(old, new, 1), "mutant", "exec"), ns)
        import contextlib
        import io
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                ns["main"]()
        except (AssertionError, StopIteration):
            killed.append(label)
            return
        raise AssertionError(f"mutant not rejected: {label}")

    run_main_mutant("check.py", "kappa_2 = 2P + 2 in place of 2P + 3 (violates (B) at m = 2)",
                    "k = {1: 2, 2: (2 * P + 3) if k2 is None else k2}", "k = {1: 2, 2: (2 * P + 2) if k2 is None else k2}")
    run_main_mutant("check.py", "kappa_m without the term 2(m - 1) (violates (A*))",
                    "+ (2 * (mm - 1) if plus else 0)", "+ 0")
    # mutants of flats.py (Theorem 9) and charp.py (Lemma 7)
    run_main_mutant("flats.py", "Theorem 9 with one factor S_{a,p;b} dropped",
                    "if b == a or drop == (a, i, b):", "if b == a or (a, i, b) == (0, 0, 1):")
    run_main_mutant("flats.py", "Theorem 9 with L_q(pi_b X) replaced by 1 in S_{a,p;b}",
                    "pconst(1, m, p) if plain_S else Lpull[b][j]", "pconst(1, m, p)")
    run_main_mutant("flats.py", "Theorem 9 with the degree bound W_tot - 2",
                    "bound = Wtot - 1 if claimed is None else claimed", "bound = Wtot - 2 if claimed is None else claimed")
    run_main_mutant("charp.py", "Lemma 7 with v_i = 0 for all i",
                    'if mutate == "v_zero":', "if True:")
    run_main_mutant("charp.py", "Lemma 7 with sigma = identity",
                    '(lambda c: c) if mutate == "sigma_id"', "(lambda c: c) if True")
    counts["mutations_rejected"] = len(killed)
    assert len(killed) == 13, killed

    print(json.dumps(counts, indent=1))
    for k in killed:
        print("mutation rejected:", k)
    print(f"elapsed {time.time() - t0:.2f} s")
    print(f"all stress assertions held: {n_ext} extension and {n_dual} dual recomputations, "
          f"{n5} Theorem 2 boundary configurations, {len(js['K_table'])} Corollary 3 rows, "
          f"{counts['theorem9_pointwise']} pointwise Theorem 9 runs, {counts['lemma7_random']} random Lemma 7 cases, "
          f"{len(killed)} mutations rejected")


if __name__ == "__main__":
    main()
