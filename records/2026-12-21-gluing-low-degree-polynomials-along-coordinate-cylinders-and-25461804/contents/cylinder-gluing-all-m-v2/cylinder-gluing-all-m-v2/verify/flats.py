#!/usr/bin/env python3
"""Exact checks for Theorem 9 (gluing on disjoint affine flats), Proposition 10 and the remark after it.

usage: python3 flats.py        (do not pass -O; the script refuses to run without assertions)

All arithmetic is exact, in prime fields GF(p), with polynomials stored as dictionaries
{exponent tuple: coefficient}. What it does:
1. For each test arrangement it builds the delta interpolants L_q (total degree < w) on the
   quotient points, the affine separators l_{a,p;b,q}, the factors S_{a,p;b} and the idempotents
   E_{a,p} = L_p(pi_a X) prod_{b != a} S_{a,p;b} of Theorem 9, and asserts, as identities of
   polynomials after affine substitution of a parametrisation of every flat, that E_{a,p} restricts
   to 1 on its own flat and to 0 on every other flat, and that totdeg E_{a,p} <= W_tot - 1. Since
   G = sum g_{a,p} E_{a,p} is linear in the data, this proves the conclusion of Theorem 9 for ALL data
   of degree <= t on these arrangements. It also runs G on random data and asserts the restrictions.
2. Computes, by exact linear algebra (pointwise rank, valid because every degree used is < p), the
   smallest degree k such that every datum of degree <= t on the flats of skew12 and skew18 extends to
   a polynomial of total degree <= k, for t = 0 and t = 2.
3. Proposition 10: the configurations of parts (1) and (2) have no extension of degree below the bound
   (exact linear algebra), and the witness of part (3) satisfies its four restrictions.
4. The remark after Proposition 10: three concurrent lines with data (0, 0, t) have no formal extension of degree <= 12
   (coefficient equations), and d concurrent lines need degree d - 1 (d = 3, 4, 5).
The last line is printed only after every assertion has held.
"""
from __future__ import annotations

import itertools
import json
import random
import time

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


# ---------- polynomials over GF(p): dict {exponent tuple: coefficient in 1..p-1} ----------
def padd(a, b, p):
    out = dict(a)
    for e, c in b.items():
        v = (out.get(e, 0) + c) % p
        if v:
            out[e] = v
        else:
            out.pop(e, None)
    return out


def pscale(a, s, p):
    s %= p
    return {e: c * s % p for e, c in a.items()} if s else {}


def pmul(a, b, p):
    out = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            e = tuple(x + y for x, y in zip(e1, e2))
            v = (out.get(e, 0) + c1 * c2) % p
            if v:
                out[e] = v
            else:
                out.pop(e, None)
    return out


def pconst(c, m, p):
    return {(0,) * m: c % p} if c % p else {}


def totdeg(a):
    return max((sum(e) for e in a), default=-1)


def psubst(a, maps, k, p):
    """Substitute X_i -> maps[i] (polynomials in k variables)."""
    out = {}
    cache = {}
    for e, c in a.items():
        term = pconst(c, k, p)
        for i, ei in enumerate(e):
            if ei:
                key = (i, ei)
                if key not in cache:
                    pw = pconst(1, k, p)
                    for _ in range(ei):
                        pw = pmul(pw, maps[i], p)
                    cache[key] = pw
                term = pmul(term, cache[key], p)
        out = padd(out, term, p)
    return out


def peval(a, x, p):
    s = 0
    for e, c in a.items():
        t = c
        for xi, ei in zip(x, e):
            t = t * pow(xi, ei, p) % p
        s = (s + t) % p
    return s


def monos(m, k):
    return [e for e in itertools.product(range(k + 1), repeat=m) if sum(e) <= k]


# ---------- linear algebra over GF(p) ----------
def rref(rows, ncols, p):
    rows = [list(r) for r in rows]
    piv = []
    r = 0
    for c in range(ncols):
        i = next((i for i in range(r, len(rows)) if rows[i][c] % p), None)
        if i is None:
            continue
        rows[r], rows[i] = rows[i], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [x * inv % p for x in rows[r]]
        for i2 in range(len(rows)):
            if i2 != r and rows[i2][c] % p:
                f = rows[i2][c]
                rows[i2] = [(x - f * y) % p for x, y in zip(rows[i2], rows[r])]
        piv.append(c)
        r += 1
    return rows[:r], piv


def rank(rows, ncols, p):
    return len(rref(rows, ncols, p)[1])


def solve(A, b, p):
    """One solution of A x = b, or None."""
    n = len(A[0])
    R, piv = rref([row + [bi] for row, bi in zip(A, b)], n + 1, p)
    if n in piv:
        return None
    x = [0] * n
    for row, c in zip(R, piv):
        x[c] = row[n]
    return x


# ---------- the construction of Theorem 9 ----------
class Flat:
    """{x in GF(p)^m : A x = q}, with a base point and a basis of the direction space."""

    def __init__(self, A, q, m, p):
        R, piv = rref([list(r) + [qi] for r, qi in zip(A, q)], m + 1, p)
        assert m not in piv and len(piv) == len(A), "inconsistent or dependent equations"
        self.base = [0] * m
        for row, c in zip(R, piv):
            self.base[c] = row[m]
        self.dirs = []
        for fc in range(m):
            if fc not in piv:
                v = [0] * m
                v[fc] = 1
                for row, c in zip(R, piv):
                    v[c] = (-row[fc]) % p
                self.dirs.append(v)
        self.A, self.q, self.m, self.p = A, q, m, p

    def param(self):
        """Affine parametrisation X_i = base_i + sum_k T_k dirs_k[i], as polynomials in k = dim variables."""
        k, p = len(self.dirs), self.p
        maps = []
        for i in range(self.m):
            pl = pconst(self.base[i], k, p)
            for j, v in enumerate(self.dirs):
                if v[i] % p:
                    e = [0] * k
                    e[j] = 1
                    pl = padd(pl, {tuple(e): v[i] % p}, p)
            maps.append(pl)
        return maps

    def points(self, limit):
        p, k = self.p, len(self.dirs)
        for ts in itertools.islice(itertools.product(range(p), repeat=k), limit):
            yield tuple((self.base[i] + sum(t * v[i] for t, v in zip(ts, self.dirs))) % p for i in range(self.m))


def interpolants(W, c, w, p):
    """Delta interpolants on W subset GF(p)^c of total degree < w (asserted to exist)."""
    ms = monos(c, w - 1)
    A = [[peval({e: 1}, pt, p) for e in ms] for pt in W]
    out = []
    for i in range(len(W)):
        sol = solve(A, [int(i == j) for j in range(len(W))], p)
        assert sol is not None, ("no interpolation with this bound", W, w)
        out.append({e: x for e, x in zip(ms, sol) if x})
    return out


def separator(Fa, Fb, p):
    """Affine form l with l = 0 on Fa and l = 1 on Fb (exists iff the flats are disjoint)."""
    m = Fa.m
    rows = [[1] + list(Fa.base)] + [[0] + list(v) for v in Fa.dirs]
    rows += [[1] + list(Fb.base)] + [[0] + list(v) for v in Fb.dirs]
    rhs = [0] * (1 + len(Fa.dirs)) + [1] + [0] * len(Fb.dirs)
    sol = solve(rows, rhs, p)
    assert sol is not None, "flats meet"
    ell = pconst(sol[0], m, p)
    for i in range(m):
        if sol[i + 1]:
            e = [0] * m
            e[i] = 1
            ell = padd(ell, {tuple(e): sol[i + 1]}, p)
    assert totdeg(ell) == 1
    return ell


def linmap(row, m, p):
    out = {}
    for i, c in enumerate(row):
        if c % p:
            e = [0] * m
            e[i] = 1
            out[tuple(e)] = c % p
    return out


def idempotents(families, m, p, drop=None, plain_S=False):
    """families: list of (rows of pi_a, list of quotient points W_a, bound w_a). Returns flats and E_{a,p}."""
    flats = [[Flat(A, q, m, p) for q in W] for A, W, _ in families]
    Lpull = []
    for A, W, w in families:
        Ls = interpolants(W, len(A), w, p)
        pis = [linmap(r, m, p) for r in A]
        Lpull.append([psubst(L, pis, m, p) for L in Ls])
    E = {}
    for a, (A, W, w) in enumerate(families):
        for i in range(len(W)):
            term = Lpull[a][i]
            for b in range(len(families)):
                if b == a or drop == (a, i, b):
                    continue
                S = pconst(1, m, p)
                for j in range(len(families[b][1])):
                    ell = separator(flats[a][i], flats[b][j], p)
                    S = padd(S, pscale(pmul(ell, pconst(1, m, p) if plain_S else Lpull[b][j], p), -1, p), p)
                assert totdeg(S) <= families[b][2]
                term = pmul(term, S, p)
            E[(a, i)] = term
    return flats, E


def check_theorem7(name, families, m, p, ts, rng, drop=None, plain_S=False, claimed=None):
    Wtot = sum(w for _, _, w in families)
    flats, E = idempotents(families, m, p, drop, plain_S)
    bound = Wtot - 1 if claimed is None else claimed
    for key, Ek in E.items():
        assert totdeg(Ek) <= bound, (name, key, totdeg(Ek), bound)
        for b, fl_b in enumerate(flats):
            for j, fl in enumerate(fl_b):
                r = psubst(Ek, fl.param(), len(fl.dirs), p)
                assert r == pconst(int(key == (b, j)), len(fl.dirs), p), (name, "E restriction", key, (b, j))
    degs = {}
    for t in ts:
        # random data: an ambient polynomial of degree <= t per flat (any datum on a flat has such a pullback)
        data = {key: {e: rng.randrange(p) for e in monos(m, t)} for key in E}
        data = {key: {e: c for e, c in g.items() if c} for key, g in data.items()}
        G = {}
        for key, Ek in E.items():
            G = padd(G, pmul(data[key], Ek, p), p)
        assert totdeg(G) <= t + bound
        for b, fl_b in enumerate(flats):
            for j, fl in enumerate(fl_b):
                k = len(fl.dirs)
                assert psubst(G, fl.param(), k, p) == psubst(data[(b, j)], fl.param(), k, p), (name, t, (b, j))
        degs[t] = totdeg(G)
    return {"name": name, "p": p, "m": m, "flats": sum(len(W) for _, W, _ in families),
            "W_tot": Wtot, "totdeg_G": degs}


def min_uniform_degree(families, m, p, t, kmax):
    """Smallest k <= kmax such that every datum of degree <= t on the flats (here: lines) extends to
    total degree <= k. Pointwise: a polynomial of degree <= k < p on a line is determined by k+1 values."""
    lines = [Flat(A, q, m, p) for A, W, _ in families for q in W]
    assert all(len(L.dirs) == 1 for L in lines)
    for k in range(t, kmax + 1):
        assert k < p
        ms = monos(m, k)
        rows = []
        for L in lines:
            for s in range(k + 1):
                x = [(L.base[i] + s * L.dirs[0][i]) % p for i in range(m)]
                rows.append([peval({e: 1}, x, p) for e in ms])
        r0 = rank(rows, len(ms), p)
        aug = [list(r) for r in rows]
        for li in range(len(lines)):
            for e in range(t + 1):
                for i in range(len(lines)):
                    for s in range(k + 1):
                        aug[i * (k + 1) + s].append(pow(s, e, p) if i == li else 0)
        if rank(aug, len(aug[0]), p) == r0:
            return k
    return None


def arrangements():
    p = 101
    tri2 = [(a, b) for a in range(3) for b in range(3 - a)]
    pi_x = [[0, 1, 0], [0, 0, 1]]   # lines in direction (1,0,0), quotient coordinates (y, z)
    pi_y = [[1, 0, 0], [0, 0, 1]]   # direction (0,1,0), quotient (x, z)
    pi_d = [[1, 0, -1], [0, 1, -1]]  # direction (1,1,1), quotient (x - z, y - z)
    W1 = [(a, (2 * a + 3 * b) % p) for a, b in tri2]
    W3 = [(a, (10 + 3 * a + 4 * b) % p) for a, b in tri2]
    W2 = [(a, (20 + a + 3 * b) % p) for a, b in tri2]
    W3b = [((50 + a) % p, (10 + 3 * a + 4 * b) % p) for a, b in tri2]
    out = {
        "skew12": ([(pi_x, W1, 3), (pi_d, W3, 3)], 3, p),
        "skew18": ([(pi_x, W1, 3), (pi_y, W2, 3), (pi_d, W3b, 3)], 3, p),
        "lines8_A4": ([([[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)], 2),
                       ([[1, 0, 0, 0], [0, 1, -1, 0], [0, 0, 1, -1]], [(2, 5, 5), (3, 5, 5), (2, 6, 5), (2, 5, 6)], 2)], 4, 11),
        # two families of parallel 2-planes in A^4 whose direction spaces share the point at infinity of e_1
        "planes6_A4": ([([[0, 0, 1, 0], [0, 0, 0, 1]], [(0, 0), (1, 0), (0, 1)], 2),
                        ([[0, 1, 0, 0], [0, 0, 0, 1]], [(0, 2), (1, 2), (0, 3)], 2)], 4, 11),
        "GF2_two_lines": ([([[0, 1, 0], [0, 0, 1]], [(0, 0)], 1), ([[1, 0, 0], [0, 0, 1]], [(0, 1)], 1)], 3, 2),
        "GF2_point_and_lines": ([([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [(1, 1, 1)], 1),
                                 ([[0, 1, 0], [0, 0, 1]], [(0, 0)], 1),
                                 ([[1, 0, 0], [0, 0, 1]], [(0, 1)], 1)], 3, 2),
        "GF7_parallel_planes_split": ([([[0, 0, 1]], [(0,), (1,)], 2), ([[0, 0, 1]], [(3,)], 1),
                                       ([[0, 0, 1], [1, -1, 0]], [(5, 0)], 1)], 3, 7),
        "GF5_points_m1": ([([[1]], [(0,), (1,), (2,)], 3), ([[1]], [(3,)], 1)], 1, 5),
    }
    return out


def main():
    t0 = time.time()
    rng = random.Random(20261221)
    results = []
    arr = arrangements()
    tsets = {"skew12": (0, 2, 4), "skew18": (0, 2), "lines8_A4": (0, 2), "planes6_A4": (0, 2),
             "GF2_two_lines": (0, 1), "GF2_point_and_lines": (0, 2), "GF7_parallel_planes_split": (0, 1, 2),
             "GF5_points_m1": (0, 1, 2)}
    for name, (fams, m, p) in arr.items():
        results.append(check_theorem7(name, fams, m, p, tsets[name], rng))

    # minimal uniform extension degree on skew12 and skew18
    mins = {}
    for name in ("skew12", "skew18"):
        fams, m, p = arr[name]
        for t in (0, 2):
            mins[f"{name}_t{t}"] = min_uniform_degree(fams, m, p, t, 20)
    assert mins == {"skew12_t0": 5, "skew12_t2": 5, "skew18_t0": 8, "skew18_t2": 8}, mins

    # Proposition 10(1): W_tot lines in the hyperplanes X_3 = z_k, data 0,...,0,1: no extension of degree <= W_tot - 2
    p = 11
    fams = [([[0, 1, 0], [0, 0, 1]], [(0, 0), (0, 1)], 2),
            ([[1, 0, 0], [0, 0, 1]], [(0, 2), (0, 3)], 2),
            ([[1, -1, 0], [0, 0, 1]], [(0, 4)], 1)]
    res = check_theorem7("prop10_part1", fams, 3, p, (0,), rng)
    assert res["totdeg_G"][0] <= 4
    lines = [Flat(A, q, 3, p) for A, W, _ in fams for q in W]
    n_prop = 0
    for k, expect in ((3, False), (4, True)):
        ms = monos(3, k)
        rows, rhs = [], []
        for idx, L in enumerate(lines):
            for x in L.points(k + 1):
                rows.append([peval({e: 1}, x, p) for e in ms])
                rhs.append(1 if idx == len(lines) - 1 else 0)
        assert (solve(rows, rhs, p) is not None) == expect
    n_prop += 1
    # Proposition 10(2): one family of parallel lines in A^2, data 0,...,0, X_1^t: least degree t + w - 1
    for w in (1, 2, 3, 4):
        for t in (0, 1, 2, 3):
            z = list(range(w))
            for k, expect in ((t + w - 2, False), (t + w - 1, True)):
                if k < 0:
                    continue
                ms = monos(2, k)
                rows, rhs = [], []
                for zi in z:
                    for x1 in range(max(k, t) + 1):   # enough points to pin down degree max(k, t) on a line
                        rows.append([peval({e: 1}, (x1, zi), p) for e in ms])
                        rhs.append(pow(x1, t, p) if zi == z[-1] else 0)
                assert (solve(rows, rhs, p) is not None) == expect, (w, t, k)
            n_prop += 1
    # Proposition 10(3): x z (z - 1) / 6 over GF(11)
    inv6 = pow(6, p - 2, p)
    P3 = {(1, 0, 2): inv6, (1, 0, 1): (-inv6) % p}
    assert totdeg(P3) == 3
    for x in range(p):
        assert peval(P3, (x, 0, 0), p) == 0 and peval(P3, (x, 0, 1), p) == 0
        assert peval(P3, (0, x, 2), p) == 0 and peval(P3, (x, 0, 3), p) == x
    n_prop += 1

    # Remark after Proposition 10: three concurrent lines y = 0, x = 0, y = x with data (0, 0, T): no formal extension
    for dmax in (1, 4, 8, 12):
        ms = monos(2, dmax)
        rows, rhs = [], []
        for k in range(dmax + 1):
            rows.append([int(e[1] == 0 and e[0] == k) for e in ms]); rhs.append(0)
            rows.append([int(e[0] == 0 and e[1] == k) for e in ms]); rhs.append(0)
            rows.append([int(e[0] + e[1] == k) for e in ms]); rhs.append(int(k == 1))
        assert solve(rows, rhs, 5) is None
    # d concurrent lines y = c x (c = 0..d-1) with data 0,...,0, x^(d-1): degree d - 1 needed and enough
    for d in (3, 4, 5):
        for k, expect in ((d - 2, False), (d - 1, True)):
            ms = monos(2, k)
            rows, rhs = [], []
            for c in range(d):
                for s in range(d):   # d points per line pin down degree <= d - 1
                    rows.append([peval({e: 1}, (s, c * s % p), p) for e in ms])
                    rhs.append(pow(s, d - 1, p) if c == d - 1 else 0)
            assert (solve(rows, rhs, p) is not None) == expect
    out = {"theorem9": results, "min_uniform_degree": mins, "proposition10_cases": n_prop}
    print(json.dumps(out, indent=1))
    print(f"elapsed {time.time() - t0:.2f} s")
    print(f"all assertions held: Theorem 9 idempotents exact on {len(results)} arrangements "
          f"({sum(r['flats'] for r in results)} flats); least uniform degrees skew12 5/5, skew18 8/8 (t = 0/2); "
          f"Proposition 10 on {n_prop} configurations; the two obstructions of the remark after it")


if __name__ == "__main__":
    main()
