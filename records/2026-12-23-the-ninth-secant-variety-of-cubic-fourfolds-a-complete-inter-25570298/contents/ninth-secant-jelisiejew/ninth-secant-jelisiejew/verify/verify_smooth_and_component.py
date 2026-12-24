"""Smoothness of the witness cubic and the dimension of the quartic-cone component (Section 4).

Run:  python3 verify_smooth_and_component.py      (needs numpy; about 10 s)
Exit status 0 only if every assertion holds.

Conventions: the witness is the symmetric tensor T of verify_projected_ranks.py and the cubic
polynomial is f(x) = sum over ordered (a,b,c) of T_abc x_a x_b x_c, so the coefficient of x^alpha
is the multinomial coefficient of alpha times the tensor entry of its class.
"""
import sys
import time
from itertools import combinations_with_replacement
from math import factorial, prod

import numpy as np

from common_exact import rank_rational
from verify_projected_ranks import CONE


def monomials(degree):
    return [tuple(w.count(i) for i in range(6)) for w in combinations_with_replacement(range(6), degree)]


def cls(alpha):
    return alpha[5], sum(j * alpha[j] for j in range(5))


def multinomial(alpha):
    return factorial(sum(alpha)) // prod(factorial(e) for e in alpha)


def rank_mod_p_numpy(m, p):
    a = np.array(m, dtype=np.int64) % p
    rows, cols = a.shape
    r = 0
    for j in range(cols):
        nz = np.nonzero(a[r:, j])[0]
        if nz.size == 0:
            continue
        piv = r + nz[0]
        a[[r, piv]] = a[[piv, r]]
        a[r] = (a[r] * pow(int(a[r, j]), p - 2, p)) % p
        col = a[:, j].copy()
        col[r] = 0
        nzr = np.nonzero(col)[0]
        if nzr.size:
            a[nzr] = (a[nzr] - np.outer(col[nzr], a[r])) % p
        r += 1
        if r == rows:
            break
    return r


def rank_fraction(rows):
    """Rank over Q by Gaussian elimination with Fraction pivots (independent of common_exact)."""
    from fractions import Fraction
    m = [[Fraction(x) for x in r] for r in rows]
    rank = 0
    for j in range(len(m[0])):
        piv = next((i for i in range(rank, len(m)) if m[i][j] != 0), None)
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        for i in range(rank + 1, len(m)):
            if m[i][j] != 0:
                f = m[i][j] / m[rank][j]
                m[i] = [x - f * y for x, y in zip(m[i], m[rank])]
        rank += 1
    return rank


def main():
    start = time.time()
    cubics = monomials(3)
    f = {al: multinomial(al) * CONE[cls(al)[0]][cls(al)[1]] for al in cubics}
    grad = []
    for i in range(6):
        g = {}
        for al, c in f.items():
            if al[i]:
                be = list(al)
                be[i] -= 1
                g[tuple(be)] = g.get(tuple(be), 0) + al[i] * c
        grad.append(g)

    # (1) Smoothness: the degree-7 part of the Jacobian ideal is all of S^7 (dimension 792).
    deg7 = {al: n for n, al in enumerate(monomials(7))}
    jac = []
    for g in grad:
        for al in monomials(5):
            row = [0] * len(deg7)
            for be, c in g.items():
                row[deg7[tuple(x + y for x, y in zip(al, be))]] += c
            jac.append(row)
    for p in (101, 103):
        rk = rank_mod_p_numpy(jac, p)
        assert rk == 792, (p, rk)
        print(f"Jacobian ideal in degree 7 has rank {rk} = dim S^7 modulo {p}")

    # (2) Differential of GL_6 x W -> S^3 C^6 at (identity, T): 28 directions in W and 36 of gl_6.
    index = {al: n for n, al in enumerate(cubics)}
    cols = []
    for k, row in enumerate(CONE):
        for j in range(len(row)):
            cols.append([multinomial(al) if cls(al) == (k, j) else 0 for al in cubics])
    for i in range(6):
        for j in range(6):
            v = [0] * len(cubics)   # derivative of f(x + t x_j e_i) : x_j * d_i f
            for be, c in grad[i].items():
                al = list(be)
                al[j] += 1
                v[index[tuple(al)]] += c
            cols.append(v)
    r_q = rank_rational(cols)
    r_p = rank_mod_p_numpy(cols, 101)
    assert r_q == 54 and r_p == 54, (r_q, r_p)
    print(f"differential of the action map has rank {r_q} over Q (and {r_p} modulo 101)")

    # (2') Second, independent code path: the same differential in tensor coordinates (all 216
    # ordered index triples), E_ij acting slot by slot, rank by Gaussian elimination over Fractions.
    def cls_t(t):
        return t.count(5), sum(x for x in t if x != 5)

    def T(t):
        k, j = cls_t(t)
        return CONE[k][j]
    triples = [(a, b, c) for a in range(6) for b in range(6) for c in range(6)]
    vecs = []
    for k, row in enumerate(CONE):
        for j in range(len(row)):
            vecs.append([1 if cls_t(t) == (k, j) else 0 for t in triples])
    for i in range(6):
        for j in range(6):
            v = []
            for t in triples:
                val = 0
                for slot in range(3):
                    if t[slot] == i:
                        tt = list(t)
                        tt[slot] = j
                        val += T(tuple(tt))
                v.append(val)
            vecs.append(v)
    r_frac = rank_fraction(vecs)
    assert r_frac == 54, r_frac
    print(f"second code path (tensor coordinates, Fraction elimination): rank {r_frac}")

    # (3) The 28 class functions span W: the moment monomials z^k r^(12-4k-j) s^j are distinct.
    monos = {(k, 12 - 4 * k - j, j) for k in range(4) for j in range(13 - 4 * k)}
    assert len(monos) == 28
    print(f"ALL ASSERTIONS HOLD ({time.time() - start:.1f} s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
