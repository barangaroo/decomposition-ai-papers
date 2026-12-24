"""A plane section of the nonic N(F0, -) is a smooth plane curve of degree 9 (Proposition 4.3).

For an explicit integer symmetric tensor F0 and an explicit projective plane Pi in P(V), this script
computes g(a, b) = det(beta|_C)(a p + b q + r) modulo the primes 1000003 and 998244353, where beta is the symmetric
form of Section 3 written in the chart u_5 = 1 (Lemma 3.3) and C is the fixed 55-dimensional
complement of the radical used there.  It interpolates g (total degree <= 9), checks the
interpolant at 40 further points, homogenizes it to the ternary nonic G(a, b, c) and checks
that the partial derivatives of G generate all forms of degree 22 (rank 276).  Since g is the
reduction of an integer polynomial, full rank modulo p implies full rank over Q, so the partials
of G have no common zero over C: the plane curve G = 0 is smooth, hence irreducible.

Run:  python3 verify_nonic_plane.py     (needs numpy; about 5 s)
Exit status 0 only if every assertion holds.
"""
import random
import sys
import time

import numpy as np

from common_exact import PAIRS, TRIPLES

PR = 1000003


def wedge_sign(seq):
    if len(set(seq)) < len(seq):
        return 0
    s = 1
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                s = -s
    return s


SIGN = {(k, w, w2): wedge_sign((k,) + w + w2) for k in range(5) for w in PAIRS for w2 in PAIRS}
# Excluded coordinates e_i* (x) (e_i ^ e_k), i = k+1 mod 5: the radical meets them in a +-1 diagonal block.
EXCLUDED = [10 * ((k + 1) % 5) + PAIRS.index(tuple(sorted(((k + 1) % 5, k)))) for k in range(5)]
KEEP = [i for i in range(60) if i not in EXCLUDED]


def gram_chart(tensor, u):
    """beta_{T,u} in the chart u_5 = 1: pi_u(e_c) = e_c (c < 5), pi_u(e_5) = -(u_0..u_4)."""
    assert u[5] == 1
    proj = [[(1 if c == k else 0) for c in range(5)] + [-u[k]] for k in range(5)]
    g = [[0] * 60 for _ in range(60)]
    for a in range(6):
        for b in range(6):
            vec = [sum(proj[k][c] * tensor[a][b][c] for c in range(6)) for k in range(5)]
            for m, w in enumerate(PAIRS):
                for n, w2 in enumerate(PAIRS):
                    g[10 * a + m][10 * b + n] = sum(vec[k] * SIGN[(k, w, w2)] for k in range(5))
    return g


def det_mod(m, p):
    m = [[x % p for x in row] for row in m]
    n, det = len(m), 1
    for j in range(n):
        piv = next((i for i in range(j, n) if m[i][j]), None)
        if piv is None:
            return 0
        if piv != j:
            m[j], m[piv] = m[piv], m[j]
            det = -det
        det = det * m[j][j] % p
        inv = pow(m[j][j], p - 2, p)
        for i in range(j + 1, n):
            if m[i][j]:
                c = m[i][j] * inv % p
                m[i] = [(x - c * y) % p for x, y in zip(m[i], m[j])]
    return det % p


def solve_mod(a, rhs, p):
    n = len(a)
    m = [list(row) + [r] for row, r in zip(a, rhs)]
    for j in range(n):
        piv = next(i for i in range(j, n) if m[i][j] % p)
        m[j], m[piv] = m[piv], m[j]
        inv = pow(m[j][j], p - 2, p)
        m[j] = [x * inv % p for x in m[j]]
        for i in range(n):
            if i != j and m[i][j]:
                c = m[i][j]
                m[i] = [(x - c * y) % p for x, y in zip(m[i], m[j])]
    return [m[i][n] for i in range(n)]


def rank_mod_numpy(rows, p):
    a = np.array(rows, dtype=np.int64) % p
    r = 0
    for j in range(a.shape[1]):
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
            a[nzr] = (a[nzr] - (col[nzr, None] * a[r][None, :]) % p) % p
        r += 1
        if r == a.shape[0]:
            break
    return r


def tern_monos(d):
    return [(i, j, d - i - j) for i in range(d + 1) for j in range(d + 1 - i)]


def main():
    start = time.time()
    # Explicit data (Proposition 3.4): entries T_abc of F0 for a <= b <= c in lexicographic order,
    # and the plane Pi = {[a p + b q + c r]}.
    F0_LIST = [4, -5, -9, 3, 3, 1, -1, -4, 7, 6, -9, 6, -4, -5, 9, 6, -6, -9, -5, 7, -5, -4, 1, -6, -4, -2,
               9, -2, 5, -8, -1, 1, -9, 1, -4, 7, 1, 2, 3, 3, 1, 0, -4, 2, 8, 6, -1, 5, -7, 6, -1, -4, -4,
               0, 6, -1]
    p = [-4, -4, 1, 1, 5, 0]
    q = [2, 2, -2, 2, -2, 0]
    r = [-4, 4, 2, 1, 3, 1]
    keys = sorted((a, b, c) for a in range(6) for b in range(a, 6) for c in range(b, 6))
    assert len(keys) == len(F0_LIST) == 56
    vals = dict(zip(keys, F0_LIST))
    F0 = [[[vals[tuple(sorted((a, b, c)))] for c in range(6)] for b in range(6)] for a in range(6)]
    rng = random.Random(4242)     # used only to pick the 40 control points
    print("F0 (entries T_abc for a <= b <= c, lexicographic):", F0_LIST)
    print("plane Pi spanned by p =", p, " q =", q, " r =", r)

    for PR in (1000003, 998244353):
        def g_at(a, b):
            u = [a * x + b * y + z for x, y, z in zip(p, q, r)]
            gm = gram_chart(F0, u)
            # radical vectors iota_u(e_k) vanish against beta, and C is complementary (unit diagonal block)
            return det_mod([[gm[i][j] for j in KEEP] for i in KEEP], PR)

        # sanity: the full 60 x 60 form is symmetric and singular, the 55 x 55 block is nonzero
        gm = gram_chart(F0, [1, 2, 3, 4, 5, 1])
        assert all(gm[i][j] == gm[j][i] for i in range(60) for j in range(60))
        assert det_mod(gm, PR) == 0
        u0 = [1, 2, 3, 4, 5, 1]
        for k in range(5):                      # iota_u(e_k) = sum_i e_i* (x) (pi_u(e_i) ^ e_k)
            vec = [0] * 60
            for i in range(6):
                img = [1 if c == i else 0 for c in range(5)] if i < 5 else [-x for x in u0[:5]]
                for m in range(5):
                    if m != k and img[m]:
                        vec[10 * i + PAIRS.index(tuple(sorted((m, k))))] += img[m] * (1 if m < k else -1)
            assert all(sum(gm[r][j] * vec[j] for j in range(60)) == 0 for r in range(60))   # in the radical
            block = [vec[e] for e in EXCLUDED]
            assert all((block[m] != 0) == (m == k) and abs(block[m]) <= 1 for m in range(5))  # +-1 diagonal

        monos2 = [(i, j) for i in range(10) for j in range(10 - i)]          # a^i b^j, i + j <= 9
        pts = [(x, y) for x in range(10) for y in range(10 - x)]            # 55 points, unisolvent
        A = [[pow(x, i, PR) * pow(y, j, PR) % PR for (i, j) in monos2] for (x, y) in pts]
        vals_g = [g_at(x, y) for (x, y) in pts]
        coef = solve_mod(A, vals_g, PR)
        for _ in range(40):
            x, y = rng.randint(-10**4, 10**4), rng.randint(-10**4, 10**4)
            pred = sum(c * pow(x, i, PR) * pow(y, j, PR) for c, (i, j) in zip(coef, monos2)) % PR
            assert pred == g_at(x, y), "interpolant of degree <= 9 does not match"
        top = [c for c, (i, j) in zip(coef, monos2) if i + j == 9]
        assert any(top), "degree drops below 9 on this chart"

        # G(a, b, c) = c^9 g(a/c, b/c); exponents (i, j, 9-i-j)
        G = {(i, j, 9 - i - j): c for c, (i, j) in zip(coef, monos2) if c}
        partials = []
        for v in range(3):
            d = {}
            for e, c in G.items():
                if e[v]:
                    f = list(e)
                    f[v] -= 1
                    d[tuple(f)] = (d.get(tuple(f), 0) + e[v] * c) % PR
            partials.append(d)
        target = {m: n for n, m in enumerate(tern_monos(22))}
        rows = []
        for d in partials:
            for mono in tern_monos(14):
                row = [0] * len(target)
                for e, c in d.items():
                    row[target[tuple(x + y for x, y in zip(e, mono))]] = c
                rows.append(row)
        rk = rank_mod_numpy(rows, PR)
        assert rk == len(target) == 276, rk
        print(f"plane section of N(F0,-): degree 9; Jacobian ideal has rank {rk} = dim S^22 modulo {PR}: smooth plane nonic")
    print(f"ALL ASSERTIONS HOLD ({time.time() - start:.1f} s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
