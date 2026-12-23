#!/usr/bin/env python3
"""Stress tests for check.py: independent recomputation of its key quantities
by different routes, boundary cases, and mutation tests (each mutation edits
the text of check.py so that one claimed value or one step of a computation
changes, runs the edited copy in a subprocess, and requires it to fail with an
AssertionError).

Standard library only, exact arithmetic only. Refuses ``python -O``.
"""
import sys

if not __debug__:
    print("Verification requires assertions; do not run with -O.")
    sys.exit(2)

import math
import os
import random
import subprocess
import tempfile
from fractions import Fraction
from itertools import combinations, permutations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check  # noqa: E402

RNG = random.Random(20261221)
RECOMPUTATIONS = []


def recomputation(fn):
    RECOMPUTATIONS.append(fn)
    return fn


# ---------------------------------------------------------------------------
# Independent primitives (deliberately different from check.py)
# ---------------------------------------------------------------------------

def gauss_det(M):
    """Determinant over Q by elimination with full pivot search (Fractions)."""
    A = [[Fraction(x) for x in r] for r in M]
    n = len(A)
    det = Fraction(1)
    for k in range(n):
        piv = None
        for i in range(k, n):
            for j in range(k, n):
                if A[i][j] != 0:
                    piv = (i, j)
                    break
            if piv:
                break
        if piv is None:
            return Fraction(0)
        i, j = piv
        if i != k:
            A[k], A[i] = A[i], A[k]
            det = -det
        if j != k:
            for r in A:
                r[k], r[j] = r[j], r[k]
            det = -det
        det *= A[k][k]
        for r in range(k + 1, n):
            f = A[r][k] / A[k][k]
            for c in range(k, n):
                A[r][c] -= f * A[k][c]
    return det


def matchings_with_sign(verts):
    """Perfect matchings with the sign of the permutation (i1 j1 i2 j2 ...),
    computed by counting inversions (independent of the expansion rule)."""
    verts = list(verts)
    out = []

    def rec(rem, acc):
        if not rem:
            seq = [x for pr in acc for x in pr]
            inv = sum(1 for a in range(len(seq)) for b in range(a + 1, len(seq)) if seq[a] > seq[b])
            out.append((list(acc), -1 if inv % 2 else 1))
            return
        v0 = rem[0]
        for j in rem[1:]:
            rec([x for x in rem if x != v0 and x != j], acc + [(min(v0, j), max(v0, j))])

    rec(verts, [])
    return out


MATCH_CACHE = {}


def brute_F(nv, A, signed):
    """Hafnian (signed=False) or Pfaffian of the upper-triangular data A by
    summing over all perfect matchings."""
    if nv not in MATCH_CACHE:
        MATCH_CACHE[nv] = matchings_with_sign(range(nv))
    total = 0
    for m, sg in MATCH_CACHE[nv]:
        p = 1
        for i, j in m:
            p *= A.get((i, j), 0)
            if p == 0:
                break
        total += (sg if signed else 1) * p
    return total


def mixed_difference(f, z, p, q):
    """Coefficient of x_p x_q of a multilinear f at z, by finite differences."""
    def at(dp, dq):
        zz = dict(z)
        zz[p] = zz.get(p, 0) + dp
        zz[q] = zz.get(q, 0) + dq
        return f(zz)
    return at(1, 1) - at(1, 0) - at(0, 1) + at(0, 0)


def matching_number(V, adj):
    memo = {}

    def rec(mask):
        if mask == 0:
            return 0
        if mask in memo:
            return memo[mask]
        v = (mask & -mask).bit_length() - 1
        rest = mask & ~(1 << v)
        best = rec(rest)
        nb = adj[v] & rest
        while nb:
            b = nb & -nb
            best = max(best, 1 + rec(rest & ~b))
            nb ^= b
        memo[mask] = best
        return best

    return rec((1 << V) - 1)


def hp_dfs(n, adj):
    """Hamiltonian path by depth-first search."""
    def dfs(v, seen, cnt):
        if cnt == n:
            return True
        nb = adj[v] & ~seen
        while nb:
            b = nb & -nb
            if dfs(b.bit_length() - 1, seen | b, cnt + 1):
                return True
            nb ^= b
        return False
    return any(dfs(v, 1 << v, 1) for v in range(n))


def double_factorial_odd(m):
    return math.prod(range(1, m, 2)) if m > 0 else 1


def haf_inclusion_exclusion(m, missing):
    """Haf(K_m minus F) = sum over matchings A in F of (-1)^|A| (m - 2|A| - 1)!!."""
    if m % 2:
        return 0
    total = 0
    F = list(missing)
    for r in range(len(F) + 1):
        for A in combinations(F, r):
            vs = [x for e in A for x in e]
            if len(set(vs)) == len(vs):
                total += (-1) ** r * double_factorial_odd(m - 2 * r)
    return total


def lagrange_coeffs(xs, ys):
    """Coefficients (constant first) of the interpolating polynomial over Q."""
    n = len(xs)
    coeffs = [Fraction(0)] * n
    for i in range(n):
        basis = [Fraction(1)]
        denom = Fraction(1)
        for j in range(n):
            if j != i:
                basis = [Fraction(0)] + basis
                for k in range(len(basis) - 1):
                    basis[k] -= xs[j] * basis[k + 1]
                denom *= xs[i] - xs[j]
        for k in range(n):
            coeffs[k] += ys[i] * basis[k] / denom
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs


# ---------------------------------------------------------------------------
# Independent recomputations
# ---------------------------------------------------------------------------

@recomputation
def hafnian_pfaffian_two_routes():
    """Haf/Pf by brute-force matchings with inversion signs vs the recursive
    expansion of check.py; Pf^2 = det for random skew matrices; boundary sizes."""
    for nv in range(0, 11):
        for _ in range(6 if nv <= 8 else 2):
            A = {(i, j): RNG.randint(-4, 4) for i, j in combinations(range(nv), 2)}
            for signed in (False, True):
                assert brute_F(nv, A, signed) == check.matching_sum(range(nv), check.weight_fn(A), signed)
            if nv % 2 == 0:
                M = [[0] * nv for _ in range(nv)]
                for (i, j), v in A.items():
                    M[i][j], M[j][i] = v, -v
                assert brute_F(nv, A, True) ** 2 == gauss_det(M)
    assert check.matching_sum([], check.weight_fn({}), True) == 1
    assert check.matching_sum([0, 1, 2], check.weight_fn({(0, 1): 1, (0, 2): 1, (1, 2): 1}), False) == 0
    for m in range(0, 13, 2):
        assert check.haf_graph(range(m), []) == double_factorial_odd(m)


@recomputation
def weights_by_vertex_bits():
    """Matching and Hamiltonian-cycle weights: each vertex contributes its bit
    once (matching) or twice (cycle), recomputed from random matchings/cycles."""
    for n in range(4, 13):
        verts = list(range(2 * n))
        for _ in range(20):
            RNG.shuffle(verts)
            m = [(verts[2 * i], verts[2 * i + 1]) for i in range(n)]
            assert sum((1 << a) + (1 << b) for a, b in m) == (1 << (2 * n)) - 1
    for n in range(3, 12):
        verts = list(range(n))
        RNG.shuffle(verts)
        assert sum((1 << verts[i]) + (1 << verts[(i + 1) % n]) for i in range(n)) == 2 * ((1 << n) - 1)


@recomputation
def petersen_numeric_points():
    """Petersen minors at random integer points vs the claimed monomials, by an
    independent determinant routine; polar identity by finite differences."""
    E5 = check.E5
    for _ in range(12):
        u = [RNG.choice([x for x in range(-7, 8) if x]) for _ in range(5)]
        G = check.petersen_G(u)
        for a in range(5):
            keep = [i for i, e in enumerate(E5) if a not in e]
            assert gauss_det(check.submatrix(G, keep, keep)) == -u[a] ** 6
        for a in range(5):
            for b, c in combinations([x for x in range(5) if x != a], 2):
                drop = {tuple(sorted((a, b))), tuple(sorted((a, c)))}
                keep = [i for i, e in enumerate(E5) if e not in drop]
                assert gauss_det(check.submatrix(G, keep, keep)) == 4 * u[a] ** 4 * u[b] ** 2 * u[c] ** 2
        for k, (a, b) in enumerate(E5):
            keep = [i for i in range(10) if i != k]
            rest = math.prod(u[x] for x in range(5) if x not in (a, b))
            assert gauss_det(check.submatrix(G, keep, keep)) == 16 * u[a] ** 3 * u[b] ** 3 * rest
        assert gauss_det(G) == 48 * math.prod(x * x for x in u)
        # Polar matrix of Q_u: coefficient of z_e z_f in Haf_6, finite differences.
        z = {e: RNG.randint(-3, 3) for e in E5}
        for i in range(5):
            z[(i, 5)] = u[i]
        f = lambda zz: brute_F(6, zz, False)
        for (a, e1), (b, e2) in combinations(list(enumerate(E5)), 2):
            assert mixed_difference(f, z, e1, e2) == G[a][b]


@recomputation
def petersen_char2_extension_field():
    """rank G(u) = 6 for every nonzero u in GF(4)^5 (GF(4) = F_2[x]/(x^2+x+1))."""
    mul = [[0] * 4 for _ in range(4)]
    for a in range(4):
        for b in range(4):
            r = 0
            for i in range(2):
                if (b >> i) & 1:
                    r ^= a << i
            if r & 4:
                r ^= 0b111
            mul[a][b] = r
    inv = {a: next(b for b in range(1, 4) if mul[a][b] == 1) for a in range(1, 4)}

    def rank4(M):
        A = [list(r) for r in M]
        rk = 0
        for c in range(10):
            p = next((i for i in range(rk, 10) if A[i][c]), None)
            if p is None:
                continue
            A[rk], A[p] = A[p], A[rk]
            iv = inv[A[rk][c]]
            A[rk] = [mul[iv][x] for x in A[rk]]
            for i in range(10):
                if i != rk and A[i][c]:
                    f = A[i][c]
                    A[i] = [x ^ mul[f][y] for x, y in zip(A[i], A[rk])]
            rk += 1
        return rk

    cnt = 0
    for code in range(1, 4 ** 5):
        u = [(code >> (2 * i)) & 3 for i in range(5)]
        assert rank4(check.petersen_G(u)) == 6
        cnt += 1
    assert cnt == 1023


@recomputation
def hessian_witnesses_finite_differences():
    """n = 4 witness minors, (n-2)-matching minors (Haf, Pf; n = 4, 5) and the
    M_r + K_{1,5} Petersen block, from finite differences of brute-force
    hafnians/Pfaffians and an independent determinant."""
    for name, wts, rows, expect in check.TEMPLATES_N4:
        f = lambda zz: brute_F(8, zz, False)
        H = [[mixed_difference(f, wts, p, q) for q in rows] for p in rows]
        assert gauss_det(H) == expect, name
    for n in (4, 5):
        V = 2 * n
        z = {(2 * i, 2 * i + 1): 1 for i in range(n - 2)}
        rows = list(combinations(range(V - 4, V), 2))
        for signed in (False, True):
            f = lambda zz: brute_F(V, zz, signed)
            H = [[mixed_difference(f, z, p, q) for q in rows] for p in rows]
            assert gauss_det(H) == -1
    for r in (1, 2):
        V = 2 * r + 6
        z = {(2 * i, 2 * i + 1): 1 for i in range(r)}
        W = list(range(2 * r + 1, V))
        for x in W:
            z[(2 * r, x)] = 1
        rows = list(combinations(W, 2))
        f = lambda zz: brute_F(V, zz, False)
        H = [[mixed_difference(f, z, p, q) for q in rows] for p in rows]
        G1 = check.petersen_G([1] * 5)
        assert H == G1     # W in increasing order matches E(K_5) order
        assert gauss_det(H) == 48
        assert gauss_det([row[1:] for row in H[1:]]) == 16


@recomputation
def erdos_gallai_brute_force():
    """Maximum edges with matching number <= r over all graphs on V <= 6
    vertices (brute force) equals the Erdos-Gallai formula and the maximum over
    Tutte-Berge structures; each structure on V <= 12 has the claimed matching
    number and edge count."""
    for V in range(1, 7):
        pairs = list(combinations(range(V), 2))
        best = {}
        for mask in range(1 << len(pairs)):
            adj = [0] * V
            s = 0
            for i, (a, b) in enumerate(pairs):
                if (mask >> i) & 1:
                    adj[a] |= 1 << b
                    adj[b] |= 1 << a
                    s += 1
            nu = matching_number(V, adj)
            best[nu] = max(best.get(nu, 0), s)
        for r in range(0, (V - 1) // 2 + 1):
            mx = max(v for k, v in best.items() if k <= r)
            assert mx == check.eg(V, r) == max(x[2] for x in check.tb_structures(V, r))
    for V in range(2, 13):
        for nu in range(0, (V - 1) // 2 + 1):
            for t, parts, s in check.tb_structures(V, nu):
                adj = [0] * V
                blocks = []
                start = t
                for c in parts:
                    blocks.append(list(range(start, start + c)))
                    start += c
                assert start == V
                for a, b in combinations(range(V), 2):
                    if a < t or any(a in bl and b in bl for bl in blocks):
                        adj[a] |= 1 << b
                        adj[b] |= 1 << a
                assert sum(bin(x).count("1") for x in adj) // 2 == s
                assert matching_number(V, adj) == nu


@recomputation
def tutte_berge_alternative_enumeration():
    """Tutte-Berge structures above C(2n-3, 2) for n = 4..12 by enumerating all
    multisets of odd parts with combinations_with_replacement."""
    from itertools import combinations_with_replacement
    for n in range(4, 13):
        V = 2 * n
        hits = []
        for t in range(0, n - 1):
            k = t + 4
            odd = list(range(1, V - t + 1, 2))
            for parts in combinations_with_replacement(odd, k):
                if sum(parts) == V - t:
                    s = math.comb(t, 2) + t * (V - t) + sum(math.comb(c, 2) for c in parts)
                    if s > math.comb(2 * n - 3, 2):
                        hits.append((t, parts, s))
        expect = {4: [(2, (1,) * 6, 13)], 5: [(3, (1,) * 7, 24)], 6: [(4, (1,) * 8, 38)]}.get(n, [])
        assert hits == expect
    assert 1 + 13 + math.comb(13, 2) == 92
    assert 1 + 21 + math.comb(21, 2) == 232
    assert 1 + 32 == 33


@recomputation
def alpha_values_inclusion_exclusion():
    """alpha values and the Haf_10 normalisers 945, 840, 750, 735 by
    inclusion-exclusion over matchings of deleted edges."""
    assert haf_inclusion_exclusion(12, []) == 10395
    assert haf_inclusion_exclusion(12, [(0, 1)]) == 9450
    assert haf_inclusion_exclusion(12, [(0, 1), (2, 3)]) == 8610
    assert haf_inclusion_exclusion(12, [(0, 1), (0, 2)]) == 8505
    assert haf_inclusion_exclusion(10, []) == 945
    assert haf_inclusion_exclusion(10, [(0, 1)]) == 840
    assert haf_inclusion_exclusion(10, [(0, 1), (2, 3)]) == 750
    assert haf_inclusion_exclusion(10, [(0, 1), (0, 2)]) == 735
    for missing in ([], [(0, 1)], [(0, 1), (2, 3)], [(0, 1), (0, 2)]):
        for i in range(13):
            rest = [c for c in range(13) if c != i]
            sub = [(rest.index(a), rest.index(b)) for a, b in missing if a in rest and b in rest]
            assert check.haf_graph(rest, missing) == haf_inclusion_exclusion(12, sub)
    for x in (10395, 9450, 8610, 8505):
        ps, cof = check.primes_dividing_le(x, 41)
        assert cof == 1


def rand_V0(alpha, fixed):
    """Random vector u with prescribed leading entries `fixed`, random middle
    entries and last entry solved from sum alpha_i u_i = 0."""
    u = [Fraction(x) for x in fixed]
    while len(u) < 12:
        u.append(Fraction(RNG.randint(-5, 5)))
    u.append(-sum(a * x for a, x in zip(alpha, u)) / alpha[12])
    return u


def direct_T(missing, u, v, w):
    hc = {}
    total = Fraction(0)
    for i in range(13):
        if not u[i]:
            continue
        for j in range(13):
            if j == i or not v[j]:
                continue
            for k in range(13):
                if k == i or k == j or not w[k]:
                    continue
                key = tuple(sorted((i, j, k)))
                if key not in hc:
                    rest = [c for c in range(13) if c not in key]
                    sub = [(rest.index(a), rest.index(b)) for a, b in missing if a in rest and b in rest]
                    hc[key] = haf_inclusion_exclusion(10, sub)
                total += u[i] * v[j] * w[k] * hc[key]
    return total


@recomputation
def trilinear_forms_random_points():
    """Theorem 14 normal forms at random points of V_0 (direct triple sums with
    inclusion-exclusion hafnians), independent of the basis computation."""
    F = Fraction
    P3 = lambda u, v, w, R: sum(u[i] * v[i] * w[i] for i in R)
    P2 = lambda x, y, R: sum(x[i] * y[i] for i in R)
    # d = 0.
    al = [10395] * 13
    for _ in range(2):
        u, v, w = rand_V0(al, []), rand_V0(al, []), rand_V0(al, [])
        assert direct_T([], u, v, w) == 945 * 2 * P3(u, v, w, range(13))
    # d = 1.
    al = [10395, 10395] + [9450] * 11
    R = range(2, 13)
    for _ in range(2):
        u, v, w = rand_V0(al, []), rand_V0(al, []), rand_V0(al, [])
        A = lambda x: x[0] + x[1]
        b = lambda x: x[0] - x[1]
        pred = (2 * P3(u, v, w, R) - F(1, 40) * (A(u) * P2(v, w, R) + A(v) * P2(u, w, R) + A(w) * P2(u, v, R))
                + F(1793, 2000) * A(u) * A(v) * A(w)
                + F(99, 160) * (A(u) * b(v) * b(w) + A(v) * b(u) * b(w) + A(w) * b(u) * b(v)))
        assert direct_T([(0, 1)], u, v, w) == 840 * pred
    # d = 2 disjoint, S_u = S_v = 0.
    al = [9450] * 4 + [8610] * 9
    R = range(4, 13)
    a_, b_, e_, lam = F(3717, 16400), F(63, 200), F(2457, 8200), F(23, 1025)
    for _ in range(2):
        def s0():
            x = [RNG.randint(-4, 4) for _ in range(3)]
            return rand_V0(al, x + [-sum(x)])
        u, v, w = s0(), s0(), rand_V0(al, [])
        blk = lambda x: (x[0] + x[1] - x[2] - x[3], x[0] - x[1], x[2] - x[3])
        Sw = sum(w[:4])
        Dw, xw, yw = blk(w)
        M3 = [[a_ * Sw, b_ * xw, -b_ * yw], [b_ * xw, b_ * Dw + e_ * Sw, 0], [-b_ * yw, 0, -b_ * Dw + e_ * Sw]]
        bu, bv = blk(u), blk(v)
        quad = sum(bu[p] * M3[p][q] * bv[q] for p in range(3) for q in range(3))
        pred = 2 * P3(u, v, w, R) - lam * Sw * P2(u, v, R) + quad
        assert direct_T([(0, 1), (2, 3)], u, v, w) == 750 * pred
    # d = 2 adjacent, L_u = L_v = 0.
    al = [10395, 9450, 9450] + [8505] * 10
    R = range(3, 13)
    lama = F(2, 63)
    for _ in range(2):
        def l0():
            e0, x1 = RNG.randint(-4, 4), RNG.randint(-4, 4)
            return rand_V0(al, [e0, x1, -2 * e0 - x1])
        u, v, w = l0(), l0(), rand_V0(al, [])
        Lw, Ew, xw = 2 * w[0] + w[1] + w[2], w[0], w[1] - w[2]
        M2 = [[F(160, 63) * Lw - 2 * Ew, -F(9, 7) * xw], [-F(9, 7) * xw, F(5, 7) * Lw - F(9, 7) * Ew]]
        bu, bv = (u[0], u[1] - u[2]), (v[0], v[1] - v[2])
        quad = sum(bu[p] * M2[p][q] * bv[q] for p in range(2) for q in range(2))
        pred = 2 * P3(u, v, w, R) - lama * Lw * P2(u, v, R) + quad
        assert direct_T([(0, 1), (0, 2)], u, v, w) == 735 * pred


def uhc_brute(n, z):
    """UHC_n(z): sum over all n! vertex orders of the cyclic product, / 2n."""
    total = 0
    for p in permutations(range(n)):
        prod = 1
        for i in range(n):
            a, b = p[i], p[(i + 1) % n]
            prod *= z.get((min(a, b), max(a, b)), 0)
            if prod == 0:
                break
        total += prod
    assert total % (2 * n) == 0
    return total // (2 * n)


@recomputation
def uhc_hessian_finite_differences():
    """UHC Hessian entries by finite differences of a brute-force UHC_n vs the
    cycle-counting formula of check.py (random graphs, n = 5, 6; entries n = 7)."""
    for n in (5, 6):
        E = check.UHC[n][0]
        for _ in range(3):
            S = [e for e in E if RNG.randrange(5) < 2]
            z = {e: 1 for e in S}
            zi = {check.UHC[n][1][e]: 1 for e in S}
            for e, f in combinations(E, 2):
                assert mixed_difference(lambda zz: uhc_brute(n, zz), z, e, f) == \
                    check.uhc_hess(n, zi, check.UHC[n][1][e], check.UHC[n][1][f])
    n = 7
    E = check.UHC[n][0]
    S = E[:9]
    z = {e: 1 for e in S}
    zi = {check.UHC[n][1][e]: 1 for e in S}
    for e, f in RNG.sample(list(combinations(E, 2)), 12):
        assert mixed_difference(lambda zz: uhc_brute(n, zz), z, e, f) == \
            check.uhc_hess(n, zi, check.UHC[n][1][e], check.UHC[n][1][f])


@recomputation
def k4_polynomials_by_interpolation():
    """Weighted K_4 minors as polynomials in t from exact evaluation at integer
    points and Lagrange interpolation over Q (entries have degree <= 2 in t, so
    the 4x4 determinant has degree <= 8 and the 3x3 minor degree <= 6)."""
    def hp_matrix(wt):
        M = [[0] * 4 for _ in range(4)]
        for p in permutations(range(4)):
            prod = 1
            for i in range(3):
                prod *= wt[(min(p[i], p[i + 1]), max(p[i], p[i + 1]))]
            M[p[0]][p[3]] += prod
        return M
    xs = list(range(0, 10))
    ys4, ys3 = [], []
    for t in xs:
        wt = {(0, 1): 1, (0, 2): 1, (0, 3): 1, (1, 2): t, (1, 3): 1, (2, 3): t + 1}
        ys4.append(gauss_det(hp_matrix(wt)))
        wt = {(0, 1): 1, (0, 2): 1, (0, 3): 1, (1, 2): 1, (1, 3): t, (2, 3): 0}
        M = hp_matrix(wt)
        ys3.append(gauss_det([[M[r][c] for c in (0, 2, 3)] for r in (0, 1, 2)]))
    assert lagrange_coeffs(xs, ys4) == [0, -16, -55, -82, -55, -16]
    assert lagrange_coeffs(xs, ys3) == [0, 0, 1, -1]
    assert math.gcd(16, 55, 82) == 1
    # In characteristic 2: -t(16t^4+55t^3+82t^2+55t+16) = t^2 (t+1)^2 = t^4 + t^2.
    assert [c % 2 for c in [0, -16, -55, -82, -55, -16]] == [0, 0, 1, 0, 1, 0]
    # The check.py polynomials agree.
    assert check.POLY_K4 == check.upoly([0, -16, -55, -82, -55, -16])


@recomputation
def linear_factor_two_algorithms():
    """No-linear-factor test by forced propagation vs check.py's brute force,
    on the K_{1,4} and K_2 v 5K_1 cubics, random monomial sets and products."""
    def propagate(monos):
        allv = sorted({v for m in monos for v in m})
        for v0 in allv:
            inA, outA = {v0}, set()
            ok, changed = True, True
            while changed and ok:
                changed = False
                for m in monos:
                    hi = [v for v in m if v in inA]
                    if len(hi) >= 2:
                        ok = False
                        break
                    if len(hi) == 1:
                        for v in m:
                            if v not in inA and v not in outA:
                                outA.add(v)
                                changed = True
                    else:
                        rem = [v for v in m if v not in outA]
                        if not rem:
                            ok = False
                            break
                        if len(rem) == 1:
                            inA.add(rem[0])
                            changed = True
            if ok:
                return False   # possibly has a linear factor
        return True
    n = 5
    E, idx, _ = check.UHC[5]
    star = {idx[(0, j)] for j in range(1, 5)}
    m5 = check.uhc_c3(5, star)
    assert len(m5) == 12 and propagate(list(m5)) and check.no_linear_factor(list(m5))
    n = 7
    E, idx, _ = check.UHC[7]
    z0 = [(0, v) for v in range(2, 7)] + [(1, 5), (1, 6)]
    m7 = check.uhc_c3(7, {idx[e] for e in z0})
    assert len(m7) == 24 and set(m7.values()) == {1}
    assert propagate(list(m7)) and check.no_linear_factor(list(m7))
    # Positive control: (y0 + y1)(y2 y3 + y4 y5) has a linear factor.
    prod_monos = [(0, 2, 3), (0, 4, 5), (1, 2, 3), (1, 4, 5)]
    assert not check.no_linear_factor(prod_monos) and not propagate(prod_monos)
    for _ in range(200):
        nv = RNG.randint(4, 8)
        monos = list({tuple(sorted(RNG.sample(range(nv), 3))) for _ in range(RNG.randint(2, 10))})
        if propagate(monos):
            assert check.no_linear_factor(monos)


@recomputation
def graph_classes_burnside_and_labelled_count():
    """Number of isomorphism classes on 6 and 7 vertices by Burnside's lemma;
    number of labelled 6-vertex graphs without a Hamiltonian path by direct
    enumeration (DFS) vs the orbit sum over check.py's classes."""
    for n, expect in ((6, 156), (7, 1044)):
        pairs = list(combinations(range(n), 2))
        total = 0
        for p in permutations(range(n)):
            seen, cyc = set(), 0
            for e in pairs:
                if e in seen:
                    continue
                cyc += 1
                f = e
                while f not in seen:
                    seen.add(f)
                    f = tuple(sorted((p[f[0]], p[f[1]])))
            total += 2 ** cyc
        assert total % math.factorial(n) == 0 and total // math.factorial(n) == expect
    n = 6
    pairs = list(combinations(range(n), 2))
    nonhp_labelled = 0
    for mask in range(1 << 15):
        adj = [0] * n
        for i, (a, b) in enumerate(pairs):
            if (mask >> i) & 1:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
        if not hp_dfs(n, adj):
            nonhp_labelled += 1
    orbit_sum = 0
    for es in check.graph_classes(6):
        adj = check.adjacency(6, es)
        if not check.has_ham_path(6, adj):
            orbit_sum += math.factorial(6) // check.canon(6, adj)[1]
    assert orbit_sum == nonhp_labelled
    # Hamiltonian path detection: DFS vs dynamic programme, all 1024 graphs on 5 vertices.
    pairs5 = list(combinations(range(5), 2))
    for mask in range(1 << 10):
        adj = [0] * 5
        for i, (a, b) in enumerate(pairs5):
            if (mask >> i) & 1:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
        assert hp_dfs(5, adj) == check.has_ham_path(5, adj)


@recomputation
def critical_locus_small_fields():
    """Crit(F_4) = {0} for Haf_4 and Pf_4 over F_2, F_3 and F_5 by brute force
    (partial derivatives by finite differences of brute-force F_4)."""
    from itertools import product
    E4 = list(combinations(range(4), 2))
    for p in (2, 3, 5):
        for signed in (False, True):
            crit = 0
            for vals in product(range(p), repeat=6):
                z = dict(zip(E4, vals))
                f0 = brute_F(4, z, signed)
                if all((brute_F(4, {**z, e: z[e] + 1}, signed) - f0) % p == 0 for e in E4):
                    crit += 1
            assert crit == 1


@recomputation
def bound_formulas_extended_range():
    """Closed forms N - eg(2n, n - j) for j = 2, 3, 4 and n up to 300."""
    for n in range(5, 301):
        N = n * (2 * n - 1)
        assert N - check.eg(2 * n, n - 2) == min(6 * n - 6, math.comb(n + 2, 2))
        assert N - check.eg(2 * n, n - 3) == min(10 * n - 15, math.comb(n + 3, 2))
        assert N - check.eg(2 * n, n - 4) == min(14 * n - 28, math.comb(n + 4, 2))
        if n >= 9:
            assert check.h2_bound(n) == 9 * n - 14
        else:
            assert check.h2_bound(n) < 9 * n - 14
    assert check.eg(1, 0) == 0 and check.eg(5, 0) == 0


# ---------------------------------------------------------------------------
# Mutation tests
# ---------------------------------------------------------------------------

MUTATIONS = [
    ("witness edge sign in W_K26",
     "    (0, 2): -1, (0, 3): 1, (0, 4): -1, (0, 5): 1, (0, 6): 1, (0, 7): 1,\n    (1, 2): -1, (1, 3): 1, (1, 4): 1,",
     "    (0, 2): -1, (0, 3): 1, (0, 4): -1, (0, 5): 1, (0, 6): 1, (0, 7): 1,\n    (1, 2): -1, (1, 3): 1, (1, 4): -1,"),
    ("K_{2,6} minor value 4096 -> 2048",
     '("K26", W_K26, ROWS_K26, 4096)', '("K26", W_K26, ROWS_K26, 2048)'),
    ("drop edge (1,7) from the M_1 + K_{1,5} witness",
     "W_M1_K15 = {(0, 2): 1, (1, 3): 1, (1, 4): 1, (1, 5): 1, (1, 6): 1, (1, 7): 1}",
     "W_M1_K15 = {(0, 2): 1, (1, 3): 1, (1, 4): 1, (1, 5): 1, (1, 6): 1}"),
    ("hafnian bound 9n - 14 -> 9n - 13",
     "def h1_bound(n):\n    return 9 * n - 14", "def h1_bound(n):\n    return 9 * n - 13"),
    ("d = 1 normal-form coefficient 1/40 -> 1/41",
     "F(1, 40) * (Au * P2(v, w)", "F(1, 41) * (Au * P2(v, w)"),
    ("alpha value 9450 -> 9451",
     "assert c1.alpha == [10395, 10395] + [9450] * 11", "assert c1.alpha == [10395, 10395] + [9451] * 11"),
    ("UHC_6 coefficient-one graph count 6 -> 5",
     'assert c["coeff1"] == 6 and c["path_plus_point"] == 2', 'assert c["coeff1"] == 5 and c["path_plus_point"] == 2'),
    ("Petersen 9x9 minor 16 -> 8",
     "assert laplace_det(submatrix(G, keep, keep)) == 16 * mono",
     "assert laplace_det(submatrix(G, keep, keep)) == 8 * mono"),
    ("n = 4 mask count 92 -> 91", "    assert cnt == 92\n", "    assert cnt == 91\n"),
    ("K_4 + K_1 polynomial coefficient 55 -> 54",
     "POLY_K4 = upoly([0, -16, -55, -82, -55, -16])", "POLY_K4 = upoly([0, -16, -54, -82, -55, -16])"),
    ("Tutte-Berge K_13 + 3K_1 edge count 78 -> 77",
     "[(0, (1, 1, 1, 13), 78), (6, (1,) * 10, 75)]", "[(0, (1, 1, 1, 13), 77), (6, (1,) * 10, 75)]"),
    ("number of 7-vertex graph classes 1044 -> 1043",
     "((6, 156), (7, 1044))", "((6, 156), (7, 1043))"),
    ("disjoint-case lambda 23/1025 -> 23/1024",
     "lam = F(23, 1025)", "lam = F(23, 1024)"),
    ("Petersen determinant 48 -> 47",
     "assert laplace_det(G) == 48 * mono", "assert laplace_det(G) == 47 * mono"),
    ("adjacent-case M2 entry 5/7 -> 4/7",
     "F(5, 7) * L - F(9, 7) * E", "F(4, 7) * L - F(9, 7) * E"),
    ("drop edge (0,3) from K_{3,7}",
     "b37 = [(i, j) for i in hubs for j in leaves]", "b37 = [(i, j) for i in hubs for j in leaves if (i, j) != (0, 3)]"),
    ("(n-2)-matching minor -1 -> +1",
     "                H = polar_matrix(V, z, rows, signed)\n                assert bareiss_det(H) == -1",
     "                H = polar_matrix(V, z, rows, signed)\n                assert bareiss_det(H) == 1"),
    ("zero the first row and column of the disjoint-case witness form",
     "    Md = cd.M_of_w(wd, 750)\n",
     "    Md = cd.M_of_w(wd, 750)\n    Md = [[0] * 12] + [[0] + r[1:] for r in Md[1:]]\n"),
    ("zero the first row and column of the adjacent-case witness form",
     "    Ma = ca.M_of_w(wa, 735)\n",
     "    Ma = ca.M_of_w(wa, 735)\n    Ma = [[0] * 12] + [[0] + r[1:] for r in Ma[1:]]\n"),
    ("directed-to-undirected substitution: give the forced edges a variable",
     "            add(a, b, None)                      # forced edge, weight 1",
     "            add(a, b, (\"forced\", a, b))"),
    ("UHC_5 star cubic monomial count 12 -> 11",
     "assert len(mons) == 12 and set(mons.values()) == {1}", "assert len(mons) == 11 and set(mons.values()) == {1}"),
]


def n_sections():
    """Number of sections in check.py's SECTIONS list (imported, not parsed)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("check_sections", os.path.join(HERE, "check.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)          # main() is guarded; import only builds check.py's data tables
    k = len(mod.SECTIONS)
    assert k >= 9
    return k


def run_mutations():
    src = open(os.path.join(HERE, "check.py"), encoding="utf-8").read()
    rejected = 0
    with tempfile.TemporaryDirectory() as td:
        for label, old, new in MUTATIONS:
            assert src.count(old) == 1, label
            path = os.path.join(td, "check.py")
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(src.replace(old, new))
            res = subprocess.run([sys.executable, "-B", path], capture_output=True, text=True, timeout=120)
            assert res.returncode != 0, label
            assert "AssertionError" in res.stderr, (label, res.stderr[-500:])
            assert "check: all assertions held" not in res.stdout, label
            rejected += 1
            print("mutation rejected: " + label)
    return rejected


def main():
    for fn in RECOMPUTATIONS:
        fn()
        print("recomputation agreed: " + fn.__name__)
    res = subprocess.run([sys.executable, "-B", os.path.join(HERE, "check.py")], capture_output=True, text=True, timeout=120)
    assert res.returncode == 0 and res.stdout.strip().splitlines()[-1].startswith("check: all assertions held")
    res = subprocess.run([sys.executable, "-B", "-O", os.path.join(HERE, "check.py")], capture_output=True, text=True, timeout=60)
    assert res.returncode == 2 and "Verification requires assertions" in res.stdout
    # A partial run (one section named as many times as there are sections) must not print the closing line.
    res = subprocess.run([sys.executable, "-B", os.path.join(HERE, "check.py")] + ["weights"] * n_sections(),
                         capture_output=True, text=True, timeout=60)
    assert res.returncode == 0 and "all assertions held" not in res.stdout
    m = run_mutations()
    assert m >= 8
    print("stress: all assertions held: %d independent recomputations, %d mutations rejected" % (len(RECOMPUTATIONS), m))


if __name__ == "__main__":
    main()
