#!/usr/bin/env python3
"""Stress tests for the finite inputs of the gamma_{6,3} proof.

This file shares no code with check.py. It recomputes the finite facts by other routes and
asserts the results:
  A. minima, kissing numbers, perfection and gamma_6^6 of the seven perfect forms, found by
     enumerating a box whose size comes from the Cauchy-Schwarz bound
     z_i^2 <= (z^T P z) (P^{-1})_{ii}, instead of Fincke-Pohst;
  B. the shells of E6* up to squared norm 10/3 in integer coordinates (Gram 3 G^{-1});
  C. the identities of Lemma 3.2, tested as bilinear forms on the root basis of E6, so that
     every quantity is an integer and the H-model of check.py is not used;
  D. all 2925 triples of minimal vectors: det(3 G_N) in {0, 36, 54}, divisibility by 18 for
     every independent triple, and sign alignment of the det^2 = 2 triples;
  E. boundary cases: E6* meets the threshold 4096/243 with equality; the inequality
     H <= 2 of Lemma 3.5 on an exact rational grid, with equality at s = alpha = beta = gamma = 1
     (a sanity check of a proved inequality, not a proof);
  F. mutations: corrupted inputs must be rejected.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

CARTAN_E6 = [
    [2, -1, 0, 0, 0, 0],
    [-1, 2, -1, 0, 0, 0],
    [0, -1, 2, -1, 0, -1],
    [0, 0, -1, 2, -1, 0],
    [0, 0, 0, -1, 2, 0],
    [0, 0, -1, 0, 0, 2],
]


def det(M):
    """Exact determinant by cofactor expansion along the first row (small n only)."""
    n = len(M)
    if n == 1:
        return F(M[0][0])
    total = F(0)
    for j in range(n):
        if M[0][j] == 0:
            continue
        minor = [row[:j] + row[j + 1:] for row in M[1:]]
        total += (-1) ** j * F(M[0][j]) * det(minor)
    return total


def inverse(M):
    """Exact inverse via the adjugate."""
    n = len(M)
    d = det(M)
    assert d != 0
    adj = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            minor = [row[:j] + row[j + 1:] for k, row in enumerate(M) if k != i]
            adj[j][i] = (-1) ** (i + j) * det(minor)
    return [[adj[i][j] / d for j in range(n)] for i in range(n)]


def qf(P, z):
    return sum(P[i][j] * z[i] * z[j] for i in range(len(z)) for j in range(len(z)))


def box_vectors(P, bound):
    """All nonzero integer z with z^T P z <= bound, by a Cauchy-Schwarz box."""
    n = len(P)
    Pinv = inverse(P)
    radii = []
    for i in range(n):
        r2 = F(bound) * Pinv[i][i]
        r = isqrt(r2.numerator // r2.denominator)
        while (r + 1) ** 2 <= r2:
            r += 1
        radii.append(r)
    out = []
    for z in product(*[range(-r, r + 1) for r in radii]):
        if any(z):
            v = qf(P, z)
            if v <= bound:
                out.append((v, z))
    return out


def rank(rows):
    M = [[F(x) for x in r] for r in rows]
    rk, ncol = 0, len(M[0])
    for c in range(ncol):
        piv = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c] / M[rk][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk


def form_data(P):
    """Minimum, minimal vectors, kissing number, perfection rank and gamma^6 of P."""
    m = min(P[i][i] for i in range(6))
    vecs = box_vectors(P, m)
    mn = min(v for v, _ in vecs)
    mins = [z for v, z in vecs if v == mn]
    rk = rank([[z[i] * z[j] for i in range(6) for j in range(i, 6)] for z in mins])
    return mn, len(mins), rk, F(mn) ** 6 / det(P)


def tridiag(n):
    return [[2 if i == j else (-1 if abs(i - j) == 1 else 0) for j in range(n)] for i in range(n)]


def forms():
    E6inv = inverse(CARTAN_E6)
    D6 = [[2, -1, 0, 0, 0, 0], [-1, 2, -1, 0, 0, 0], [0, -1, 2, -1, 0, 0],
          [0, 0, -1, 2, -1, -1], [0, 0, 0, -1, 2, 0], [0, 0, 0, -1, 0, 2]]
    P64 = [[4, 1, 2, 2, 2, 2], [1, 4, 2, 2, 2, 2], [2, 2, 4, 1, 1, 2],
           [2, 2, 1, 4, 1, 2], [2, 2, 1, 1, 4, 2], [2, 2, 2, 2, 2, 4]]
    P65 = [[4, -1, -2, 1, 1, -2], [-1, 4, -1, -2, 1, 1], [-2, -1, 4, -1, -2, 1],
           [1, -2, -1, 4, -1, -2], [1, 1, -2, -1, 4, -1], [-2, 1, 1, -2, -1, 4]]
    P66 = [[4, 1, 2, 2, 2, 2], [1, 4, 2, 2, 2, 2], [2, 2, 4, 1, 2, 2],
           [2, 2, 1, 4, 2, 2], [2, 2, 2, 2, 4, 1], [2, 2, 2, 2, 1, 4]]
    return {
        "E6": CARTAN_E6,
        "E6*": [[int(3 * x) for x in row] for row in E6inv],
        "D6": D6, "P6.4": P64, "P6.5": P65, "P6.6": P66, "A6": tridiag(6),
    }


EXPECTED = {
    "E6": (2, 72, F(64, 3)), "E6*": (4, 54, F(4096, 243)), "D6": (2, 60, F(16)),
    "P6.4": (4, 44, F(1024, 81)), "P6.5": (4, 42, F(4096, 343)),
    "P6.6": (4, 42, F(4096, 351)), "A6": (2, 42, F(64, 7)),
}
THRESH = F(4096, 243)


def part_a():
    seen = set()
    for name, P in forms().items():
        mn, kiss, rk, g6 = form_data(P)
        assert (mn, kiss, g6) == EXPECTED[name], (name, mn, kiss, g6)
        assert rk == 21, (name, rk)
        assert g6 not in seen
        seen.add(g6)
        if name == "E6":
            assert g6 > THRESH
        elif name == "E6*":
            assert g6 == THRESH
        else:
            assert g6 < THRESH
    print("A. Seven perfect forms recomputed by Cauchy-Schwarz box enumeration: minima, "
          "kissing numbers 72/54/60/44/42/42/42, rank 21, gamma^6 values agree.")


def e6_dual_data():
    """Shells of E6* in dual-basis coordinates z, Gram 3 G^{-1} (integer)."""
    G3 = [[int(3 * x) for x in row] for row in inverse(CARTAN_E6)]
    vecs = box_vectors(G3, 10)
    shells = {}
    for v, z in vecs:
        shells.setdefault(v, []).append(z)
    return G3, shells


def part_b():
    G3, shells = e6_dual_data()
    counts = {F(v, 3): len(zs) for v, zs in shells.items()}
    assert counts == {F(4, 3): 54, F(2): 72, F(10, 3): 432}, counts
    print("B. Shells of E6* up to squared norm 10/3 recomputed: 54, 72, 432 vectors.")
    return G3, shells


def canon(z):
    return z if next(c for c in z if c) > 0 else tuple(-c for c in z)


def part_c(G3, shells):
    """Lemma 3.2 as bilinear forms on the root basis alpha_1..alpha_6.

    A vector w of E6* with dual coordinates z has <w, alpha_i> = z_i. A root s of E6 with
    root coordinates r has <s, alpha_i> = (C r)_i. The identity sum w w^T = I + s s^T holds
    iff sum_w z_i z_j = C_ij + (C r)_i (C r)_j for all i, j.
    """
    C = CARTAN_E6
    mins = sorted({canon(z) for z in shells[4]})
    assert len(mins) == 27
    roots = box_vectors(C, 2)
    roots = sorted({canon(r) for v, r in roots if v == 2})
    assert len(roots) == 36

    def ip_dual(z1, z2):
        return F(qf2(G3, z1, z2), 3)

    def holds(ws, sv):
        for i in range(6):
            for j in range(6):
                lhs = sum(w[i] * w[j] for w in ws)
                if lhs != C[i][j] + sv[i] * sv[j]:
                    return False
        return True

    n6 = 0
    for r in roots:
        sv = [sum(C[i][k] * r[k] for k in range(6)) for i in range(6)]
        hit = []
        for z in mins:
            p = sum(z[i] * r[i] for i in range(6))  # <w, s>, an integer
            if abs(p) == 1:
                hit.append(z if p == 1 else tuple(-c for c in z))
        assert len(hit) == 12
        w0 = hit[0]
        S6 = [w0] + [w for w in hit[1:] if ip_dual(w0, w) == F(1, 3)]
        assert len(S6) == 6 and holds(S6, sv)
        n6 += 1
    n7 = 0
    for u, v in combinations(mins, 2):
        p = ip_dual(u, v)
        if abs(p) != F(1, 3):
            continue
        if p < 0:
            v = tuple(-c for c in v)
        t = tuple(a + b for a, b in zip(u, v))
        # u + v is in E6*; its pairing with alpha_i is t_i.
        S5 = []
        for w in mins:
            a, b = ip_dual(w, u), ip_dual(w, v)
            if (a, b) == (F(2, 3), F(2, 3)):
                S5.append(w)
            elif (a, b) == (F(-2, 3), F(-2, 3)):
                S5.append(tuple(-c for c in w))
        assert len(S5) == 5
        assert holds([u, v] + S5, list(t))
        n7 += 1
    assert (n6, n7) == (36, 216)
    print("C. Lemma 3.2 identities recomputed in integer root coordinates: 36 roots, 216 pairs.")
    return mins


def qf2(P, x, y):
    return sum(P[i][j] * x[i] * y[j] for i in range(6) for j in range(6))


def part_d(G3, mins):
    hist = {}
    for a, b, c in combinations(mins, 3):
        M = [[qf2(G3, x, y) for y in (a, b, c)] for x in (a, b, c)]  # this is 3 G_N
        d = int(det(M))
        hist[d] = hist.get(d, 0) + 1
        if d:
            assert d % 18 == 0, d
        if d == 54:
            b2 = b if M[0][1] > 0 else tuple(-x for x in b)
            c2 = c if M[0][2] > 0 else tuple(-x for x in c)
            assert qf2(G3, a, b2) == qf2(G3, a, c2) == qf2(G3, b2, c2) == 1
    assert hist == {0: 45, 36: 2160, 54: 720}, hist
    print("D. 2925 triples: det(3G_N) = 0 (45), 36 (2160), 54 (720); every nonzero value "
          "divisible by 18; det^2 = 2 triples align to inner products +1/3.")


def part_e():
    assert EXPECTED["E6*"][2] == THRESH
    # Lemma 3.5 inequality H <= 2 on an exact grid (sanity check of a proved inequality).
    step = 6
    grid01 = [F(i, step) for i in range(0, step + 1)]
    grid_s = [F(i, step) for i in range(1, step + 1)]
    gridm11 = [F(i, step) for i in range(-step, step + 1)]
    worst = F(-1)
    for s in grid_s:
        for al in grid01:
            for be in grid01:
                for ga in gridm11:
                    # fourth minimality inequality, in the normalised variables:
                    # 2(x + y - z) <= a + b  <=>  s*al + s*be - ga <= s + 1
                    if s * al + s * be - ga > s + 1:
                        continue
                    H = s * al ** 2 + ga ** 2 + s * be ** 2 - s * al * be * ga
                    assert H <= 2, (s, al, be, ga, H)
                    worst = max(worst, H)
    assert worst == 2
    print("E. Boundary: E6* attains the threshold 4096/243; H <= 2 on a 1/6-grid with "
          "maximum 2 (attained at s = alpha = beta = gamma = 1).")


def part_f():
    caught = 0
    P = forms()["P6.5"]
    bad = [row[:] for row in P]
    bad[0][1] = bad[1][0] = 0
    try:
        mn, kiss, rk, g6 = form_data(bad)
        assert (mn, kiss, g6) == EXPECTED["P6.5"] and rk == 21
    except AssertionError:
        caught += 1
    try:  # swap the roles of D6 and E6: D6 must not clear the threshold of Prop. 3.4(2)
        assert form_data(forms()["D6"])[3] >= THRESH
    except AssertionError:
        caught += 1
    G3, shells = e6_dual_data()
    try:  # drop the 10/3 shell: the census must notice
        counts = {F(v, 3): len(zs) for v, zs in shells.items() if v != 10}
        assert counts == {F(4, 3): 54, F(2): 72, F(10, 3): 432}
    except AssertionError:
        caught += 1
    try:  # a wrong divisibility modulus must fail on the triple census
        mins = sorted({canon(z) for z in shells[4]})
        for a, b, c in combinations(mins, 3):
            M = [[qf2(G3, x, y) for y in (a, b, c)] for x in (a, b, c)]
            d = int(det(M))
            if d:
                assert d % 27 == 0
    except AssertionError:
        caught += 1
    try:  # weaken the corner bound of Prop. 3.6 to 7/12 and lower diagonal 5/4: must fail
        x = F(7, 12)
        g = F(5, 4) ** 3 + 2 * x ** 3 - F(5, 4) * 3 * x ** 2
        assert g > F(4, 3)
    except AssertionError:
        caught += 1
    try:  # Lemma 3.5 without the fourth minimality inequality: H <= 2 must fail
        s, al, be, ga = F(1), F(1), F(1), F(-1)
        assert s * al ** 2 + ga ** 2 + s * be ** 2 - s * al * be * ga <= 2
    except AssertionError:
        caught += 1
    assert caught == 6, caught
    print(f"F. Mutations: {caught}/6 corrupted inputs rejected.")


def main():
    part_a()
    G3, shells = part_b()
    mins = part_c(G3, shells)
    part_d(G3, mins)
    part_e()
    part_f()
    print("All stress checks succeeded.")


if __name__ == "__main__":
    main()
