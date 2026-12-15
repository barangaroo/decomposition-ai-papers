#!/usr/bin/env python3
"""Second, independently written exact check of the finite inequalities in Sections 3-5.

Everything is integer or Fraction arithmetic. Every verdict line is printed only after
the assertions above it have passed; a failed check raises AssertionError (exit code 1).

Model.  L is an even lattice with minimum norm m (Leech: m = 4, n = 24; E8: m = 2, n = 8).
A configuration of k lattice vectors is described by its Gram matrix G.  Every real
configuration satisfies two necessary conditions, which we call "admissible":
  (a) G is positive semidefinite (all principal minors >= 0), and
  (b) every integer combination c with |c_i| <= COEF has c^T G c = 0 or c^T G c >= m.
We enumerate ALL integer Gram data that pass (a) and (b) and test the required inequality
on every one of them.  Since real configurations form a subset, the inequality then holds
for every real configuration.  (Passing (a),(b) is not claimed to be sufficient.)

What is checked (paper numbering):
  Lemma 3.2 / 4.1  short shells: for 0 < N <= N_max the point p = v/4 satisfies every
                   Voronoi inequality from vectors of norm M < 4|p|^2 ... except the listed
                   exceptional Gram data, which must be exactly {(24,4,9),(26,4,9)} on Leech
                   and empty on E8; vectors of larger norm are handled by Cauchy-Schwarz,
                   whose numeric condition is asserted.
  Lemma 3.3        the two exceptional witnesses y = 2(u+w)/5 on Leech.
  Lemma 3.1        the active-rank inequality excludes rank n-2 for each witness.
  Lemma 5.1        the terminal shell N = 7m: both witnesses, and that no larger pairing
                   with a minimal vector is admissible.
  Theorem 4        7 (sqrt3 - 1)^2 < 4 and sqrt7/2 < 2 (integer forms).
It does NOT check: the continuum overlap argument, the packing theorems, or the
existence of the lattices; those are proved or cited in the paper.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import isqrt
import sys

COEF = 3


def det(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    return sum((-1) ** j * M[0][j] * det([r[:j] + r[j + 1:] for r in M[1:]]) for j in range(n))


def psd(G):
    k = len(G)
    for r in range(1, k + 1):
        for S in combinations(range(k), r):
            if det([[G[i][j] for j in S] for i in S]) < 0:
                return False
    return True


def qf(G, c):
    k = len(G)
    return sum(c[i] * G[i][j] * c[j] for i in range(k) for j in range(k))


def admissible(G, m):
    if not psd(G):
        return False
    for c in product(range(-COEF, COEF + 1), repeat=len(G)):
        val = qf(G, c)
        if val != 0 and val < m:
            return False
    return True


def rank_bound_ok(n, m, ynorm):
    """Lemma 3.1: rank r of active sites satisfies r*m <= 2(r+1)|y|^2.  Assert r = n-2 is impossible,
    which (as r/(r+1) increases) excludes every r >= n-2, so r + 2 < n."""
    r = n - 2
    return r * m > 2 * (r + 1) * ynorm


def short_shells(name, n, m, nmax, diam2):
    """Lemma 3.2 / 4.1: classify all admissible (N, M, t) with t > 2M (violations of p=v/4 in V)."""
    exceptional = set()
    for N in range(m, nmax + 1, 2):
        p2 = Q(N, 16)
        # vectors x of norm M with M >= 4|p|^2 = N/4 satisfy p.x <= M/2 by Cauchy-Schwarz
        for M in range(m, nmax + 50, 2):
            if Q(M) >= 4 * p2:
                break
            for t in range(-isqrt(N * M), isqrt(N * M) + 1):
                if Q(t, 4) > Q(M, 2):  # p.x = t/4 > M/2, a Voronoi violation
                    if admissible([[N, t], [t, M]], m):
                        exceptional.add((N, M, t))
        assert Q(N, 4) < diam2, (name, N)            # |v - 2p|^2 = N/4 < (2R)^2
        assert rank_bound_ok(n, m, p2), (name, N)     # tangent perturbation exists
    return exceptional


def witness_check(m, n, gram_uw, coeffs, Ms, diam_bound, v_coeffs, need_overlap):
    """y = coeffs[0]*u + coeffs[1]*w;  v = v_coeffs[0]*u + v_coeffs[1]*w.
    Check y in V against every admissible x of norm M in Ms (others by Cauchy-Schwarz),
    |v-2y|^2 bound, and (if need_overlap) 4 v.y >= |v|^2 with the rank condition at equality."""
    G = gram_uw
    def ip(a, b):
        return sum(a[i] * G[i][j] * b[j] for i in range(2) for j in range(2))
    y = coeffs
    v = v_coeffs
    y2 = ip(y, y)
    N = ip(v, v)
    # Cauchy-Schwarz covers every norm M with M >= 4|y|^2
    assert all(M < 4 * y2 for M in Ms), "listed norms must be the only ones below 4|y|^2"
    M_cs = max(Ms) + 2
    assert M_cs >= 4 * y2, "next norm is covered by Cauchy-Schwarz"
    count = 0
    for M in Ms:
        bu, bw = isqrt(G[0][0] * M), isqrt(G[1][1] * M)
        for a in range(-bu, bu + 1):
            for b in range(-bw, bw + 1):
                Gx = [[G[0][0], G[0][1], a], [G[1][0], G[1][1], b], [a, b, M]]
                if not admissible(Gx, m):
                    continue
                count += 1
                yx = y[0] * a + y[1] * b
                assert 2 * yx <= M, ("witness leaves V", M, a, b)
    vm2y = [v[i] - 2 * y[i] for i in range(2)]
    gap = ip(vm2y, vm2y)
    assert gap <= diam_bound, (gap, diam_bound)
    if need_overlap:
        vy = ip(v, y)
        assert 4 * vy >= N
        if 4 * vy == N:
            assert rank_bound_ok(n, m, y2)
    return N, y2, gap, count


def run():
    if not __debug__:
        raise RuntimeError("run without -O: the checks are assertions")
    out = []
    # ---------------- Leech: m = 4, n = 24, R^2 = 2, (2R)^2 = 8 -----------------
    ex = short_shells("Leech", 24, 4, 26, 8)
    assert ex == {(24, 4, 9), (26, 4, 9)}, ex
    out.append(f"Leech short shells N<=26: violations of v/4 in V only at (N,M,t) in {sorted(ex)}")
    for wn in (4, 6):
        G = [[4, 1], [1, wn]]
        N, y2, gap, cnt = witness_check(4, 24, G, (Q(2, 5), Q(2, 5)), [4, 6], 8, (2, 1), True)
        assert N == 20 + wn and 2 * 4 + 1 == 9
        assert gap < 8
        out.append(f"Leech exceptional N={N}: y=2(u+w)/5, |y|^2={y2}, |v-2y|^2={gap} < 8, {cnt} admissible (M,a,b) tested")
    # terminal shell N = 28
    tmax = max(t for t in range(0, isqrt(28 * 4) + 1) if admissible([[28, t], [t, 4]], 4))
    assert tmax == 10, tmax
    d02 = Q(8) * Q(7, 6)  # (2R)^2 * 7/6 = 28/3
    # case all minimal pairings <= 9: y = 2v/9, check minimal x with t <= 9 and Cauchy-Schwarz above
    y2 = Q(4, 81) * 28
    assert 4 * y2 < 6 and Q(2, 9) * 9 <= 2
    assert (1 - Q(4, 9)) ** 2 * 28 < d02
    out.append(f"Leech N=28, max pairing 9: y=2v/9, |v-2y|^2={(1-Q(4,9))**2*28} < 28/3")
    N, y2, gap, cnt = witness_check(4, 24, [[4, 2], [2, 4]], (Q(1, 3), Q(1, 3)), [4], d02, (2, 1), False)
    assert N == 28 and gap == d02
    out.append(f"Leech N=28, pairing 10: y=(u+w)/3, |y|^2={y2}, |v-2y|^2={gap} = 28/3, {cnt} admissible tested")
    # ---------------- E8: m = 2, n = 8, R^2 = 1, (2R)^2 = 4 -----------------
    ex = short_shells("E8", 8, 2, 12, 4)
    assert ex == set(), ex
    out.append("E8 short shells N<=12: v/4 lies in V for every admissible configuration")
    tmax = max(t for t in range(0, isqrt(14 * 2) + 1) if admissible([[14, t], [t, 2]], 2))
    assert tmax == 5, tmax
    d02 = Q(4) * Q(7, 6)  # 14/3
    assert 4 * Q(14, 16) < 4 and (1 - Q(1, 2)) ** 2 * 14 < d02
    out.append(f"E8 N=14, max pairing 4: y=v/4, |v-2y|^2={Q(14,4)} < 14/3")
    N, y2, gap, cnt = witness_check(2, 8, [[2, 1], [1, 2]], (Q(1, 3), Q(1, 3)), [2], d02, (2, 1), False)
    assert N == 14 and gap == d02
    out.append(f"E8 N=14, pairing 5: y=(u+w)/3, |y|^2={y2}, |v-2y|^2={gap} = 14/3, {cnt} admissible tested")
    # ---------------- Theorem 4 numerics -----------------
    # 7 (sqrt3-1)^2 < 4  <=>  28 - 14 sqrt3 < 4  <=>  24 < 14 sqrt3  <=>  576 < 588
    assert 24 ** 2 < 14 ** 2 * 3
    assert 7 < 16  # (sqrt7/2)^2 < 2^2
    out.append("Theorem 4 step bounds: 7(sqrt3-1)^2 < 4 and sqrt7/2 < 2")
    assert 7 ** 12 == 13_841_287_201 and 7 ** 4 == 2401
    return out


def mutation():
    """A corrupted witness must be rejected."""
    try:
        witness_check(4, 24, [[4, 1], [1, 6]], (Q(41, 100), Q(41, 100)), [4, 6], 8, (2, 1), True)
    except AssertionError:
        return True
    return False


if __name__ == "__main__":
    for line in run():
        print(line)
    assert mutation(), "corrupted witness accepted"
    print("Mutation test: witness 41/100 (u+w) on the Leech N=26 case is rejected.")
    print("All assertions passed.")
