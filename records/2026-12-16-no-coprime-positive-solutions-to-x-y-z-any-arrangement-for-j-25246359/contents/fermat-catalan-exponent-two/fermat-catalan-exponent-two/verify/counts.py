"""verify/counts.py -- independent coverage check for the zero-hit searches and for d23_2r.

The searches `two_yr 90`, `gauss_2iyr 80 5` and `p6_p6 100` report no solutions, so a coverage
bug (for example an exponent or a residue class silently skipped) would not show up as a missing
hit.  This script recomputes, from the definitions in the paper and in finite/DESCENTS.md and
without using the C++ code, the sizes of the sets those programs build and the exact number of
candidates they examine, and asserts equality with the numbers printed in finite/logs/.

  two_yr H       : P = {1} u {y^e : y >= 3 odd, e >= 5, y^e < 2^(H-1)} (distinct values);
                   candidates = sum over k >= 5 of C(n_k, 2), n_k = #{a >= 1 odd : a^k < 2^H}.
  gauss_2iyr Ha  : P = {1} u {y^e : y >= 2, 5 <= e < Ha, y^e < 2^Ha};
                   candidates = sum over k >= 5 (while Z_k >= 5) of
                   #{(a, b) : b >= 1, a > b, a - b odd, gcd(a, b) = 1, a^2 + b^2 <= Z_k},
                   Z_k = max{z : z^k < 2^(2 Ha)}; counted by Moebius inversion over odd d.
  p6_p6 H        : S = {1} u {y^e : y >= 2, 6 <= e <= H - 1, y^e < 2^H};
                   candidates = |S|(|S|+1)/2 (all unordered pairs, with repetition).

A mutation that drops k = 5 from two_yr changes its candidate count by about 98% and is caught.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import os
import re
import sys
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
LOGS = os.path.join(os.path.dirname(HERE), "finite", "logs")


def iroot_floor(n, k):
    """Largest z >= 0 with z^k <= n (exact)."""
    if n < 1:
        return 0
    z = int(round(n ** (1.0 / k))) if n < 1 << 1000 else 1 << (n.bit_length() // k)
    while z ** k > n:
        z -= 1
    while (z + 1) ** k <= n:
        z += 1
    return z


def powers(limit, emin, emax, base_min, odd_only):
    out = {1}
    for e in range(emin, emax + 1):
        y = base_min
        while True:
            p = y ** e
            if p >= limit:
                break
            out.add(p)
            y += 2 if odd_only else 1
    return out


def two_yr(H):
    P = powers(1 << (H - 1), 5, H - 2, 3, True)
    pairs, k = 0, 5
    while k < H:
        n = (iroot_floor((1 << H) - 1, k) + 1) // 2  # odd a >= 1 with a^k < 2^H
        if n < 2:
            break
        pairs += n * (n - 1) // 2
        k += 1
    return len(P), pairs


def mobius_odd(N):
    mu = [1] * (N + 1)
    is_p = [True] * (N + 1)
    for p in range(2, N + 1):
        if is_p[p]:
            for m in range(2 * p, N + 1, p):
                is_p[m] = False
            for m in range(p, N + 1, p):
                mu[m] = -mu[m]
            for m in range(p * p, N + 1, p * p):
                mu[m] = 0
    return mu


def f_all(M):
    """#{(a, b): b >= 1, a > b, a - b odd, a^2 + b^2 <= M} (no coprimality)."""
    t, b = 0, 1
    while 2 * b * b < M:
        amax = isqrt(M - b * b)
        if amax > b:
            t += (amax - b + 1) // 2
        b += 1
    return t


def gauss(Ha, kmin=5):
    P = powers(1 << Ha, 5, Ha - 1, 2, False)
    Zs, k = [], kmin
    while True:
        Z = iroot_floor((1 << (2 * Ha)) - 1, k)
        if Z < 5:
            break
        Zs.append(Z)
        k += 1
    mu = mobius_odd(isqrt(max(Zs)) + 1)
    pts = 0
    for Z in Zs:
        d = 1
        while d * d <= Z:
            if mu[d]:
                pts += mu[d] * f_all(Z // (d * d))
            d += 2
    return len(P), pts


def p6_p6(H):
    S = powers(1 << H, 6, H - 1, 2, False)
    return len(S), len(S) * (len(S) + 1) // 2


def d23_2r(H):
    """Candidate counts of `d23_2r H` for the two cases of Lemma 5.5 (|x^2 - z^(2r)| = y^3, r >= 4).

    With M_half = 2^(H/2) (H even) > sqrt(M) and b^3 + a^3 <= 2 sqrt(M), every b of Lemma 5.5(1) is
    below B_lim = floor((2 M_half - 1)^(1/3)) + 1, hence S = A + B < S_max = 2 B_lim and
    Q = A^2 - AB + B^2 < Q_max = 3 B_lim^2.  Case 1 runs over
      3 does not divide z: S = 2u^r, Q = v^r  with u^r <= S_max/2, 3 does not divide u; v odd, 3 does not divide v, v^r <= Q_max;
      3 divides z:         S = 2*3^(r-1) u^r, Q = 3v^r with u^r <= S_max/(2*3^(r-1)); v as above, v^r <= Q_max/3
    (the second family only while 3^(r-1) <= S_max/2).  Case 2 runs over all odd a >= 1 and b >= 1 with
    a^3 + 2b^3 < M_half.  Returns (pairs_case1, pairs_case1_with_3_dividing_z, pairs_case2)."""
    assert H % 2 == 0
    Mh = 1 << (H // 2)
    B_lim = iroot_floor(2 * Mh - 1, 3) + 1
    S_max, Q_max = 2 * B_lim, 3 * B_lim * B_lim
    odd_not3 = lambda N: (N + 5) // 6 + (N + 1) // 6 if N >= 1 else 0
    c1 = c3 = 0
    for r in range(4, H // 2 + 1):
        u1, v1 = iroot_floor(S_max // 2, r), iroot_floor(Q_max, r)
        if u1 >= 1 and v1 >= 1:
            c1 += (u1 - u1 // 3) * odd_not3(v1)
        p3, ok = 1, True
        for _ in range(r - 1):
            if p3 > S_max // 6:
                ok = False
                break
            p3 *= 3
        if not ok:
            continue
        u2, v2 = iroot_floor(S_max // (2 * p3), r), iroot_floor(Q_max // 3, r)
        if u2 >= 1 and v2 >= 1:
            c3 += u2 * odd_not3(v2)
    c2, a = 0, 1
    while a ** 3 < Mh:
        rem = Mh - a ** 3
        c2 += iroot_floor((rem - 1) // 2, 3)  # b >= 1 with 2 b^3 <= rem - 1
        a += 2
    return c1 + c3, c3, c2


def logval(name, key):
    txt = open(os.path.join(LOGS, name)).read()
    m = re.search(re.escape(key) + r"=(\d+)", txt)
    assert m, (name, key)
    return int(m.group(1))


def main():
    n = 0
    # brute-force cross-check of the closed-form helpers on small cases
    for H in (12, 16, 20):
        P = {y ** e for e in range(5, H - 1) for y in range(3, 1 << 5, 2) if y ** e < 1 << (H - 1)} | {1}
        pr = 0
        for k in range(5, H):
            odd = [a for a in range(1, 1 << 10, 2) if a ** k < 1 << H]  # 2^10 > 2^(H/5) for H <= 20
            pr += sum(1 for i in range(len(odd)) for j in range(i + 1, len(odd)))
        assert two_yr(H) == (len(P), pr), H
        n += 1
    from math import gcd
    for Z in (50, 997, 4096):
        brute = sum(1 for b in range(1, Z) for a in range(b + 1, Z, 2) if a * a + b * b <= Z and gcd(a, b) == 1)
        mu = mobius_odd(isqrt(Z) + 1)
        mob = sum(mu[d] * f_all(Z // (d * d)) for d in range(1, isqrt(Z) + 1, 2) if mu[d])
        assert brute == mob, Z
        n += 1

    P, pairs = two_yr(90)
    assert P == logval("thmA1_two_yr_H90.log", "|P5_odd|"), P
    assert pairs == logval("thmA1_two_yr_H90.log", "pairs"), pairs
    n += 2
    # mutation: dropping k = 5 must change the count
    k5 = (iroot_floor((1 << 90) - 1, 5) + 1) // 2
    assert pairs - k5 * (k5 - 1) // 2 != logval("thmA1_two_yr_H90.log", "pairs")
    n += 1

    P, pts = gauss(80)
    assert P == logval("thmA2_gauss_H80.log", "|P5_all|"), P
    assert pts == logval("thmA2_gauss_H80.log", "gauss_pts"), pts
    n += 2

    p2b, p2b_3z, p2c = d23_2r(108)
    assert p2b_3z > 0  # the 3 | z family of Lemma 5.5(1) is searched
    assert p2b == logval("thmC_d23_2r_H108.log", "pairs_2b"), p2b
    assert p2c == logval("thmC_d23_2r_H108.log", "pairs_2c"), p2c
    # p2b_3z > 0 means a program that omitted the 3 | z family could not reproduce the logged pairs_2b
    n += 3

    S, pairs = p6_p6(100)
    assert S == logval("thmB_p6_p6_H100.log", "|S|"), S
    assert pairs == logval("thmB_p6_p6_H100.log", "pairs"), pairs
    n += 2
    print(f"counts: {n} checks passed; two_yr 90, gauss_2iyr 80 5, p6_p6 100 and d23_2r 108 (cases 2b, 2c) candidate counts "
          f"match independent recomputation")


if __name__ == "__main__":
    sys.exit(main())
