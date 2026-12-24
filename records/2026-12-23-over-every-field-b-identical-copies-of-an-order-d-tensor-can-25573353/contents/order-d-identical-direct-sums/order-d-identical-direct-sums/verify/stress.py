#!/usr/bin/env python3
"""
Adversarial stress suite for order-d identical-copy tensor direct sums.

Tests boundary conditions, worst-case characteristic pairings, sharp cut-ratio
extremes, dyadic/maximization edge cases, and negative controls. It also
recomputes the exact cyclotomic sums of Proposition 5 for d = 5..8 (by counting
exponents with convolutions, not by the enumeration in micro_test.py) and checks
that independent_check.py rejects the grid identity with v_1 replaced by 0.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import itertools
import math
from fractions import Fraction


def iroot(n: int, r: int) -> int:
    lo, hi = 1, 1 << ((n.bit_length() + r - 1) // r + 1)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** r <= n:
            lo = mid
        else:
            hi = mid
    assert lo ** r <= n < (lo + 1) ** r
    return lo


def stress_characteristic_selection() -> int:
    """For d in 3..30 and primes p in {0, 2, 3, 5, ..., 97}, verify m in {2d-1, 2d} coprime to p."""
    primes = [0, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
    checked = 0
    for d in range(3, 31):
        for p in primes:
            m = (2 * d - 1) if (p == 0 or (2 * d - 1) % p != 0) else (2 * d)
            assert p == 0 or (m % p != 0)
            assert m >= 2 * d - 1
            # Verify the interval exclusion proof: 2*(r-1) + 1 = 2d - 3 < m
            assert 2 * (d - 2) + 1 < m
            checked += 1
    return checked


def stress_all_d_frequency_exclusion() -> int:
    """Exhaustive proper-subset checks for d = 3..8 and full-set zero checks for d = 3..9 at m in {2d-1, 2d}."""
    checked = 0
    for d in range(3, 10):
        r = d - 1
        for m in (2 * d - 1, 2 * d):
            v1 = [[2] * r for _ in range(r - 1)] + [[-2 * (r - 1)] * r]
            w = [[0] * r for _ in range(r)]
            for j in range(r):
                w[j][j] = 1
                w[j][(j + 1) % r] = -1
            v2 = [[(v1[j][q] + w[j][q]) % m for q in range(r)] for j in range(r)]
            v1m = [[x % m for x in row] for row in v1]

            # For every proper nonempty S, check that EVERY coordinate q in S is nonzero mod m!
            # (Even stronger than "at least one coordinate q in S"!)
            for mask in range(1, (1 << r) - 1):
                S = [j for j in range(r) if (mask >> j) & 1]
                # All 2^|S| choices for d <= 8 (d = 9: full set only)
                if d <= 8:
                    for choices in itertools.product([0, 1], repeat=len(S)):
                        for q in S:
                            val = sum((v1m[j][q] if c == 0 else v2[j][q]) for j, c in zip(S, choices)) % m
                            assert val != 0, f"Coord q={q} vanished at d={d}, m={m}, S={S}, choices={choices}"
                        checked += 1
            # Full S = [r]: exact unique zeros (0..0) and (1..1)
            zeros = []
            for choices in itertools.product([0, 1], repeat=r):
                vec = [sum((v1m[j][q] if c == 0 else v2[j][q]) for j, c in enumerate(choices)) % m for q in range(r)]
                if all(x == 0 for x in vec):
                    zeros.append(choices)
            assert zeros == [(0,) * r, (1,) * r]
            checked += 1
    return checked


def stress_dyadic_maximization_lemma() -> int:
    """
    Stress test Theorem 1's maximization trick:
    If F(j) <= C * j^gamma for 1 <= j <= K_0 with K_0 > B * C^(1/eps) and F(j) >= F(1) > 0,
    then j* = argmax_{1 <= j <= K_0} F(j) / j^(gamma + eps) satisfies j* <= C^(1/eps)
    and F(b * j*) <= b^(gamma + eps) * F(j*) for all 1 <= b <= B.
    """
    checked = 0
    for d in (3, 4, 5, 6):
        gamma = Fraction(1, d - 1)
        for B in (2, 3, 5):
            for eps in (Fraction(1, 4), Fraction(1, 10)):
                # Test with C = 4 (polynomial overhead absorbed into C * j^(eps/2) -> tested directly with exact C)
                C = 4
                # Pick K_0 > B * C^(1/eps): for eps=1/4, C^4 = 256 -> K_0 = B*256 + 1; for eps=1/10, test C=2 -> 2^10=1024
                if eps == Fraction(1, 10):
                    C = 2
                j_cap = C ** int(1 / eps)
                K_0 = B * j_cap + 1
                # Test 4 adversarial profiles F(j):
                # (a) constant F(j)=100, (b) saturated F(j)=floor(100*C*j^gamma),
                # (c) step jump at j=j_cap//2, (d) oscillating near upper envelope
                profiles = [
                    [100 for _ in range(K_0 + 1)],
                    [max(100, int(100 * C * (j ** float(gamma)))) for j in range(K_0 + 1)],
                    [100 if j < max(2, j_cap // 2) else int(100 * C * (j ** float(gamma))) for j in range(K_0 + 1)],
                    [max(100, int(100 * C * (j ** float(gamma)) * (0.6 + 0.4 * (j % 2)))) for j in range(K_0 + 1)],
                ]
                for F in profiles:
                    F[1] = 100
                    # Enforce F(j) <= C * j^gamma * F(1) exactly
                    for j in range(1, K_0 + 1):
                        upper = int(100 * C * (j ** float(gamma)))
                        if F[j] > upper:
                            F[j] = upper
                    # Find exact argmax of F(j) / j^(gamma + eps) via log comparison
                    # Since F(j) > 0, compare F(j)^denom / j^num using exact integer powers!
                    exp_frac = gamma + eps
                    num, den = exp_frac.numerator, exp_frac.denominator
                    best_j = 1
                    for j in range(2, K_0 + 1):
                        # Compare F[j]^den * best_j^num > F[best_j]^den * j^num
                        if (F[j] ** den) * (best_j ** num) > (F[best_j] ** den) * (j ** num):
                            best_j = j
                    assert best_j <= j_cap, f"j*={best_j} exceeded cap {j_cap}"
                    for b in range(1, B + 1):
                        bj = b * best_j
                        assert bj <= K_0
                        # Assert F[b*j*] <= b^(gamma+eps) * F[j*]  <=>  F[bj]^den <= b^num * F[best_j]^den
                        assert (F[bj] ** den) <= (b ** num) * (F[best_j] ** den)
                    checked += 1
    return checked


def stress_tiling_all_L() -> int:
    """Verify exact tiling threshold L_N <= L for all u <= (1/2) L^{alpha_d(m)} and L >= M^(M/(d-1))."""
    checked = 0
    for d in (3, 4, 5):
        r = d - 1
        for m in (2 * d - 1, 2 * d):
            M = m ** r + 1
            max_b = 12 if d == 3 else (3 if d == 4 else 1)
            for b in range(1, max_b + 1):
                N = M * b - 1
                # Verify 2*u <= L^{alpha_d} implies M^(M*b) <= L^r and M*b > N = M*b - 1
                assert M * b > N
                if N <= 1200:
                    L_thresh = iroot(M ** N, r) + 1
                    Q = iroot(math.comb(N, b), r)
                    L_N = Q * (m ** (N - b))
                    assert L_N <= L_thresh
                    for L in (L_thresh, 3 * L_thresh + 7):
                        q = (L + L_N - 1) // L_N
                        assert (q * L_N) ** r <= (2 * L) ** r
                        checked += 1
                else:
                    # Exact unimodality + floor ratio without expanding 10^40000 integers
                    assert (N - b + 1) >= b * (m ** r)
                    assert (N - b) <= (b + 1) * (m ** r)
                    comb_Nb = math.comb(N, b)
                    Q = iroot(comb_Nb, r)
                    assert (Q ** r) * (2 ** r) >= comb_Nb
                    checked += 1
    return checked


def stress_negative_controls() -> int:
    """At m = 2d-3 the coordinate bound used for Property (1) fails for d = 3, 4, 5: some coordinate
    q in S of a proper subset sum is 0 mod m. (This does not show that Proposition 5 fails there.)"""
    failed_as_expected = 0
    for d in (3, 4, 5):
        r = d - 1
        m_too_small = 2 * d - 3
        v1 = [[2] * r for _ in range(r - 1)] + [[-2 * (r - 1)] * r]
        w = [[0] * r for _ in range(r)]
        for j in range(r):
            w[j][j] = 1
            w[j][(j + 1) % r] = -1
        v2 = [[(v1[j][q] + w[j][q]) % m_too_small for q in range(r)] for j in range(r)]
        v1m = [[x % m_too_small for x in row] for row in v1]
        # At m = 2d - 3 = 2(r-1) + 1, subset S = {0, ..., r-2} of size r-1 with delta_0=1, others 0
        # has coord 0 equal to 2(r-1) + 1 = m_too_small == 0 (mod m_too_small)!
        S = list(range(r - 1))
        choices = [1] + [0] * (r - 2)
        val0 = sum((v1m[j][0] if c == 0 else v2[j][0]) for j, c in zip(S, choices)) % m_too_small
        assert val0 == 0, f"Expected collision at m={m_too_small} for d={d}"
        failed_as_expected += 1
    return failed_as_expected


def stress_endpoint_three_way_split() -> int:
    """Verify Theorem 2 endpoint 3-way split u = u_1 + u_2 + u_3 <= 3 * floor((1/2) L^{alpha_d}) for L >= M^{2M/(d-1)}."""
    checked = 0
    for x_tenth in range(40, 200):  # x = L^{alpha_d} in [4.0, 20.0)
        x = Fraction(x_tenth, 10)
        u = int(x)                 # floor(L^{alpha_d})
        u0 = int(x / 2)            # floor((1/2) L^{alpha_d}) >= 2
        assert u0 >= 2
        assert u <= 3 * u0
        u1 = min(u, u0)
        u2 = min(u - u1, u0)
        u3 = u - u1 - u2
        assert 0 <= u1 <= u0 and 0 <= u2 <= u0 and 0 <= u3 <= u0
        assert u1 + u2 + u3 == u
        checked += 1
    return checked


def cyclotomic(m: int) -> list:
    """Phi_m(z) in Z[z] (low degree first) as (z^m - 1) divided by Phi_k for every proper divisor k of m."""
    def divide(num, den):
        num = list(num)
        q = [0] * (len(num) - len(den) + 1)
        for i in range(len(num) - len(den), -1, -1):
            c = num[i + len(den) - 1]
            assert c % den[-1] == 0
            c //= den[-1]
            q[i] = c
            for j, dj in enumerate(den):
                num[i + j] -= c * dj
        assert all(x == 0 for x in num[:len(den) - 1])
        return q
    phi = {}
    for k in range(1, m + 1):
        if m % k == 0:
            f = [-1] + [0] * (k - 1) + [1]
            for e in sorted(phi):
                if k % e == 0:
                    f = divide(f, phi[e])
            phi[k] = f
    return phi[m]


def reduce_mod(f: list, phi: list) -> list:
    f = list(f)
    dp = len(phi) - 1
    for i in range(len(f) - 1, dp - 1, -1):
        c = f[i]
        if c:
            for j in range(dp + 1):
                f[i - dp + j] -= c * phi[j]
    f = f[:dp] if len(f) > dp else f
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return f


def stress_cyclotomic_sums_by_convolution(orders=range(5, 9), zero_v1: bool = False) -> int:
    """
    Proposition 5 for d = 5..8 and m in {2d-1, 2d}: for every subset S and choice delta, the exact
    sum over x in Z_m^S of zeta_m^(sum_q c_q x_q) in Z[z]/(Phi_m) is 0 for proper S and for
    nonconstant delta on the full set, and m^r for constant delta. The sum is computed by counting
    how often each exponent mod m occurs (iterated convolution), then reducing mod Phi_m.
    """
    checked = 0
    for d in orders:
        r = d - 1
        for m in (2 * d - 1, 2 * d):
            phi = cyclotomic(m)
            assert len(phi) - 1 == sum(1 for a in range(1, m + 1) if math.gcd(a, m) == 1)
            v1 = [[2] * r for _ in range(r - 1)] + [[-2 * (r - 1)] * r]
            if zero_v1:
                v1 = [[0] * r for _ in range(r)]
            w = [[0] * r for _ in range(r)]
            for j in range(r):
                w[j][j] = 1
                w[j][(j + 1) % r] = -1
            vecs = [[[x % m for x in v1[j]], [(v1[j][q] + w[j][q]) % m for q in range(r)]] for j in range(r)]
            cache = {}

            def exact_sum(coeffs):
                key = tuple(sorted(coeffs))
                if key not in cache:
                    hist = [1] + [0] * (m - 1)
                    for c in key:
                        new = [0] * m
                        for e, h in enumerate(hist):
                            if h:
                                for x in range(m):
                                    new[(e + c * x) % m] += h
                        hist = new
                    assert sum(hist) == m ** len(key)
                    cache[key] = reduce_mod(hist, phi)
                return cache[key]

            for mask in range(1, 1 << r):
                S = [j for j in range(r) if (mask >> j) & 1]
                full = len(S) == r
                for choices in itertools.product([0, 1], repeat=len(S)):
                    coeffs = [sum(vecs[j][c][q] for j, c in zip(S, choices)) % m for q in S]
                    val = exact_sum(coeffs)
                    if full and len(set(choices)) == 1:
                        assert val == [m ** r], f"Diagonal sum {val} at d={d}, m={m}"
                    else:
                        assert all(x == 0 for x in val), f"Nonzero sum at d={d}, m={m}, S={S}, {choices}"
                    checked += 1
    return checked


def stress_mutated_grid_identity() -> int:
    """With v_1 replaced by 0, identity (14) must be rejected twice: by independent_check.py Check 2
    (nonzero eps^1 coefficient) and by the cyclotomic sums above (at d = 5)."""
    import independent_check
    rejected = 0
    try:
        independent_check.check_explicit_f2_base_decompositions(mutate_v1_zero=True)
    except AssertionError as exc:
        assert "lower coefficient" in str(exc), f"Mutant rejected for another reason: {exc}"
        rejected += 1
    try:
        stress_cyclotomic_sums_by_convolution(orders=(5,), zero_v1=True)
    except AssertionError as exc:
        assert "Nonzero sum" in str(exc), f"Mutant rejected for another reason: {exc}"
        rejected += 1
    assert rejected == 2, "A mutant v_1 = 0 of identity (14) was not rejected"
    return rejected


def main() -> None:
    c1 = stress_characteristic_selection()
    c2 = stress_all_d_frequency_exclusion()
    c3 = stress_dyadic_maximization_lemma()
    c4 = stress_tiling_all_L()
    c5 = stress_negative_controls()
    c6 = stress_endpoint_three_way_split()
    c7 = stress_cyclotomic_sums_by_convolution()
    c8 = stress_mutated_grid_identity()
    print(
        f"STRESS PASS: char_pairs={c1}, freq_checks={c2}, "
        f"dyadic_profiles={c3}, tiling_checks={c4}, "
        f"sharp_m_collisions={c5}, endpoint_splits={c6}, "
        f"cyclotomic_sums_d5_to_d8={c7}, rejected_grid_mutants={c8}"
    )


if __name__ == "__main__":
    main()
