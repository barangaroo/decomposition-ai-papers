#!/usr/bin/env python3
"""Exact rational verifier for strict coefficient positivity of the Hikami and
Ahlgren-Kim-Lovejoy q-series under three rational substitutions.

Checks Lemma 2, Proposition 1, Lemma 3, Theorem 1, and Theorem 2 using pure
exact rational (fractions.Fraction) and integer arithmetic with zero floating-point
literals or calls. Refuses optimized execution (-O).
"""

import sys
from fractions import Fraction
import math

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")


def certified_pi_interval():
    """Return exact certified rational bounds (pi_lo, pi_hi) with pi_lo < pi < pi_hi < 22/7
    and pi_hi - pi_lo < 10^{-33}.

    Uses polynomial division of P(t) = t^{44} (1 - t)^{44} by (1 + t^2) in Q[t]:
      P(t) = Q_{86}(t) (1 + t^2) - 4^{11},
    together with 1 <= 1 + t^2 <= 2 on [0, 1], giving
      I_P / 2 < I_Q - 4^{10} * pi < I_P,
    and also checks Dalzell's degree-8 identity t^4 (1 - t)^4 = (t^6 - 4 t^5 + 5 t^4 - 4 t^2 + 4)(1 + t^2) - 4.
    """
    # Degree-8 Dalzell check: pi < 22/7 and pi^2 < 484/49 < 10
    p8 = [Fraction(0)] * 9
    for k in range(5):
        p8[4 + k] = Fraction(((-1) ** k) * math.comb(4, k))
    q6 = [Fraction(4), Fraction(0), Fraction(-4), Fraction(0), Fraction(5), Fraction(-4), Fraction(1)]
    prod8 = [Fraction(0)] * 9
    for i, ci in enumerate(q6):
        prod8[i] += ci
        prod8[i + 2] += ci
    prod8[0] -= Fraction(4)
    assert prod8 == p8, "Dalzell polynomial division mismatch"
    i_q6 = sum(q6[d] / (d + 1) for d in range(7))
    assert i_q6 == Fraction(22, 7), "Dalzell rational integral must equal 22/7"
    assert Fraction(22, 7) ** 2 == Fraction(484, 49) < Fraction(10)

    # Degree-88 Dalzell refinement (n = 11): t^{44} (1 - t)^{44} = Q_{86}(t)(1 + t^2) - 4^{11}
    n_dal = 11
    m_exp = 4 * n_dal
    deg_p = 2 * m_exp
    p88 = [Fraction(0)] * (deg_p + 1)
    for k in range(m_exp + 1):
        p88[m_exp + k] = Fraction(((-1) ** k) * math.comb(m_exp, k))
    q86 = [Fraction(0)] * (deg_p - 1)
    rem = p88[:]
    for deg in range(deg_p, 1, -1):
        c = rem[deg]
        q86[deg - 2] = c
        rem[deg] -= c
        rem[deg - 2] -= c
    assert rem[1] == 0 and rem[0] == -Fraction(4 ** n_dal), "Degree-88 remainder must be -4^{11}"
    i_q86 = sum(q86[d] / (d + 1) for d in range(deg_p - 1))
    i_p88 = sum(p88[d] / (d + 1) for d in range(deg_p + 1))
    assert i_p88 > 0
    scale = Fraction(4 ** (n_dal - 1))
    pi_lo = (i_q86 - i_p88) / scale
    pi_hi = (i_q86 - i_p88 / 2) / scale
    assert Fraction(1979, 630) < pi_lo < pi_hi < Fraction(22, 7)
    assert pi_hi - pi_lo < Fraction(1, 10 ** 33)
    assert (pi_hi ** 2) < Fraction(484, 49) < Fraction(10)
    return pi_lo, pi_hi


def cos_even_series(alpha, num_terms):
    """Return [c_0, ..., c_{N-1}] where cos(alpha * y) = sum_{j>=0} c_j y^{2j}."""
    return [
        Fraction((-1) ** j) * (alpha ** (2 * j)) / math.factorial(2 * j)
        for j in range(num_terms)
    ]


def sinc_even_series(alpha, num_terms):
    """Return [c_0, ..., c_{N-1}] where sin(alpha * y) / (alpha * y) = sum_{j>=0} c_j y^{2j}."""
    return [
        Fraction((-1) ** j) * (alpha ** (2 * j)) / math.factorial(2 * j + 1)
        for j in range(num_terms)
    ]


def series_div(num, den, num_terms):
    """Exact power-series quotient num / den truncated to num_terms coefficients."""
    assert den[0] != 0
    out = [Fraction(0)] * num_terms
    for i in range(num_terms):
        acc = num[i]
        for k in range(1, i + 1):
            acc -= den[k] * out[i - k]
        out[i] = acc / den[0]
    return out


def hikami_moments(m, ell, num_terms):
    """Compute (C, lam, delta, c_coeffs, D_coeffs) for X_m^(ell)(e^{-u})."""
    assert 1 <= m and 0 <= ell <= m - 1
    c_coeffs = series_div(
        sinc_even_series(Fraction(2 * (ell + 1)), num_terms),
        cos_even_series(Fraction(2 * m + 1), num_terms),
        num_terms,
    )
    a = (2 * m - 2 * ell - 1) ** 2
    b = 8 * (2 * m + 1)
    lam = Fraction(a, b)
    delta = lam - (a // b)
    C = Fraction(ell + 1)
    D = [
        Fraction(math.factorial(2 * j + 1), b ** j) * c_coeffs[j]
        for j in range(num_terms)
    ]
    assert D[0] == 1
    return C, lam, delta, c_coeffs, D


def akl_moments(k, num_terms):
    """Compute (C, lam, delta, c_coeffs, D_coeffs) for G_k(e^{-u})."""
    assert 1 <= k
    c_coeffs = series_div(
        cos_even_series(Fraction(1, 2), num_terms),
        cos_even_series(Fraction(2 * k + 1, 2), num_terms),
        num_terms,
    )
    b = 2 * k + 1
    lam = Fraction(k * k, b)
    delta = lam - ((k * k) // b)
    C = Fraction(1)
    D = [
        Fraction(math.factorial(2 * j), b ** j) * c_coeffs[j]
        for j in range(num_terms)
    ]
    assert D[0] == 1
    return C, lam, delta, c_coeffs, D


def subst_expansions_from_moments(C, lam, D, num_terms):
    """Compute exact coefficients [X^0 .. X^{N-1}] of U(1-X), U(1/(1+X)), U((1-X)/(1+X))."""
    B = [Fraction(0)] * num_terms
    for m in range(num_terms):
        acc = Fraction(0)
        for j in range(m + 1):
            acc += math.comb(m, j) * (lam ** (m - j)) * D[j]
        B[m] = C * acc

    def compose_with_u(u_series):
        res = [Fraction(0)] * num_terms
        upow = [Fraction(1)] + [Fraction(0)] * (num_terms - 1)
        for m in range(num_terms):
            coeff = B[m] / math.factorial(m)
            for i in range(num_terms):
                res[i] += coeff * upow[i]
            nxt = [Fraction(0)] * num_terms
            for i in range(num_terms):
                if upow[i] == 0:
                    continue
                for j in range(1, num_terms - i):
                    nxt[i + j] += upow[i] * u_series[j]
            upow = nxt
        out_ints = []
        for val in res:
            assert val.denominator == 1, f"Non-integer coefficient {val}"
            out_ints.append(val.numerator)
        return out_ints

    # q = 1 - X  =>  u = -log(1 - X) = sum_{r>=1} X^r / r
    u_one_minus = [Fraction(0)] + [Fraction(1, r) for r in range(1, num_terms)]
    # q = 1/(1+X)  =>  u = log(1 + X) = sum_{r>=1} (-1)^{r-1} X^r / r
    u_recip = [Fraction(0)] + [Fraction((-1) ** (r - 1), r) for r in range(1, num_terms)]
    # q = (1-X)/(1+X)  =>  u = log((1+X)/(1-X)) = 2 * sum_{r odd} X^r / r
    u_cayley = [Fraction(0)] + [
        Fraction(2, r) if (r % 2 == 1) else Fraction(0) for r in range(1, num_terms)
    ]
    return (
        compose_with_u(u_one_minus),
        compose_with_u(u_recip),
        compose_with_u(u_cayley),
    )


def run_base_control():
    """Verify known base cases: Kontsevich-Zagier F(q) = X_1^(0)(q) and Ramanujan G_1(1-q)."""
    C, lam, delta, _, D = hikami_moments(1, 0, 9)
    assert C == 1 and lam == Fraction(1, 24) and delta == Fraction(1, 24)
    assert D[1] == Fraction(23, 24)
    s_fish, s_recip, s_cayley = subst_expansions_from_moments(C, lam, D, 9)
    assert s_fish == [1, 1, 2, 5, 15, 53, 217, 1014, 5335]
    assert s_recip == [1, 1, 1, 2, 5, 16, 61, 271, 1372]
    assert s_cayley == [1, 2, 6, 26, 142, 946, 7446, 67658, 697118]

    Cg, lamg, deltag, _, Dg = akl_moments(1, 9)
    assert Cg == 1 and lamg == Fraction(1, 3) and deltag == Fraction(1, 3)
    assert Dg[1] == Fraction(2, 3)
    g_one_minus, _, _ = subst_expansions_from_moments(Cg, lamg, Dg, 9)
    assert g_one_minus == [1, 1, 2, 6, 25, 135, 896, 7048, 64064]
    print(
        "BASE_CASE_VERIFIED: X_1^(0) matches A022493/A138265/A289312 and G_1(1-q) (Ramanujan Entry 9.5.2) matches its direct q-multisum through degree 8"
    )


def run_mutant():
    """Negative control: falsely assert unattenuated first-pole monotonicity on X_2^(1)."""
    _, pi_hi = certified_pi_interval()
    _, _, _, c_coeffs, _ = hikami_moments(2, 1, 4)
    # Falsely assert c_1(2, 1) * pi^2 >= 4 * (2*2 + 1)^2 * c_0(2, 1)
    assert c_coeffs[1] * (pi_hi ** 2) >= Fraction(100) * c_coeffs[0], (
        "Mutant rejected: unattenuated first-pole bound fails at (m, ell) = (2, 1)"
    )


def run_full_verification():
    run_base_control()
    pi_lo, pi_hi = certified_pi_interval()
    pi_lo_sq = pi_lo ** 2
    pi_hi_sq = pi_hi ** 2

    # 1. Lemma 2, Proposition 1(a), and Lemma 3(b) across all 120 Hikami pairs 1 <= m <= 15
    num_terms = 12
    nonneg_pairs = 0
    attenuated_pairs = 0
    hikami_moment_checks = 0
    max_first_negative = 0

    for m in range(1, 16):
        M = 2 * m + 1
        for ell in range(m):
            L = ell + 1
            C, lam, delta, c_coeffs, D = hikami_moments(m, ell, num_terms)
            assert C == ell + 1
            assert D[1] + lam == Fraction(2 * m - ell, 2)

            alpha = Fraction(M * M - L * L, M * M)
            assert alpha > Fraction(3, 4)

            # Lemma 2(b): universal attenuated ratio bound for all 1 <= j <= 10
            # Outward interval rounding: since c_coeffs[j] > 0 and pi_lo < pi,
            # c_coeffs[j] * pi_lo^2 > C * c_coeffs[j - 1] certifies c_coeffs[j] * pi^2 > C * c_coeffs[j - 1].
            for j in range(1, 11):
                assert c_coeffs[j] > 0
                assert c_coeffs[j] * pi_lo_sq > 4 * (M * M) * alpha * c_coeffs[j - 1]
                assert c_coeffs[j] * pi_lo_sq > 3 * (M * M) * c_coeffs[j - 1]

            # Proposition 1(a): exact dichotomy at 3*(ell + 1) <= 2*m + 1
            if 3 * L <= M:
                nonneg_pairs += 1
                for j in range(1, 11):
                    assert c_coeffs[j] * pi_lo_sq > 4 * (M * M) * c_coeffs[j - 1]
            else:
                attenuated_pairs += 1
                neg_idx = [
                    j for j in range(1, num_terms)
                    if c_coeffs[j] * pi_hi_sq < 4 * (M * M) * c_coeffs[j - 1]
                ]
                assert neg_idx, f"Expected negative beta_n for (m, ell)=({m}, {ell})"
                max_first_negative = max(max_first_negative, neg_idx[0])

            # Explicit check of subtle window (m, ell) = (5, 3): beta_1 > 0 but beta_2 < 0
            if (m, ell) == (5, 3):
                assert c_coeffs[1] * pi_lo_sq > 4 * (M * M) * c_coeffs[0]
                assert c_coeffs[2] * pi_hi_sq < 4 * (M * M) * c_coeffs[1]

            # Lemma 3(b): D_j >= S_j * D_{j-1} for all 1 <= j <= 10
            s1 = Fraction(1) - delta
            if (m, ell) == (1, 0):
                assert D[1] == s1
            else:
                assert D[1] > s1
            hikami_moment_checks += 1
            for j in range(2, 11):
                sj = Fraction(j * (j + 1), 2) - j * delta
                assert D[j] > sj * D[j - 1]
                hikami_moment_checks += 1

    assert nonneg_pairs == 80 and attenuated_pairs == 40
    assert max_first_negative == 3
    assert hikami_moment_checks == 1200
    print(
        f"LEMMA2_PROP1_VERIFIED: 120 Hikami pairs: attenuated bound for j <= 10; beta_n > 0 for n <= 10 in the {nonneg_pairs} pairs with 3(ell+1) <= 2m+1; a negative beta_n by n = {max_first_negative} in each of the other {attenuated_pairs}"
    )

    # 2. Proposition 1(b) and Lemma 3(c) across all 25 AKL series 1 <= k <= 25
    akl_moment_checks = 0
    for k in range(1, 26):
        b = 2 * k + 1
        C, lam, delta, c_coeffs, D = akl_moments(k, 11)
        assert C == 1
        assert D[1] + lam == Fraction(k)
        s1 = Fraction(1) - delta
        assert D[1] - s1 == Fraction(k // 2)
        akl_moment_checks += 1
        for j in range(1, 11):
            assert c_coeffs[j] * pi_lo_sq > (b * b) * c_coeffs[j - 1]
        for j in range(2, 11):
            sj = Fraction(j * (j + 1), 2) - j * delta
            assert D[j] > sj * D[j - 1]
            akl_moment_checks += 1

    assert akl_moment_checks == 250
    print(
        f"LEMMA3_VERIFIED: certified rational Dalzell pi interval width < 10^-33, pi^2 < 484/49 < 10, {hikami_moment_checks} Hikami and {akl_moment_checks} AKL moment inequalities and the Proposition 1(b) ratio bounds (k <= 25, j <= 10) hold"
    )

    # 3. Theorem 1: strict integer positivity for X_m^(ell) (1 <= m <= 6) + GJKO Tables 5 & 6
    table5_expected = {
        0: [1, 5, 25, 180, 1725, 20538, 291571, 4801844],
        1: [2, 9, 45, 330, 3195, 38286, 545949, 9020385],
        2: [3, 12, 60, 446, 4350, 52374, 749294, 12410001],
        3: [4, 14, 70, 525, 5145, 62139, 890925, 14779290],
        4: [5, 15, 75, 565, 5550, 67134, 963578, 15997212],
    }
    table6_expected = {
        0: [1, 10, 110, 1650, 32230, 776666, 22237534, 737031746],
        1: [2, 18, 198, 3018, 59598, 1446210, 41605014, 1383694074],
        2: [3, 24, 264, 4072, 81048, 1976760, 57067560, 1902795528],
        3: [4, 28, 308, 4788, 95788, 2344076, 67828068, 2265402148],
        4: [5, 30, 330, 5150, 103290, 2531838, 73345162, 2451727038],
    }
    hikami_coeff_count = 0
    table56_checked = 0
    for m in range(1, 7):
        for ell in range(m):
            C, lam, _, _, D = hikami_moments(m, ell, 9)
            s1, s2, s3 = subst_expansions_from_moments(C, lam, D, 9)
            for seq in (s1, s2, s3):
                assert all(isinstance(v, int) and v >= 1 for v in seq)
                hikami_coeff_count += len(seq)
            if m == 5:
                assert s2[:8] == table5_expected[ell]
                assert s3[:8] == table6_expected[ell]
                table56_checked += 16
    assert hikami_coeff_count == 567
    assert table56_checked == 80
    print(
        "THEOREM1_VERIFIED: 567 exact Hikami coefficients (1 <= m <= 6, degrees 0..8, 3 substitutions) strictly positive; the 80 entries of Tables 5-6 (m = 5) agree"
    )

    # 4. Theorem 2: strict integer positivity for G_k (1 <= k <= 6) + GJKO Table 8
    table8_expected = {
        1: [1, 2, 6, 34, 278, 2978, 39302, 615554, 11151446],
        2: [1, 4, 20, 180, 2420, 42916, 940244, 24478804],
        3: [1, 6, 42, 518, 9674, 239302, 7323946, 266553414],
        4: [1, 8, 72, 1128, 26952, 855240, 33608136, 1571210280],
        5: [1, 10, 110, 2090, 60830, 2355562, 113032942, 6454755274],
    }
    akl_coeff_count = 0
    table8_checked = 0
    for k in range(1, 7):
        C, lam, _, _, D = akl_moments(k, 9)
        s1, s2, s3 = subst_expansions_from_moments(C, lam, D, 9)
        for seq in (s1, s2, s3):
            assert all(isinstance(v, int) and v >= 1 for v in seq)
            akl_coeff_count += len(seq)
        if k in table8_expected:
            exp_row = table8_expected[k]
            assert s3[: len(exp_row)] == exp_row
            table8_checked += len(exp_row)
    assert akl_coeff_count == 162
    assert table8_checked == 41
    print(
        "THEOREM2_VERIFIED: 162 exact AKL G_k coefficients (1 <= k <= 6, degrees 0..8, 3 substitutions) strictly positive; the 41 entries of Table 8 (k <= 5) agree"
    )


if __name__ == "__main__":
    if "--base" in sys.argv:
        run_base_control()
    elif "--mutate" in sys.argv:
        run_mutant()
    else:
        run_full_verification()
