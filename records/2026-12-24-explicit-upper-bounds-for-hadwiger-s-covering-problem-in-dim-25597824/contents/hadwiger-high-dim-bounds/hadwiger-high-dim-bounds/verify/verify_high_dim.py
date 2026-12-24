#!/usr/bin/env python3
"""
Exact-arithmetic evaluator for the bound formulas in
"Explicit upper bounds for Hadwiger's covering problem in dimensions 5 to 20".

What this script does:
  - Evaluates, with exact integer / Fraction arithmetic and outward rounding,
    upper bounds for the right-hand sides of the formulas in Theorems 2 and 3 at
    the stated rational parameters, and checks that each lies strictly below the
    claimed integer bound plus the rounding slack (B + 2 for Theorem 2, B + 1 for
    Theorem 3).
  - Checks the arithmetic of Remark 1 (3^n - 3 is even, 2^n <= 3^n - 3).
  - Prints comparison tables against published baselines. Baselines not tabulated
    in the literature are OUR numerical evaluations (50-digit Decimal,
    golden-section search, not certified minima) of published formulas:
    Gorodzha (arXiv:2609.23913) Proposition 3 optimised over delta, and the
    optimised Rogers bound of Arman-Bondarenko-Prymak (arXiv:2404.00547 v1,
    Proposition 7) for n = 15, 20.
  - Prints an illustrative table of the normalised linear coefficient at a
    fixed parameter choice (CHECK 5). This table is not a check.

What this script does NOT do: it does not check the proofs of the theorems,
lemmas or corollaries. It only evaluates the theorem formulas.

Python standard library only. Publication copy of the lab script; edits from the
campaign version: labels and messages only, plus removal of one comparison column
(a specialisation of Gorodzha's bound that the paper does not use). The numerical
procedures are unchanged.

Version 3 of the record: a guard refusing to run under `python -O` was added, and
the labels of CHECK 4 were changed. The baselines in CHECK 4 (Zong 3^n - 1, the
tables of Arman-Bondarenko-Prymak, our evaluation of Gorodzha's Proposition 3) are
older bounds, not the best known ones: for dimensions 5 to 8, smaller bounds were
stated in later preprints (see Section 2 and Table 1 of the paper). The numerical
procedures and assertions are unchanged.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from decimal import Decimal, getcontext
from fractions import Fraction
import platform
import sys
import time


# Fixed-point certification scale S = 10^60 (~199 bits of precision;
# handles probabilities down to 10^-35 at n = 20 with > 25 digits to spare).
SCALE = 10**60


def ceil_div(a: int, b: int) -> int:
    """Exact integer ceiling ceil(a / b) for integers a >= 0, b > 0."""
    assert isinstance(a, int) and isinstance(b, int) and a >= 0 and b > 0
    return (a + b - 1) // b


def floor_div(a: int, b: int) -> int:
    """Exact integer floor floor(a / b) for integers a >= 0, b > 0."""
    assert isinstance(a, int) and isinstance(b, int) and a >= 0 and b > 0
    return a // b


def pow_hi(num: int, den: int, exp: int, scale: int = SCALE) -> int:
    """
    Sound upward-rounded fixed-point power: returns integer U >= 0 such that
        (num / den) ** exp <= U / scale
    holds unconditionally for all integers 0 <= num <= den (den > 0), exp >= 0.

    Soundness proof by induction on binary exponentiation:
      - Initially base = ceil(num * scale / den) satisfies base / scale >= num / den.
      - Whenever x / scale >= X >= 0 and y / scale >= Y >= 0,
        ceil(x * y / scale) / scale >= (x / scale) * (y / scale) >= X * Y.
      - Hence res / scale >= (num / den) ** exp on termination.
    """
    assert isinstance(num, int) and isinstance(den, int) and isinstance(exp, int)
    assert 0 <= num <= den and den > 0 and exp >= 0 and scale > 0
    res = scale
    base = ceil_div(num * scale, den)
    e = exp
    while e > 0:
        if e & 1:
            res = ceil_div(res * base, scale)
        e >>= 1
        if e > 0:
            base = ceil_div(base * base, scale)
    return res


def pow_lo(num: int, den: int, exp: int, scale: int = SCALE) -> int:
    """
    Sound downward-rounded fixed-point power: returns integer L >= 0 such that
        L / scale <= (num / den) ** exp
    (used solely for diagnostic lower bounds showing discretization tightness).
    """
    assert isinstance(num, int) and isinstance(den, int) and isinstance(exp, int)
    assert 0 <= num <= den and den > 0 and exp >= 0 and scale > 0
    res = scale
    base = floor_div(num * scale, den)
    e = exp
    while e > 0:
        if e & 1:
            res = floor_div(res * base, scale)
        e >>= 1
        if e > 0:
            base = floor_div(base * base, scale)
    return res


def fmt_frac(x: Fraction, digits: int = 4) -> str:
    """Format an exact Fraction to fixed decimal places using exact integer division."""
    neg = x < 0
    if neg:
        x = -x
    mul = 10**digits
    scaled = (x.numerator * mul + x.denominator // 2) // x.denominator
    whole, frac = divmod(scaled, mul)
    sign = "-" if neg else ""
    return f"{sign}{whole:,d}.{frac:0{digits}d}"


def run_selftests() -> None:
    """Verify exact soundness of pow_hi / pow_lo against exact Fraction ** exp."""
    cases = [
        (0, 1, 0),
        (0, 1, 5),
        (1, 1, 0),
        (1, 1, 17),
        (999, 1000, 1),
        (999, 1000, 37),
        (99999, 100000, 150),
        (1234567, 1234569, 85),
    ]
    for num, den, exp in cases:
        exact = Fraction(num, den) ** exp
        hi = Fraction(pow_hi(num, den, exp, SCALE), SCALE)
        lo = Fraction(pow_lo(num, den, exp, SCALE), SCALE)
        assert lo <= exact <= hi, f"Soundness violation on ({num}/{den})^{exp}"
        assert hi - lo < Fraction(1, 10**50), f"Precision drift on ({num}/{den})^{exp}"
    print("[ok] Self-test: pow_lo <= exact <= pow_hi on 8 Fraction**exp cases (gap < 1e-50).")
    # Also cross-check sinh_over_x_hi against 55-digit Decimal sinh(x)/x
    getcontext().prec = 55
    for num, den in [(1, 1000), (1, 10), (1, 2), (9, 10)]:
        xf = Fraction(num, den)
        hi = sinh_over_x_hi(xf)
        xd = Decimal(num) / Decimal(den)
        exact_dec = ((xd.exp() - (-xd).exp()) / Decimal(2)) / xd
        hi_dec = Decimal(hi.numerator) / Decimal(hi.denominator)
        assert hi_dec >= exact_dec, f"sinh_over_x_hi violated at {num}/{den}"
    print("[ok] Self-test: sinh_over_x_hi >= sinh(x)/x (55-digit Decimal) at 4 points in (0, 1).")


# =============================================================================
# THEOREM 1: Symmetric Kissing-Parity Bound (all n >= 2)
# =============================================================================

# Arman-Bondarenko-Prymak (2025), arXiv:2404.00547, Table 2 (centrally symmetric)
ABP_2025_SYM = {
    4: 72,
    5: 305,
    6: 1292,
    7: 3954,
    8: 9370,
    9: 21738,
    10: 49608,
    11: 111721,
    12: 248895,
    13: 549506,
    14: 1203936,
}

# Arman-Bondarenko-Prymak (2025), arXiv:2404.00547, Table 1 (general asymmetric)
ABP_2025_ASYM = {
    5: 933,
    6: 6137,
    7: 41377,
    8: 284096,
    9: 2064332,
    10: 8950599,
    11: 38482394,
    12: 164319569,
    13: 697656132,
    14: 2947865482,
}


def certify_theorem_1() -> None:
    print("\n=== CHECK 1: REMARK 1 ARITHMETIC (c_pm(K) <= 3^n - 3 for non-parallelotopes) ===")
    print(f"{'n':>2s} | {'2^n (cube)':>10s} | {'Rem 1 (c_pm)':>12s} | {'Zong 1995':>10s} | {'ABP 2025 T2':>11s} | {'vs Zong':>8s} | {'vs ABP':>9s}")
    print("-" * 78)
    for n in range(2, 11):
        cube = 2**n
        thm1 = 3**n - 3
        zong = 3**n - 1
        assert thm1 % 2 == 0, "3^n - 3 must be even"
        assert cube <= thm1, f"Parallelepiped case 2^n <= 3^n - 3 failed at n={n}"
        assert zong - thm1 == 2
        if n in ABP_2025_SYM:
            abp = ABP_2025_SYM[n]
            print(f"{n:2d} | {cube:10,d} | {thm1:12,d} | {zong:10,d} | {abp:11,d} | {thm1 - zong:+8,d} | {thm1 - abp:+9,d}")
        else:
            print(f"{n:2d} | {cube:10,d} | {thm1:12,d} | {zong:10,d} | {'--':>11s} | {thm1 - zong:+8,d} | {'--':>9s}")
    print("[ok] Remark 1 arithmetic (parity, 2^n <= 3^n - 3) for n = 2..10.")


# =============================================================================
# THEOREM 2: Symmetric-Pair Radial-Shell Direct Covering (c_pm(K), n >= 9)
# =============================================================================

# Exact rational parameters: (n, p_gamma, p_R, denom, M_p, L_subintervals, claimed_even_bound)
THEOREM_2_WITNESSES = [
    (9,   4396, 195729, 100000,      7513,   100,    15762),
    (10,  3761, 196498, 100000,     17592,   100,    36632),
    (11,  3271, 197078, 100000,     40448,   100,    83756),
    (12,  2883, 197526, 100000,     91669,   100,   188998),
    (13,  2569, 197878, 100000,    205334,   100,   421880),
    (14,  2312, 198161, 100000,    455485,   150,   933202),
    (15,  2097, 198391, 100000,   1002133,   150,  2048398),
    (20,  1406, 199081, 100000,  47280390,   200, 95933710),
]


def sinh_over_x_hi(x: Fraction) -> Fraction:
    """
    Sound exact rational upper bound on sinh(x) / x for 0 < x < 1:
      sinh(x) / x = sum_{k=0}^infty x^{2k} / (2k+1)!
                  <= 1 + x^2 / 6 + x^4 / 120 + x^6 / (5040 * (1 - x^2 / 72)),
    since for all k >= 3, (2k+1)! >= 7! * 72^{k-3} = 5040 * 72^{k-3}.
    """
    assert Fraction(0, 1) < x < Fraction(1, 1), f"sinh_over_x_hi requires 0 < x < 1, got {x}"
    x2 = x * x
    x4 = x2 * x2
    x6 = x4 * x2
    tail = x6 / (Fraction(5040, 1) * (Fraction(1, 1) - x2 / Fraction(72, 1)))
    return Fraction(1, 1) + x2 / Fraction(6, 1) + x4 / Fraction(120, 1) + tail


def certify_theorem_2() -> dict:
    """
    Exact rational (outward-rounded) upper evaluation of the formula of Theorem 2:
      E[2*M_p + 2*N_p] <= 2*M_p + (1/g^n) * int_{1-g}^{1+g} n*rho^{n-1} * (1 - 2*(s(rho)/R)^n)^{M_p} d_rho
    where s(rho) = min(1 - g, (R + 1 - g - rho) / 2).

    Piece 1 on [1-g, rho_*] (rho_* = min(1+g, max(1-g, R - (1-g)))):
      s(rho) = 1 - g is constant, so the integral equals
        (rho_*^n - (1-g)^n) * (1 - 2*((1-g)/R)^n)^{M_p}.

    Piece 2 on [rho_*, 1+g]:
      Let u(rho) = (R + 1 - g - rho) / (2*R) and h(rho) = n * rho^{n-1} * (1 - 2*u(rho)^n)^{M_p}.
      Then psi(rho) = ln h(rho) is strictly concave on [rho_*, 1+g]:
        psi''(rho) = -(n-1)/rho^2 - M_p * (n/(2*R^2)) * u^{n-2} * ((n-1) + 2*u^n) / (1 - 2*u^n)^2 < 0.
      Therefore on any subinterval [a_j, b_j] with midpoint m_j = (a_j+b_j)/2 and
      half-width Delta = (b_j-a_j)/2, tangent dominance gives
        h(rho) <= h(m_j) * exp(Lambda_j * (rho - m_j)),   Lambda_j = psi'(m_j) > 0,
      and integrating exactly yields
        int_{a_j}^{b_j} h(rho) d_rho <= h(m_j) * (2*Delta) * sinh(Lambda_j * Delta) / (Lambda_j * Delta).
      Bounding sinh(x)/x <= sinh_over_x_hi(x) (for 0 < x < 1) and (1 - 2*u(m_j)^n)^{M_p}
      via pow_hi(..., SCALE=10^60) yields an exact rational upper bound with O(1/L^2) error.

    Because 2*M_p + 2*N_p is an even integer, strict inequality RHS_hi < B + 2
    proves c(K) <= c_pm(K) <= B.
    """
    print("\n=== CHECK 2: THEOREM 2 FORMULA, EXACT UPPER EVALUATION (symmetric bodies) ===")
    print(f"{'n':>2s} | {'gamma':>8s} | {'R':>8s} | {'M_p':>10s} | {'L':>4s} | {'Upper bound I_n':>16s} | {'< B+2 (Bound B)':>16s} | {'Margin':>9s}")
    print("-" * 95)
    results = {}
    for n, pg, pR, D, Mp, L, B in THEOREM_2_WITNESSES:
        assert n >= 3
        assert B % 2 == 0 and B > 0
        assert Mp >= 0 and L >= 1
        g = Fraction(pg, D)
        R = Fraction(pR, D)
        a = Fraction(1, 1) - g  # 1 - gamma
        # Verify all theorem hypotheses in exact rational arithmetic
        assert Fraction(0, 1) < g < Fraction(1, 2), f"Invalid gamma at n={n}"
        assert a < R <= Fraction(2, 1), f"Invalid R at n={n}"
        assert R + a > Fraction(1, 1) + g, f"Invalid R + (1-g) <= 1+g at n={n}"

        lo_end = a                   # 1 - g
        hi_end = Fraction(1, 1) + g  # 1 + g
        rstar = min(hi_end, max(lo_end, R - a))

        # Piece 1: [1-g, rstar], s(rho) = a = 1 - g
        p1 = Fraction(2, 1) * ((a / R) ** n)
        assert Fraction(0, 1) < p1 < Fraction(1, 1)
        q1 = Fraction(1, 1) - p1
        u1 = pow_hi(q1.numerator, q1.denominator, Mp, SCALE)
        w1 = (rstar**n - lo_end**n) / (g**n)
        assert w1 >= 0
        piece1_hi = w1 * Fraction(u1, SCALE)

        # Piece 2: [rstar, 1+g], L equal subintervals using exact log-concave tangent bound
        piece2_hi = Fraction(0, 1)
        if rstar < hi_end:
            span = hi_end - rstar
            width = span / Fraction(L, 1)       # 2 * Delta
            delta = width / Fraction(2, 1)      # Delta
            g_pow_n = g ** n
            two_R = Fraction(2, 1) * R
            piece2_sum_int = 0

            for j in range(L):
                m = rstar + (Fraction(2 * j + 1, 2)) * width
                # u(m) = (R + a - m) / (2 * R)
                u_m = (R + a - m) / two_R
                assert Fraction(0, 1) < u_m < Fraction(1, 1), f"u(m) out of range at n={n}, j={j}"
                u_nm1 = u_m ** (n - 1)
                u_n = u_nm1 * u_m
                p_m = Fraction(2, 1) * u_n
                assert Fraction(0, 1) < p_m < Fraction(1, 1), f"2*u^n out of (0,1) at n={n}, j={j}"
                q_m = Fraction(1, 1) - p_m

                # Exact rational slope Lambda_j = psi'(m) = (n-1)/m + M_p * (n/R) * u^{n-1} / (1 - 2*u^n)
                lam = Fraction(n - 1, 1) / m + Fraction(Mp * n, 1) * u_nm1 / (R * q_m)
                x = lam * delta
                factor = sinh_over_x_hi(x)  # asserts 0 < x < 1

                g_hi = Fraction(pow_hi(q_m.numerator, q_m.denominator, Mp, SCALE), SCALE)
                term = (Fraction(n, 1) * (m ** (n - 1)) * g_hi * width * factor) / g_pow_n
                # Sound upward rounding to SCALE = 10^60 avoids cross-term Fraction denominator blowup
                piece2_sum_int += ceil_div(term.numerator * SCALE, term.denominator)

            piece2_hi = Fraction(piece2_sum_int, SCALE)

        total_hi = Fraction(2 * Mp, 1) + piece1_hi + piece2_hi
        target = Fraction(B + 2, 1)
        margin = target - total_hi
        assert total_hi < target, (
            f"FAILED Theorem 2 at n={n}: total_hi={fmt_frac(total_hi)} >= {B + 2}"
        )
        results[n] = (B, total_hi, margin)
        print(
            f"{n:2d} | {fmt_frac(g, 5):>8s} | {fmt_frac(R, 5):>8s} | {Mp:10,d} | {L:4d} | "
            f"{fmt_frac(total_hi):>16s} | {B:16,d} | {fmt_frac(margin):>9s}"
        )
    print("[ok] Theorem 2 formula: exact upper evaluation < B + 2 for n in {9, 10, 11, 12, 13, 14, 15, 20}.")
    return results


# =============================================================================
# THEOREM 3: General Asymmetric Continuous Thin-Shell + Overlap-Energy (d >= 5)
# =============================================================================

# Exact rational parameters: (d, p_gamma, denom, M, claimed_bound)
THEOREM_3_WITNESSES = [
    (5,   5452, 100000,        572,        614),
    (6,   4435, 100000,       1487,       1570),
    (7,   3706, 100000,       3683,       3849),
    (8,   3162, 100000,       8826,       9156),
    (9,   2745, 100000,      20645,      21302),
    (10,  2417, 100000,      47407,      48714),
    (11,  2154, 100000,     107290,     109892),
    (12,  1938, 100000,     239972,     245151),
    (13,  1758, 100000,     531538,     541853),
    (14,  1606, 100000,    1167766,    1188317),
    (15,  1477, 100000,    2547700,    2588662),
    (20,  1041, 100000,  116627021,  117919709),
]


def certify_theorem_3() -> dict:
    """
    Exact rational (outward-rounded) upper evaluation of the formula of Theorem 3:
      E[M + N] <= M + (2 / gamma)^d * ((1 + gamma)^d - (1 - gamma)^d) * (1 - ((1 - gamma)/2)^d)^M.
    Since M + N is an integer, strict inequality RHS_hi < B + 1 proves H_d <= B.
    """
    print("\n=== CHECK 3: THEOREM 3 FORMULA, EXACT UPPER EVALUATION (general bodies) ===")
    print(f"{'d':>2s} | {'gamma':>8s} | {'M':>11s} | {'Upper bnd Phi_d':>16s} | {'< B+1 (Bound B)':>16s} | {'Margin':>9s}")
    print("-" * 78)
    results = {}
    for d, pg, D, M, B in THEOREM_3_WITNESSES:
        assert d >= 3 and M >= 0 and B > 0
        g = Fraction(pg, D)
        assert Fraction(0, 1) < g < Fraction(1, 2), f"Invalid gamma at d={d}"

        # Exact A = (2/g)^d * ((1+g)^d - (1-g)^d)
        # Write as exact Fraction
        A = (Fraction(2, 1) / g) ** d * ((Fraction(1, 1) + g) ** d - (Fraction(1, 1) - g) ** d)
        assert A > 0
        p = ((Fraction(1, 1) - g) / Fraction(2, 1)) ** d
        assert Fraction(0, 1) < p < Fraction(1, 1)
        q = Fraction(1, 1) - p

        u = pow_hi(q.numerator, q.denominator, M, SCALE)
        total_hi = Fraction(M, 1) + A * Fraction(u, SCALE)
        target = Fraction(B + 1, 1)
        margin = target - total_hi
        assert total_hi < target, (
            f"FAILED Theorem 3 at d={d}: total_hi={fmt_frac(total_hi)} >= {B + 1}"
        )
        results[d] = (B, total_hi, margin)
        print(
            f"{d:2d} | {fmt_frac(g, 5):>8s} | {M:11,d} | {fmt_frac(total_hi):>16s} | "
            f"{B:16,d} | {fmt_frac(margin):>9s}"
        )
    print("[ok] Theorem 3 formula: exact upper evaluation < B + 1 for d in {5..15, 20}.")
    return results


# =============================================================================
# CHECK 4: HIGH-PRECISION BASELINE REPRODUCTION (50-DIGIT DECIMAL)
# =============================================================================

def _dec_ceil(x: Decimal) -> int:
    n = int(x)
    return n if Decimal(n) >= x else n + 1


def _dec_floor(x: Decimal) -> int:
    n = int(x)
    return n if Decimal(n) <= x else n - 1


def gorodzha_prop3_bound(d: int) -> int:
    """
    OUR numerical optimisation over delta of Gorodzha (arXiv:2609.23913 v1) Proposition 3:
      N(K, (1-delta)K) <= 1 + ceil( d * ((2 - 2*delta)/(1 - 2*delta))^d * ln(4/delta + 2) ).
    Gorodzha gives no numerical table; these values are ours. 50-digit Decimal,
    golden-section search over delta in (0, 1/2); not a certified minimum.
    """
    getcontext().prec = 55
    c_num = Decimal(4)
    c_add = Decimal(2)

    def f(delta: Decimal) -> Decimal:
        ratio = (Decimal(2) - Decimal(2) * delta) / (Decimal(1) - Decimal(2) * delta)
        return Decimal(d) * (ratio ** d) * ((c_num / delta + c_add).ln())

    # Unimodal on (0, 1/2): golden-section search
    lo = Decimal("1e-7")
    hi = Decimal("0.499")
    phi = (Decimal(5).sqrt() - Decimal(1)) / Decimal(2)
    x1 = hi - phi * (hi - lo)
    x2 = lo + phi * (hi - lo)
    f1, f2 = f(x1), f(x2)
    for _ in range(140):
        if f1 < f2:
            hi, x2, f2 = x2, x1, f1
            x1 = hi - phi * (hi - lo)
            f1 = f(x1)
        else:
            lo, x1, f1 = x1, x2, f2
            x2 = lo + phi * (hi - lo)
            f2 = f(x2)
    best_val = min(f1, f2)
    return 1 + _dec_ceil(best_val)


def abp_prop7_sym_bound(n: int) -> int:
    """
    OUR evaluation (for n = 15, 20, which ABP do not tabulate) of the optimised Rogers
    bound of Arman-Bondarenko-Prymak (arXiv:2404.00547 v1, Proposition 7):
      H_n^s <= floor( 2^n * min_{x in (0, 1/n)} (1 + x)^n * (1 - n * ln(x)) )
    using 50-digit Decimal golden-section search.
    """
    getcontext().prec = 55

    def f(x: Decimal) -> Decimal:
        return (Decimal(2) ** n) * ((Decimal(1) + x) ** n) * (Decimal(1) - Decimal(n) * x.ln())

    lo = Decimal("1e-9")
    hi = Decimal(1) / Decimal(n) - Decimal("1e-9")
    phi = (Decimal(5).sqrt() - Decimal(1)) / Decimal(2)
    x1 = hi - phi * (hi - lo)
    x2 = lo + phi * (hi - lo)
    f1, f2 = f(x1), f(x2)
    for _ in range(140):
        if f1 < f2:
            hi, x2, f2 = x2, x1, f1
            x1 = hi - phi * (hi - lo)
            f1 = f(x1)
        else:
            lo, x1, f1 = x1, x2, f2
            x2 = lo + phi * (hi - lo)
            f2 = f(x2)
    return _dec_floor(min(f1, f2))


def print_baseline_comparisons(thm2_res: dict, thm3_res: dict) -> None:
    print("\n=== CHECK 4A: CENTRALLY SYMMETRIC COMPARISON (H_n^s, c_pm(K); n = 5..15, 20) ===")
    print("Zong = 3^n - 1; ABP = Table 2 of arXiv:2404.00547 (n <= 14), our evaluation of its Prop. 7 (n = 15, 20)")
    print(f"{'n':>2s} | {'Zong 1995':>12s} | {'ABP':>12s} | {'min(Zong,ABP)':>13s} | {'This note':>12s} | {'Delta':>13s} | {'Source':>8s}")
    print("-" * 90)
    for n in [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20]:
        zong = 3**n - 1
        abp = ABP_2025_SYM[n] if n in ABP_2025_SYM else abp_prop7_sym_bound(n)
        best_prior = min(zong, abp)
        if n <= 8:
            ours = 3**n - 3
            src = "Rem 1"
        else:
            ours = thm2_res[n][0]
            src = "Thm 2"
        assert ours < best_prior, f"Symmetric bound is not below min(Zong, ABP) at n={n}"
        zong_str = f"{zong:12,d}" if zong < 10**10 else f"{zong:12.3e}"
        print(f"{n:2d} | {zong_str} | {abp:12,d} | {best_prior:13,d} | {ours:12,d} | {ours - best_prior:+13,d} | {src:>8s}")

    print("\n=== CHECK 4B: GENERAL BODIES (H_d, d = 5..15, 20) ===")
    print("Gor. P3 opt = our optimisation of Gorodzha's Prop. 3 over delta (arXiv:2609.23913 has no numeric table)")
    print(f"{'d':>2s} | {'ABP 2025 T1':>14s} | {'Gor. P3 opt':>14s} | {'Thm 3':>14s} | {'vs Gor. P3':>14s} | {'Ratio':>7s}")
    print("-" * 80)
    for d in [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20]:
        abp_str = f"{ABP_2025_ASYM[d]:14,d}" if d in ABP_2025_ASYM else f"{'--':>14s}"
        gor = gorodzha_prop3_bound(d)
        ours = thm3_res[d][0]
        assert ours < gor, f"Asymmetric bound did not beat Gorodzha at d={d}"
        if d in ABP_2025_ASYM:
            assert ours < ABP_2025_ASYM[d]
        ratio = ours / gor
        print(f"{d:2d} | {abp_str} | {gor:14,d} | {ours:14,d} | {ours - gor:+14,d} | {ratio:7.4f}")
    print("[ok] Each listed bound of this note is smaller than the older baselines in its row.")
    print("     (Not a comparison with the best known bounds: for dimensions 5-8 later preprints state smaller ones.)")


# =============================================================================
# CHECK 5: ASYMPTOTIC COROLLARIES 2A & 3A NUMERICAL SANITY CHECK (d = 50..1000)
# =============================================================================

def check_asymptotics() -> None:
    """
    Verify numerically (50-digit Decimal) that the linear coefficient c(d) defined by
        bound(d) / 2^d = d*ln(d) + d*ln(ln(d)) + c(d) * d
    approaches:
      - Cor 2A (Thm 2 with R=2, gamma = 1/(d*ln d)):  1 - ln 2 ~= 0.30685
      - Cor 3A (Thm 3 with gamma = 1/(d*ln d)):       1.00000
      - Gorodzha Prop. 3 (delta = 1/(d*ln d)):        1 + 2*ln 2 ~= 2.38629 (our analysis)
    """
    getcontext().prec = 55
    ln2 = Decimal(2).ln()
    print("\n=== CHECK 5 (ILLUSTRATIVE PRINTOUT ONLY, NOT A CHECK): c(d) = (bound/2^d - d ln d - d ln ln d) / d ===")
    print("Closed-form bounds at gamma = delta = 1/(d ln d). Limits as d -> infinity (from the corollaries):")
    print(f"  Cor 2A -> {float(1 - ln2):.5f} (1 - ln 2), Cor 3A -> 1.00000; Gorodzha P3 at this delta -> {float(1 + 2*ln2):.5f} (our analysis)")
    print("  Convergence is slow (error of order ln ln d / ln d); the d = 1000 values are still far from the limits.")
    print(f"{'d':>5s} | {'Cor 2A (R=2)':>13s} | {'Cor 3A (Asym)':>13s} | {'Gorodzha P3':>13s} | {'Cor3A - Gor':>12s}")
    print("-" * 68)
    for d in [20, 50, 100, 250, 500, 1000]:
        dd = Decimal(d)
        lnd = dd.ln()
        lnlnd = lnd.ln()
        g = Decimal(1) / (dd * lnd)

        # Cor 2A closed-form R=2 upper bound: 2/p * (1 + ln(A*p/2)) + 2
        # where p = 2 * ((1-g)/2)^d, A = ((1+g)^d - (1-g)^d) / g^d
        inv_1mg_d = (Decimal(1) - g) ** (-d)  # 2 / (p * 2^d)
        # A * p / 2 = ((1+g)^d - (1-g)^d) * ((1-g)/(2*g))^d
        Ap_half = ((Decimal(1) + g) ** d - (Decimal(1) - g) ** d) * (((Decimal(1) - g) / (Decimal(2) * g)) ** d)
        cor2_norm = inv_1mg_d * (Decimal(1) + Ap_half.ln()) + Decimal(2) / (Decimal(2) ** d)
        c2 = (cor2_norm - dd * lnd - dd * lnlnd) / dd

        # Cor 3A closed-form upper bound: 1/p * (1 + ln(A*p)) + 1
        # A * p = ((1+g)^d - (1-g)^d) * ((1-g)/g)^d
        Ap_asym = ((Decimal(1) + g) ** d - (Decimal(1) - g) ** d) * (((Decimal(1) - g) / g) ** d)
        cor3_norm = inv_1mg_d * (Decimal(1) + Ap_asym.ln()) + Decimal(1) / (Decimal(2) ** d)
        c3 = (cor3_norm - dd * lnd - dd * lnlnd) / dd

        # Gorodzha Prop. 3 with delta = 1/(d*ln d)
        gor_norm = dd * (((Decimal(1) - g) / (Decimal(1) - Decimal(2) * g)) ** d) * ((Decimal(4) / g + Decimal(2)).ln())
        cg = (gor_norm - dd * lnd - dd * lnlnd) / dd

        print(f"{d:5d} | {float(c2):13.5f} | {float(c3):13.5f} | {float(cg):13.5f} | {float(c3 - cg):+12.5f}")
    print("(illustrative only; no assertion is made in CHECK 5)")


def main() -> None:
    t0 = time.perf_counter()
    print(f"Python {sys.version.split()[0]} on {platform.platform()} ({platform.machine()})")
    print(f"Fixed-point scale S = 10^60 (exact integer arithmetic with outward rounding).")
    run_selftests()
    certify_theorem_1()
    thm2_res = certify_theorem_2()
    thm3_res = certify_theorem_3()
    print_baseline_comparisons(thm2_res, thm3_res)
    check_asymptotics()
    elapsed = time.perf_counter() - t0
    print(f"\nAll assertions in CHECKS 1-4 held. Finished in {elapsed:.3f}s.")


if __name__ == "__main__":
    main()
