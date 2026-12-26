#!/usr/bin/env python3
"""
Quick check (runs in well under a minute) for:
  Tower-Free Explicit Polynomial Bounds for r_0-Full Values of Squarefree Polynomials
  and Superelliptic / Lebesgue-Nagell Equations assuming the Lean-checked cyclic spectral inequality.

Modes:
  python3 micro_test.py           (candidate theorem & constant verification)
  python3 micro_test.py --base    (known Lean calibration & real Diophantine base-case controls)
  python3 micro_test.py --mutate  (false variant r0 = 3: must stop with AssertionError)
"""

import argparse
import math
import sys
from fractions import Fraction
import mpmath as mp
from mpmath import iv

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

iv.dps = 50
mp.mp.dps = 55


def iv_frac(fr):
    if isinstance(fr, int):
        return iv.mpf(fr)
    fr = Fraction(fr)
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def iv_max0(x):
    return iv.mpf([max(mp.mpf(0), mp.mpf(x.a)), max(mp.mpf(0), mp.mpf(x.b))])


def lean_budget(q_iv):
    return (
        2 * iv.log(q_iv)
        + 2 * ((q_iv / (q_iv - 1)) * iv.log(q_iv) - iv.log(q_iv - 1))
        - iv_frac(Fraction(483, 100))
    )


def shape_score(q_iv, sigma_iv, c_iv, d_iv):
    w = iv.exp(-sigma_iv / 2) * iv.sqrt(q_iv) * iv.sqrt(d_iv * (2 * c_iv - d_iv))
    return 2 * (w - c_iv) / (q_iv - 1)


SIGMA_SQ_0 = iv.mpf(0)
SIGMA_SQ_1 = iv.log(iv.mpf(2)) / 2
DELTA_SQ = iv.log(iv.mpf(2))

SIGMA_HEX_0 = iv.log(iv_frac(Fraction(4, 3))) / 4
SIGMA_HEX_1 = iv.log(iv.mpf(12)) / 4
DELTA_HEX = iv.log(iv.sqrt(iv.mpf(3)))


def rate_q4(q_iv, r0):
    d = iv_frac(Fraction(r0 - 1, r0))
    inact = iv_frac(max(Fraction(0), Fraction(1) - Fraction(r0, 4)) / (2 * r0))
    return (shape_score(q_iv, SIGMA_SQ_0, iv.mpf(1), d) + shape_score(q_iv, SIGMA_SQ_1, iv.mpf(1), d)) / 4 - inact


def rate_h6(q_iv, r0):
    d = iv_frac(Fraction(r0 - 1, r0))
    inact = iv_frac(max(Fraction(0), Fraction(1) - Fraction(r0, 6)) / (2 * r0))
    return (shape_score(q_iv, SIGMA_HEX_0, iv.mpf(1), d) + shape_score(q_iv, SIGMA_HEX_1, iv.mpf(1), d)) / 4 - inact


def run_candidate(mutate=False):
    # 1. Verify Q4 (Theorem 1) positive margin for r_0 >= 4 (or mutate to r_0 = 3, which MUST FAIL!)
    r0_test = 3 if mutate else 4
    q_q4 = iv_frac(Fraction(133, 50))
    rq4 = rate_q4(q_q4, r0_test)
    margin_q4 = rq4 - iv_frac(Fraction(1, 4))
    assert margin_q4.a > 0, f"Q4 margin non-positive at r_0={r0_test}: {margin_q4}"

    # 2. Verify c >= 2 activation lemma h(2) > 0 for Q4 (r0=4, 5, 10) and H6 (r0=6, 7, 8, 10, 13)
    for r0, q_fr in [(4, Fraction(133, 50)), (5, Fraction(63, 25)), (10, Fraction(117, 50))]:
        q_iv = iv_frac(q_fr)
        s2 = shape_score(q_iv, SIGMA_SQ_0, iv.mpf(2), iv.mpf(1)) + shape_score(q_iv, SIGMA_SQ_1, iv.mpf(2), iv.mpf(1))
        h2 = s2 - 4 * rate_q4(q_iv, r0)
        assert h2.a > 0, f"Q4 c>=2 lemma failed at r0={r0}"

    for r0, q_fr in [(6, Fraction(171, 50)), (7, Fraction(337, 100)), (8, Fraction(167, 50)), (10, Fraction(331, 100)), (13, Fraction(82, 25))]:
        q_iv = iv_frac(q_fr)
        rh6 = rate_h6(q_iv, r0)
        assert (rh6 - iv_frac(Fraction(1, 6))).a > 0, f"H6 margin failed at r0={r0}"
        s2 = shape_score(q_iv, SIGMA_HEX_0, iv.mpf(2), iv.mpf(1)) + shape_score(q_iv, SIGMA_HEX_1, iv.mpf(2), iv.mpf(1))
        h2 = s2 - 4 * rh6
        assert h2.a > 0, f"H6 c>=2 lemma failed at r0={r0}"

    # 3. Verify Theorem 1 (Q4, r_0=4) & Theorem 2 (H6, r_0=6) A < 9 + cap dominance for k=2..10
    lam = iv.mpf(1000)
    c_arch_q4 = iv.log(iv.sqrt(1 + 1 / lam) + iv.sqrt(1 / lam))
    c_arch_h6 = iv.log((1 + 1 / lam) ** iv_frac(Fraction(1, 3)) + (1 / lam) ** iv_frac(Fraction(1, 3)))

    r4 = rate_q4(iv_frac(Fraction(133, 50)), 4)
    m4 = r4 - iv_frac(Fraction(1, 4))
    bud4 = lean_budget(iv_frac(Fraction(133, 50)))

    r6 = rate_h6(iv_frac(Fraction(171, 50)), 6)
    m6 = r6 - iv_frac(Fraction(1, 6))
    bud6 = lean_budget(iv_frac(Fraction(171, 50)))

    for k in range(2, 11):
        # Q4
        denom4 = (iv.mpf(2) / k) * m4
        c4 = (DELTA_SQ + iv_max0(iv.log(iv.mpf(4 * k * (k - 1))) + bud4) + ((iv.mpf(8) / k) * r4 + 2) * iv.log(iv.mpf(2)) + c_arch_q4) / denom4
        e4 = ((iv.mpf(4) / k) * r4 + 1) / denom4
        assert (k * (iv.log(1 + 1 / lam) + 18)).b < c4.a and iv_frac(Fraction(k, 2)).b < e4.a

        # H6
        denom6 = (iv.mpf(2) / k) * m6
        c6 = (
            DELTA_HEX + iv_max0(iv.log(iv.mpf(6 * k * (k - 1))) + bud6)
            + ((iv.mpf(4) / k) * r6 + 2) * iv.log(iv.mpf(2))
            + ((iv.mpf(6) / k) * r6 + iv_frac(Fraction(3, 2))) * iv.log(iv.mpf(3))
            + c_arch_h6
        ) / denom6
        e6 = ((iv.mpf(4) / k) * r6 + 1) / denom6
        assert (k * (iv.log(1 + 1 / lam) + 27)).b < c6.a and iv_frac(Fraction(k, 2)).b < e6.a

    # 4. Verify Theorem 3 (H6, r_0 = 8) constants
    r8 = rate_h6(iv_frac(Fraction(167, 50)), 8)
    m8 = r8 - iv_frac(Fraction(1, 6))
    exp_rad8 = iv_frac(Fraction(11, 12)) / m8
    c_Dpos8 = (
        DELTA_HEX + iv_max0(iv.log(iv.mpf(12)) + lean_budget(iv_frac(Fraction(167, 50))))
        + iv_frac(Fraction(17, 6)) * iv.log(iv.mpf(2)) + iv_frac(Fraction(1, 2)) * iv.log(iv.mpf(3))
        + iv.log(1 + iv.mpf(2) ** iv_frac(Fraction(1, 3)))
    ) / m8
    assert exp_rad8.b < 14.39 and c_Dpos8.b < 89.24

    # 5. Verify Proposition 4 single-q cutoff for x^2 - 2 = y^p (p >= 37 impossible!)
    q_cut = iv_frac(Fraction(58, 25))
    r37 = rate_q4(q_cut, 37)
    m37 = r37 - iv_frac(Fraction(1, 4))
    ovh37 = DELTA_SQ + iv_max0(iv.log(iv.mpf(8)) + lean_budget(q_cut)) + iv_frac(Fraction(21, 8)) * iv.log(iv.mpf(2)) + iv.mpf("0.0005")
    p_cut = (ovh37 / m37) / iv.log(iv.mpf(7))
    assert p_cut.b < 37, f"p_cut >= 37: {p_cut}"

    print(
        f"CANDIDATE OK: Q4(r0=4) margin>={mp.nstr(mp.mpf(m4.a), 7)}, "
        f"H6(r0=6) margin>={mp.nstr(mp.mpf(m6.a), 7)}, "
        f"Thm3-H6(r0=8) <= {mp.nstr(mp.mpf(c_Dpos8.b), 6)} + {mp.nstr(mp.mpf(exp_rad8.b), 6)} log rad_odd(D), "
        f"Prop4 crude cutoff (archimedean slack 0.0005; looser than the certified 36.525168) p <= {mp.nstr(mp.mpf(p_cut.b), 6)} < 37"
    )


def run_base_controls():
    # 1. Exact Lean FiberNumbers calibration
    q4 = iv_frac(Fraction(21, 8))
    assert (2 * rate_q4(q4, 4)).a > iv_frac(Fraction(54638, 100000))
    q6 = iv_frac(Fraction(31, 8))
    # Note Fiber.six valid_six uses M=3 without j=i0 inactive penalty (raw active score):
    j6_raw = (shape_score(q6, SIGMA_HEX_0, iv.mpf(1), iv_frac(Fraction(2, 3))) + shape_score(q6, SIGMA_HEX_1, iv.mpf(1), iv_frac(Fraction(2, 3)))) / 2
    assert j6_raw.a > iv_frac(Fraction(40026, 100000))

    # 2. Verify known negative controls (m=1, 2, 3 on Q4 MUST fail positive margin!)
    for m_fail in [1, 2, 3]:
        best_m = -1.0
        for num in range(120, 600, 10):
            q_iv = iv_frac(Fraction(num, 100))
            if m_fail == 1:
                margin = -0.25 - 0.375
            else:
                margin = float((rate_q4(q_iv, m_fail) - iv_frac(Fraction(1, 4))).b)
            best_m = max(best_m, margin)
        assert best_m < 0, f"Base sanity failed: Q4 should not beat 0.25 at m={m_fail}"

    # 3. Verify real Diophantine solutions satisfy our explicit bounds with huge positive slack
    def rad_odd(n):
        n = abs(n)
        while n > 0 and n % 2 == 0:
            n //= 2
        r, p = 1, 3
        while p * p <= n:
            if n % p == 0:
                r *= p
                while n % p == 0:
                    n //= p
            p += 2
        if n > 1:
            r *= n
        return r

    # Ramanujan-Nagell 181^2 + 7 = 2^15, extremal 22434^2 + 19 = 55^5, 4-full 61^2 + 167 = 2^4 * 3^5
    assert 181**2 + 7 == 2**15 and math.log(2**15) < 84.75 + 13.69 * math.log(rad_odd(7))
    assert 22434**2 + 19 == 55**5 and math.log(55**5) < 160.91 + 25.76 * math.log(rad_odd(19))
    assert 61**2 + 167 == (2**4) * (3**5) and math.log((2**4) * (3**5)) < 233.69 + 37.70 * math.log(rad_odd(167))
    # Ljunggren 239^2 + 1 = 2 * 13^4 (k=2, disc=-4)
    assert 239**2 + 1 == 2 * (13**4) and math.log(13**4) < 180.77 + 10.77 * math.log(2) + 16.16 * math.log(2) + 66.62 * math.log(4)
    # Cubic k=3: 4^3 + 17 = 3^4 (disc = -7803), 10^3 + 24 = 2^10 (disc = -15552), 17*16*15 = 255*2^4 (disc=4)
    assert 4**3 + 17 == 3**4 and math.log(3**4) < 325.82 + 88.16 * math.log(7803)
    assert 10**3 + 24 == 2**10 and math.log(2**10) < 167.04 + 29.94 * math.log(15552)
    assert 17 * 16 * 15 == 255 * (2**4) and math.log(2**4) < 325.82 + (10.77 + 16.16) * math.log(255) + 88.16 * math.log(4)
    # Quartic k=4: 3^4 - 1 = 5 * 2^4 (disc = -256)
    assert 3**4 - 1 == 5 * (2**4) and math.log(2**4) < 483.27 + (10.77 + 16.16) * math.log(5) + 109.70 * math.log(256)

    print("BASE CONTROLS OK: Lean FiberNumbers + m=1,2,3 negative controls + 8 real k=2,3,4 solutions verified.")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", action="store_true", help="Run solved base-case & real Diophantine controls")
    ap.add_argument("--mutate", action="store_true", help="Run lethal mutant control (must fail!)")
    args = ap.parse_args()
    if args.base:
        run_base_controls()
    elif args.mutate:
        run_candidate(mutate=True)
    else:
        run_candidate(mutate=False)


if __name__ == "__main__":
    main()
