#!/usr/bin/env python3
"""
Stress file for "Explicit upper bounds for Hadwiger's covering problem in dimensions
5 to 15 and 20" (version 3). It tries to break the explicit bounds instead of
confirming them a second time with the same code.

  A. Theorem 3' (general bodies), independent recomputation. Phi_d(gamma, M) is
     evaluated with a separately written binary fixed-point power (scale 2^640,
     outward rounding in both directions) instead of the decimal scale 10^60 of
     verify_high_dim.py. Asserts Phi_hi < B + 1 and Phi_lo >= B, so the stated
     parameters certify B and cannot certify B - 1.
  B. Theorem 2' (centrally symmetric bodies), independent recomputation by another
     route. verify_high_dim.py bounds the shell integral with tangent lines of
     psi = ln h at midpoints and a series bound for sinh(x)/x. Here only the
     concavity of psi (Lemma 4.2) is used, through two elementary facts:
       upper: on [b, b + w], psi lies below the secant of the previous subinterval
              extended to the right, and the logarithmic mean is at most the
              arithmetic mean, so the integral is at most w*(h(b) + h(b)^2/h(a))/2;
       lower: on [a, b], psi lies above its chord, and the logarithmic mean is at
              least the geometric mean, so the integral is at least w*sqrt(h(a)h(b)).
     Rational arithmetic, fixed-point powers rounded outward, integer square roots
     rounded down. Asserts I_hi < B + 2 (the theorem's condition) and I_lo >= B, so
     the stated parameters cannot certify B - 2.
  C. Boundary cases: Theorem 1 at n = 2 and its failure at n = 1; the parity step;
     hypotheses of Theorems 2' and 3' at the stated parameters.
  D. Mutations: the real checkers of verify_high_dim.py must reject corrupted
     witnesses (bound lowered by one step, number of samples halved) and a weakened
     formula (opposite pairs replaced by single sources) must fail.
  E. The -O refusal of both scripts.

What this file does not do: it does not check the proofs (the Lean files do), and
it does not check the comparison values taken from other papers.
Python standard library only.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import contextlib
import io
import subprocess
import sys
import time
from fractions import Fraction
from math import isqrt
from pathlib import Path

import verify_high_dim as main_check  # parameters and the real checkers (it is guarded too)

HERE = Path(__file__).resolve().parent
K = 640                      # binary fixed point: values are integers over 2^K
ONE = 1 << K
MUTATIONS = 0


# ---------------------------------------------------------------------------
# binary fixed-point powers, rounded up or down (written separately from the
# decimal pow_hi / pow_lo of verify_high_dim.py)
# ---------------------------------------------------------------------------

def to_fix(x: Fraction, up: bool) -> int:
    q, r = divmod(x.numerator << K, x.denominator)
    return q + (1 if (up and r) else 0)


def mul_fix(x: int, y: int, up: bool) -> int:
    p = x * y
    return (p + ONE - 1) >> K if up else p >> K


def pow_fix(x: Fraction, e: int, up: bool) -> int:
    """Integer P with P / 2^K >= x^e (up) or <= x^e (down), for 0 <= x <= 1."""
    assert 0 <= x <= 1 and e >= 0
    res, base = ONE, to_fix(x, up)
    while e:
        if e & 1:
            res = mul_fix(res, base, up)
        e >>= 1
        if e:
            base = mul_fix(base, base, up)
    return res


def frac_fix(c: Fraction, p: int, up: bool) -> Fraction:
    """c * (p / 2^K) as an exact Fraction (no rounding needed here)."""
    return c * Fraction(p, ONE)


# ---------------------------------------------------------------------------
# A. Theorem 3'
# ---------------------------------------------------------------------------

def phi_bounds(d: int, g: Fraction, M: int):
    A = (2 / g) ** d * ((1 + g) ** d - (1 - g) ** d)
    q = 1 - ((1 - g) / 2) ** d
    hi = M + frac_fix(A, pow_fix(q, M, True), True)
    lo = M + frac_fix(A, pow_fix(q, M, False), False)
    assert lo <= hi
    return lo, hi


def part_a():
    print("A. Theorem 3': independent binary fixed-point evaluation (scale 2^640)")
    print(f"{'d':>3s} | {'M':>11s} | {'B':>11s} | {'Phi_lo - B':>11s} | {'B + 1 - Phi_hi':>14s}")
    for d, pg, D, M, B in main_check.THEOREM_3_WITNESSES:
        g = Fraction(pg, D)
        assert 0 < g < Fraction(1, 2) and d >= 3
        lo, hi = phi_bounds(d, g, M)
        assert hi < B + 1, f"Theorem 3 bound fails at d={d}"
        assert lo >= B, f"parameters at d={d} would also certify B - 1"
        print(f"{d:3d} | {M:11,d} | {B:11,d} | {float(lo - B):11.4f} | {float(B + 1 - hi):14.4f}")
    print("   [ok] 12 values: Phi_hi < B + 1 and Phi_lo >= B.")


# ---------------------------------------------------------------------------
# B. Theorem 2'
# ---------------------------------------------------------------------------

def h_bounds(n, R, a, g_pow_n, Mp, rho):
    """Fixed-point bounds (integers over 2^K) on h(rho)/gamma^n,
    h(rho) = n rho^(n-1) (1 - 2 u^n)^Mp, u = (R + a - rho)/(2R)."""
    u = (R + a - rho) / (2 * R)
    assert 0 < u < 1
    q = 1 - 2 * u ** n
    assert 0 < q < 1
    c = n * rho ** (n - 1) / g_pow_n
    lo = mul_fix(to_fix(c, False), pow_fix(q, Mp, False), False)
    hi = mul_fix(to_fix(c, True), pow_fix(q, Mp, True), True)
    assert 0 < lo <= hi
    return lo, hi


def shell_bounds(n, g, R, Mp, N):
    a = 1 - g
    top = 1 + g
    rstar = min(top, max(a, R - a))
    g_pow_n = g ** n
    # piece 1, exact up to the power
    p = 2 * (a / R) ** n
    assert 0 < p < 1
    w1 = (rstar ** n - a ** n) / g_pow_n
    p1_lo = frac_fix(w1, pow_fix(1 - p, Mp, False), False)
    p1_hi = frac_fix(w1, pow_fix(1 - p, Mp, True), True)
    # piece 2 on [rstar, top]: N equal subintervals plus one auxiliary point to the left
    assert rstar < top
    w = (top - rstar) / N
    lo_v, hi_v = [], []
    for j in range(-1, N + 1):
        l, h = h_bounds(n, R, a, g_pow_n, Mp, rstar + j * w)
        lo_v.append(l)
        hi_v.append(h)
    up = 0     # sum of h(b) + h(b)^2/h(a), rounded up, over 2^K
    down = 0   # sum of sqrt(h(a) h(b)), rounded down, over 2^K
    for j in range(1, N + 1):          # subinterval [x_j, x_{j+1}] with x_j = rstar + (j-1) w
        hb, hprev = hi_v[j], lo_v[j - 1]
        up += hb + -(-(hb * hb) // hprev)
        down += isqrt(lo_v[j] * lo_v[j + 1])
    up_val = w * Fraction(up, 2 * ONE)
    down_val = w * Fraction(down, ONE)
    return 2 * Mp + p1_lo + down_val, 2 * Mp + p1_hi + up_val


def part_b():
    print("B. Theorem 2': secant/chord bounds from the log-concavity of Lemma 4.2 (another route)")
    print(f"{'n':>3s} | {'N':>5s} | {'B':>11s} | {'I_lo - B':>9s} | {'B + 2 - I_hi':>12s} | {'I_hi - I_lo':>11s}")
    for n, pg, pR, D, Mp, L, B in main_check.THEOREM_2_WITNESSES:
        g, R = Fraction(pg, D), Fraction(pR, D)
        assert 0 < g < Fraction(1, 2) and 1 - g < R <= 2 and R + 1 - g > 1 + g
        assert 2 * ((1 - g) / R) ** n < 1
        N = 2400 if n < 20 else 4000
        lo, hi = shell_bounds(n, g, R, Mp, N)
        assert lo <= hi
        assert hi < B + 2, f"Theorem 2 bound fails at n={n}"
        assert lo >= B, f"parameters at n={n} would also certify B - 2"
        print(f"{n:3d} | {N:5d} | {B:11,d} | {float(lo - B):9.4f} | {float(B + 2 - hi):12.4f} | {float(hi - lo):11.6f}")
    print("   [ok] 8 values: I_hi < B + 2 and I_lo >= B.")


# ---------------------------------------------------------------------------
# C. boundary cases
# ---------------------------------------------------------------------------

def part_c():
    print("C. Boundary cases")
    # Theorem 1: 3^n - 3 is even and at least 2^n (the cube needs 2^n) exactly for n >= 2
    for n in range(2, 40):
        assert (3 ** n - 3) % 2 == 0 and 3 ** n - 3 >= 2 ** n
    assert 3 ** 1 - 3 < 2 ** 1, "n = 1: a segment needs 2 homothets, so the theorem must exclude n = 1"
    # parity step: 3^n - 2 is odd, so an even count below or equal to it is at most 3^n - 3
    for n in range(2, 40):
        assert (3 ** n - 2) % 2 == 1
    # Theorem 1 values quoted in the paper
    assert [3 ** n - 3 for n in (5, 6, 7, 8)] == [240, 726, 2184, 6558]
    # Theorem 2' hypotheses hold strictly at every stated parameter set; B even
    for n, pg, pR, D, Mp, L, B in main_check.THEOREM_2_WITNESSES:
        g, R = Fraction(pg, D), Fraction(pR, D)
        assert n >= 3 and B % 2 == 0 and B > 0
        assert R - (1 - g) > 0 and 2 - R >= 0 and (R + 1 - g) - (1 + g) > 0
    # Theorem 3' hypotheses
    for d, pg, D, M, B in main_check.THEOREM_3_WITNESSES:
        assert d >= 3 and 0 < Fraction(pg, D) < Fraction(1, 2) and B > 0
    print("   [ok] Theorem 1 parity and n = 1 exclusion; hypotheses of Theorems 2' and 3' at all 20 parameter sets.")


# ---------------------------------------------------------------------------
# D. mutations
# ---------------------------------------------------------------------------

def must_fail(label, thunk):
    global MUTATIONS
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            thunk()
    except AssertionError:
        MUTATIONS += 1
        return
    raise AssertionError(f"mutation accepted: {label}")


def run_main_t3(witnesses):
    saved = main_check.THEOREM_3_WITNESSES
    main_check.THEOREM_3_WITNESSES = witnesses
    try:
        main_check.certify_theorem_3()
    finally:
        main_check.THEOREM_3_WITNESSES = saved


def run_main_t2(witnesses):
    saved = main_check.THEOREM_2_WITNESSES
    main_check.THEOREM_2_WITNESSES = witnesses
    try:
        main_check.certify_theorem_2()
    finally:
        main_check.THEOREM_2_WITNESSES = saved


def part_d():
    print("D. Mutations (each must be rejected)")
    before = MUTATIONS
    # the real checker of Theorem 3' with the bound lowered by one, one dimension at a time
    for wit in main_check.THEOREM_3_WITNESSES:
        d, pg, D, M, B = wit
        must_fail(f"Theorem 3 B-1 at d={d}", lambda w=(d, pg, D, M, B - 1): run_main_t3([w]))
    # the real checker of Theorem 2' with the bound lowered by one even step
    for wit in main_check.THEOREM_2_WITNESSES:
        n, pg, pR, D, Mp, L, B = wit
        must_fail(f"Theorem 2 B-2 at n={n}", lambda w=(n, pg, pR, D, Mp, L, B - 2): run_main_t2([w]))
    # number of random sources halved
    d, pg, D, M, B = main_check.THEOREM_3_WITNESSES[0]
    must_fail("Theorem 3 with M halved at d=5", lambda: run_main_t3([(d, pg, D, M // 2, B)]))
    n, pg, pR, D, Mp, L, B = main_check.THEOREM_2_WITNESSES[0]
    must_fail("Theorem 2 with M_p halved at n=9", lambda: run_main_t2([(n, pg, pR, D, Mp // 2, L, B)]))
    # an odd bound must be refused by Theorem 2' (it needs an even B)
    must_fail("Theorem 2 with odd B at n=9", lambda: run_main_t2([(n, pg, pR, D, Mp, L, B + 1)]))

    # weakened formula: single sources instead of opposite pairs (drop the factor 2 in 1 - 2u^n)
    def single_sources():
        g, R = Fraction(pg, D), Fraction(pR, D)
        a = 1 - g
        lo_p = 2 * Mp + frac_fix((((R - a) ** n - a ** n) / g ** n), pow_fix(1 - (a / R) ** n, Mp, False), False)
        assert lo_p < B + 2, "single sources do not reach the bound"
    must_fail("Theorem 2 at n=9 without the opposite-pair factor 2", single_sources)
    print(f"   [ok] {MUTATIONS - before} mutations rejected.")


# ---------------------------------------------------------------------------
# E. -O refusal
# ---------------------------------------------------------------------------

def part_e():
    for script in ("verify_high_dim.py", "stress.py"):
        r = subprocess.run([sys.executable, "-O", str(HERE / script)], capture_output=True, text=True)
        assert r.returncode != 0 and "Verification requires assertions" in r.stderr, script
    print("E. [ok] python -O is refused by verify_high_dim.py and stress.py.")


if __name__ == "__main__":
    t0 = time.perf_counter()
    part_a()
    part_b()
    part_c()
    part_d()
    part_e()
    assert MUTATIONS >= 1
    print(f"stress checks done: {MUTATIONS} mutations rejected ({time.perf_counter() - t0:.1f} s)")
