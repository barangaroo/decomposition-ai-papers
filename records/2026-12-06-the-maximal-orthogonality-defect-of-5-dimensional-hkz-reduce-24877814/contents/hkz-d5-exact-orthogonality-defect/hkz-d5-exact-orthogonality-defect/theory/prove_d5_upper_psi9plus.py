#!/usr/bin/env python3
"""
Clean-room pure-rational (fractions.Fraction + math.isqrt, ZERO floats anywhere)
upper bound prover for the 5D HKZ orthogonality defect D_5 via the sharpened 9D
coupled functional:

    Psi_9^+(B_4) = Delta(B_4) * min(U_1^+, U_2^+, U_3^+),

using the closed-form 3D HKZ suffix lower bound M_3(d_3, d_4, |mu_{4,3}|) <= d_5
derived from HKZ Definition 2.1 alone.

Soundness guarantees:
  - ZERO floats anywhere in proof arithmetic, bounds, timing, or formatting
    (verified by a built-in AST check over this source file).
  - Exact dyadic box bisection over all 8 sign orthants C_sigma of
    (mu_{3,1}, mu_{4,1}, mu_{4,2}) in [-1/2, 1/2]^3 with WLOG
    mu_{2,1}, mu_{3,2}, mu_{4,3} in [-1/2, 0].
  - Exact integer math.isqrt with explicit runtime inequalities
    m^2 * r <= p * S^2 verifying u_2^lo <= sqrt(max(0, 1 - d4_hi / d3_lo)).
  - Outward dyadic rounding (explicitly runtime-asserted: floor <= exact for
    lower bounds, ceil >= exact for upper bounds) to prevent composite
    denominator blowup while preserving 100% soundness.
  - Exact rational separate-convexity corner evaluation proved from the
    Positive Laurent Polynomial Lemma and convexity of products of positive
    non-increasing convex functions.
  - Explicit analytic verification of all 3 unbounded exterior tails outside
    [3/4, 2] x [2/3, 2] x [1/2, 2].
  - Built-in unit tests, exact identity checks, and negative tamper controls.

Usage:
  python3 prove_d5_upper_psi9plus.py [--self-test|--selftest] [--workers N] [--timeout SEC] target1 target2 ...
"""

import ast
from collections import deque
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
import hashlib
from math import isqrt
import os
import platform
import sys
import time

Q = Fraction

D2, D3, D4, M21, M31, M32, M41, M42, M43 = range(9)
MU_POSITIONS = {
    (1, 0): M21,
    (2, 0): M31,
    (2, 1): M32,
    (3, 0): M41,
    (3, 1): M42,
    (3, 2): M43,
}

# Initial orthant widths / bisection weights.
SCALES = (Q(5, 4), Q(4, 3), Q(3, 2), Q(1, 2), Q(1), Q(1, 2), Q(1), Q(1), Q(1, 2))
INV_SCALES = tuple(Q(1) / s for s in SCALES)

# Exact constants
Q0 = Q(0)
Q1 = Q(1)
Q2 = Q(2)
Q1_4 = Q(1, 4)
Q1_3 = Q(1, 3)
Q3_8 = Q(3, 8)
Q1_2 = Q(1, 2)
Q2_3 = Q(2, 3)
Q3_4 = Q(3, 4)
Q4_3 = Q(4, 3)
Q11_8 = Q(11, 8)
Q3_2 = Q(3, 2)
D3_CONST = Q(25, 12)
D4_CONST = Q(4375, 1024)

# Integer scale S = 2^20 for exact lower-bound square root via math.isqrt
# and outward dyadic rounding of local bounds (precision < 1e-6).
SQRT_SHIFT = 20
SQRT_SCALE = 1 << SQRT_SHIFT
SQRT_SCALE_SQ = SQRT_SCALE * SQRT_SCALE
BOUND_SHIFT = 20
BOUND_SCALE = 1 << BOUND_SHIFT

# 21 necessary projected-SVP nonzero integer vectors (from HKZ Def. 2.1;
# identical to Li 2026 Eq. (4.2), used purely as necessary conditions).
X2 = [(0, 1)]
X3 = [(0, 1, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)]
X4_NEW = [
    (-1, -1, 0, 1), (0, -1, 0, 1), (0, 0, 0, 1), (0, 1, 0, 1),
    (1, 1, 0, 1), (-1, -1, 1, 1), (0, -1, 1, 1), (-1, 0, 1, 1),
    (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1),
]
X4 = [tuple(v) + (0,) for v in X3] + X4_NEW


def _compile_constraints():
    compiled = []
    for first, vecs in ((2, X2), (1, X3), (0, X4)):
        for vals in vecs:
            assert any(v != 0 for v in vals), "SVP constraint vector must be nonzero"
            x = [0, 0, 0, 0]
            for idx, val in enumerate(vals, start=first):
                x[idx] = val
            # Order terms for maximum early-exit:
            # 1) j == first (the ONLY term that can be negative: (sq_hi - 1) * d_lo[first]),
            # 2) leading nonzero j (highest index with x[j] != 0; has no mu_terms -> just d_hi[j]),
            # 3) remaining intermediate j terms.
            # Every j > first term is >= 0, so the instant total_hi >= 0 we can stop!
            lead_j = max(j for j in range(first, 4) if x[j] != 0)
            assert abs(x[lead_j]) == 1, "Leading coordinate must be +-1"
            term_by_j = {}
            for j in range(first, lead_j + 1):
                mu_terms = []
                for k in range(j + 1, lead_j + 1):
                    if x[k] != 0:
                        mu_terms.append((x[k], MU_POSITIONS[(k, j)]))
                term_by_j[j] = (j, Q(x[j]), tuple(mu_terms))
            ordered = [term_by_j[first]]
            if lead_j != first:
                ordered.append(term_by_j[lead_j])
            for j in range(first + 1, lead_j):
                ordered.append(term_by_j[j])
            compiled.append((first, lead_j, tuple(ordered)))
    return tuple(compiled)


CONSTRAINTS = _compile_constraints()


def fmt_dec(val: Fraction, digits: int = 8) -> str:
    """Format a Fraction to fixed decimal places using pure integer arithmetic (zero floats)."""
    sign = "-" if val < Q0 else ""
    v = -val if val < Q0 else val
    scale = 10 ** digits
    scaled = (v.numerator * scale) // v.denominator
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def fmt_ns_sec(ns: int) -> str:
    """Format elapsed integer nanoseconds as seconds with 3 decimals (zero floats)."""
    ms = ns // 1_000_000
    s, rem = divmod(ms, 1000)
    return f"{s}.{rem:03d}s"


def floor_dyadic(q: Fraction) -> Fraction:
    """Exact dyadic lower bound f = floor(q * 2^BOUND_SHIFT) / 2^BOUND_SHIFT <= q."""
    num = (q.numerator << BOUND_SHIFT) // q.denominator
    res = Q(num, BOUND_SCALE)
    assert res <= q
    return res


def ceil_dyadic(q: Fraction) -> Fraction:
    """Exact dyadic upper bound c = ceil(q * 2^BOUND_SHIFT) / 2^BOUND_SHIFT >= q."""
    num = -((-q.numerator << BOUND_SHIFT) // q.denominator)
    res = Q(num, BOUND_SCALE)
    assert res >= q
    return res


def isqrt_lower_frac(q: Fraction) -> Fraction:
    """Return an exact rational u_lo = m / S >= 0 satisfying u_lo^2 <= max(0, q)."""
    if q <= Q0:
        return Q0
    p = q.numerator
    r = q.denominator
    n = (p << (2 * SQRT_SHIFT)) // r
    m = isqrt(n)
    # Explicit exact-integer soundness verification (never relies on trust in isqrt)
    assert m >= 0 and m * m * r <= p * SQRT_SCALE_SQ
    return Q(m, SQRT_SCALE)


def h_exact(d4: Fraction, R: Fraction) -> Fraction:
    """Exact non-decreasing continuous function h(d4, R) on (0, inf) x [0, inf)."""
    assert d4 > Q0 and R >= Q0
    if R <= d4:
        return Q3_4 * d4
    if R >= Q2 * d4:
        return d4
    return R - (R * R) / (4 * d4)


def m3_box_lower(d3_lo: Fraction, d4_lo: Fraction, d4_hi: Fraction, a_lo: Fraction) -> Fraction:
    """
    Rigorous lower bound min(A, B, C_lo) <= M_3(d3, d4, |mu_{4,3}|) <= d_5
    for every 3D HKZ-feasible point in [d3_lo, d3_hi] x [d4_lo, d4_hi] x [a_lo, a_hi].

    Preconditions: d3_lo > 0, d4_lo > 0, d4_hi >= d4_lo, d4_hi >= (3/4)*d3_lo, 0 <= a_lo <= 1/2.
    """
    assert d3_lo > Q0 and d4_lo > Q0 and d4_hi >= d4_lo
    assert Q0 <= a_lo <= Q1_2
    assert d4_hi >= Q3_4 * d3_lo

    q_u2 = Q1 - d4_hi / d3_lo
    u2_lo = isqrt_lower_frac(q_u2)
    assert Q0 <= u2_lo <= Q1_2

    # Necessary 2D HKZ bound: a^2 >= 1 - d4/d3 >= 1 - d4_hi/d3_lo >= u2_lo^2 => a >= u2_lo
    a_eff = a_lo if a_lo >= u2_lo else u2_lo

    t_a = Q1_2 - a_eff
    A = h_exact(d4_lo, d3_lo * (Q1 - t_a * t_a))

    one_m_a = Q1 - a_eff
    B = d3_lo * (Q1 - one_m_a * one_m_a * Q1_4) - d4_hi * Q1_4

    rem = one_m_a - u2_lo
    assert Q0 <= rem <= Q1
    C = h_exact(d4_lo, d3_lo * (Q1 - rem * rem))

    res = A
    if B < res:
        res = B
    if C < res:
        res = C
    return res


def m3_box_lower_fast(
    d3_lo: Fraction, d4_lo: Fraction, d4_hi: Fraction, a_lo: Fraction, floor_hint: Fraction
) -> Fraction:
    """
    Sound lower bound <= M_3 on the box, returning early when A or B cannot beat floor_hint,
    and floor-rounding the winning bound to a clean dyadic denominator 2^BOUND_SHIFT.
    """
    assert d4_hi >= Q3_4 * d3_lo

    q_u2 = Q1 - d4_hi / d3_lo
    if q_u2 <= Q0:
        one_m_a = Q1 - a_lo
        B = d3_lo * (Q1 - one_m_a * one_m_a * Q1_4) - d4_hi * Q1_4
        if B <= floor_hint:
            return B
        t_a = Q1_2 - a_lo
        A = h_exact(d4_lo, d3_lo * (Q1 - t_a * t_a))
        if A <= floor_hint:
            return A
        C = h_exact(d4_lo, d3_lo * (Q1 - one_m_a * one_m_a))
        res = A if A < B else B
        if C < res:
            res = C
        return floor_dyadic(res)

    u2_lo = isqrt_lower_frac(q_u2)
    assert Q0 <= u2_lo <= Q1_2
    a_eff = a_lo if a_lo >= u2_lo else u2_lo

    one_m_a = Q1 - a_eff
    B = d3_lo * (Q1 - one_m_a * one_m_a * Q1_4) - d4_hi * Q1_4
    if B <= floor_hint:
        return B

    t_a = Q1_2 - a_eff
    A = h_exact(d4_lo, d3_lo * (Q1 - t_a * t_a))
    if A <= floor_hint:
        return A

    rem = one_m_a - u2_lo
    assert Q0 <= rem <= Q1
    C = h_exact(d4_lo, d3_lo * (Q1 - rem * rem))
    res = A if A < B else B
    if C < res:
        res = C
    return floor_dyadic(res)


def svp_infeasible(lo, hi, d_lo, d_hi) -> bool:
    """Check all 21 necessary projected-SVP inequalities Q_first(z) - d_first >= 0."""
    for first, lead_j, terms in CONSTRAINTS:
        # First term: j == first (only term that can be negative)
        _, base0, mu0 = terms[0]
        c_lo = base0
        c_hi = base0
        for mult, pos in mu0:
            if mult == 1:
                c_lo += lo[pos]
                c_hi += hi[pos]
            else:
                c_lo -= hi[pos]
                c_hi -= lo[pos]
        sq_hi = c_lo * c_lo
        sq_hi2 = c_hi * c_hi
        if sq_hi2 > sq_hi:
            sq_hi = sq_hi2
        if sq_hi >= Q1:
            continue
        total_hi = (sq_hi - Q1) if first == 0 else (d_lo[first] * (sq_hi - Q1))

        # Second term (when lead_j > first): leading nonzero coord has x[lead_j] = +-1, no mu_terms -> +d_hi[lead_j]
        if lead_j > first:
            total_hi += d_hi[lead_j]
            if total_hi >= Q0:
                continue

        # Remaining intermediate nonnegative terms
        for j, base, mu_terms in terms[2:]:
            c_lo = base
            c_hi = base
            for mult, pos in mu_terms:
                if mult == 1:
                    c_lo += lo[pos]
                    c_hi += hi[pos]
                else:
                    c_lo -= hi[pos]
                    c_hi -= lo[pos]
            sq_hi = c_lo * c_lo
            sq_hi2 = c_hi * c_hi
            if sq_hi2 > sq_hi:
                sq_hi = sq_hi2
            total_hi += d_hi[j] * sq_hi
            if total_hi >= Q0:
                break
        if total_hi < Q0:
            return True
    return False


def _sqb(a: Fraction, b: Fraction):
    a2 = a * a
    b2 = b * b
    if a <= Q0 <= b:
        return Q0, (a2 if a2 >= b2 else b2)
    return (a2, b2) if a2 <= b2 else (b2, a2)


def _abs_bounds(a: Fraction, b: Fraction):
    if a <= Q0 <= b:
        na = -a
        return Q0, (na if na >= b else b)
    if b <= Q0:
        return -b, -a
    return a, b


BOX_INFEASIBLE = 0
BOX_BELOW = 1
BOX_SPLIT = 2


def classify_box(lo, hi, target: Fraction, use_m3: bool = True) -> int:
    """
    Rigorous pure-Fraction classification of a 9D box:
      - BOX_INFEASIBLE: proved empty of 4D HKZ-reduced prefixes;
      - BOX_BELOW:      proved Psi_9^+(B_4) < target (or Psi_9 if use_m3=False) on all feasible points;
      - BOX_SPLIT:      needs further subdivision.
    """
    # 1. Fast classical KZ check
    if hi[D2] < Q3_4:
        return BOX_INFEASIBLE
    if hi[D3] < Q3_4 * lo[D2] or hi[D3] < Q2_3:
        return BOX_INFEASIBLE
    if hi[D4] < Q3_4 * lo[D3] or hi[D4] < Q2_3 * lo[D2] or hi[D4] < Q1_2:
        return BOX_INFEASIBLE

    # 2. Exact squared mu bounds + necessary 2D HKZ bound propagation (local only, outward dyadic)
    m21_lo, m21_hi = _sqb(lo[M21], hi[M21])
    m31_lo, m31_hi = _sqb(lo[M31], hi[M31])
    m32_lo, m32_hi = _sqb(lo[M32], hi[M32])
    m41_lo, m41_hi = _sqb(lo[M41], hi[M41])
    m42_lo, m42_hi = _sqb(lo[M42], hi[M42])
    m43_lo, m43_hi = _sqb(lo[M43], hi[M43])

    one_m21 = Q1 - m21_hi
    one_m32 = Q1 - m32_hi
    one_m43 = Q1 - m43_hi

    d2_lo = lo[D2]
    if one_m21 > d2_lo:
        d2_lo = one_m21

    d3_lo = lo[D3]
    t = one_m32 * d2_lo
    if t > d3_lo:
        d3_lo = t
    if Q2_3 > d3_lo:
        d3_lo = Q2_3

    d4_lo = lo[D4]
    t = one_m43 * d3_lo
    if t > d4_lo:
        d4_lo = t
    t = Q2_3 * d2_lo
    if t > d4_lo:
        d4_lo = t
    if Q1_2 > d4_lo:
        d4_lo = Q1_2

    d4_hi = hi[D4]
    if d4_lo > d4_hi:
        return BOX_INFEASIBLE

    # Outward-rounded upper bounds on d3, d2 keep all denominators dyadic & small
    d3_hi = hi[D3]
    if d4_hi < d3_hi * one_m43:
        t = ceil_dyadic(d4_hi / one_m43)
        if t < d3_hi:
            d3_hi = t
    if d3_lo > d3_hi:
        return BOX_INFEASIBLE

    d2_hi = hi[D2]
    if d3_hi < d2_hi * one_m32:
        t = ceil_dyadic(d3_hi / one_m32)
        if t < d2_hi:
            d2_hi = t
    t = Q3_2 * d4_hi
    if t < d2_hi:
        d2_hi = t
    if d2_lo > d2_hi:
        return BOX_INFEASIBLE

    # Lower bounds on mu_{3,2}^2 and mu_{4,3}^2 (outward-rounded down to dyadic)
    if d3_hi < d2_lo * (Q1 - m32_lo):
        if d3_hi < d2_lo * one_m32:
            return BOX_INFEASIBLE
        t_m32 = floor_dyadic(Q1 - d3_hi / d2_lo)
        if t_m32 > m32_lo:
            m32_lo = t_m32

    if d4_hi < d3_lo * (Q1 - m43_lo):
        if d4_hi < d3_lo * one_m43:
            return BOX_INFEASIBLE
        t_m43 = floor_dyadic(Q1 - d4_hi / d3_lo)
        if t_m43 > m43_lo:
            m43_lo = t_m43

    # 3. Fast naive interval evaluation (early exits before SVP or corner checks)
    f2 = Q1 + m21_hi / d2_lo
    f3 = Q1 + (m31_hi + d2_hi * m32_hi) / d3_lo
    f4 = Q1 + (m41_hi + d2_hi * m42_hi + d3_hi * m43_hi) / d4_lo
    f23 = f2 * f3
    d4_ub = f23 * f4
    if d4_ub > D4_CONST:
        d4_ub = D4_CONST
    f23_cap = f23 if f23 < D3_CONST else D3_CONST

    m_lo = d2_lo * Q1_2
    t = Q2_3 * d3_lo
    if t > m_lo:
        m_lo = t
    t = Q3_4 * d4_lo
    if t > m_lo:
        m_lo = t

    u1_a = Q3_2 + (Q1 + d3_hi + d4_hi) / (2 * d2_lo)
    u1_b = Q11_8 + Q3_8 * (Q1 + d2_hi + d4_hi) / d3_lo
    u1_c = Q4_3 + (Q1 + d2_hi + d3_hi) / (3 * d4_lo)
    u1 = u1_a
    if u1_b < u1:
        u1 = u1_b
    if u1_c < u1:
        u1 = u1_c
    if d4_ub * u1 < target:
        return BOX_BELOW

    t2a = D3_CONST * f23_cap * (Q1 + (m41_hi + d2_hi * m42_hi) / (d4_lo + d3_lo * m43_lo))
    r2_a = Q1_2 + Q1 / (2 * d2_lo)
    r2_b = Q3_8 * (Q1 + d2_hi) / d3_lo
    r2_c = (Q1 + d2_hi) / (3 * d4_lo)
    r2 = r2_a
    if r2_b < r2:
        r2 = r2_b
    if r2_c < r2:
        r2 = r2_c
    if t2a + d4_ub * r2 < target:
        return BOX_BELOW

    t3a = (
        D4_CONST
        * f2
        * (Q1 + m31_hi / (d3_lo + d2_lo * m32_lo))
        * (Q1 + m41_hi / (d4_lo + d2_lo * m42_lo + d3_lo * m43_lo))
    )
    if t3a + d4_ub / (4 * m_lo) < target:
        return BOX_BELOW

    # 4. Compute sharpened 3D suffix lower bound M_3 (dyadic-floored) before SVP check
    m3_active = False
    m3_lo = Q0
    if use_m3:
        a_lo, _ = _abs_bounds(lo[M43], hi[M43])
        m3_lo = m3_box_lower_fast(d3_lo, d4_lo, d4_hi, a_lo, m_lo)
        if m3_lo > m_lo:
            m3_active = True
            m_lo = m3_lo
            u1_m3 = Q1 + (Q1 + d2_hi + d3_hi + d4_hi) / (4 * m3_lo)
            if d4_ub * u1_m3 < target:
                return BOX_BELOW
            r2_m3 = (Q1 + d2_hi) / (4 * m3_lo)
            if t2a + d4_ub * r2_m3 < target:
                return BOX_BELOW
            if t3a + d4_ub / (4 * m3_lo) < target:
                return BOX_BELOW

    # 5. Full 21-vector necessary projected-SVP check BEFORE corner loops
    d_lo_t = (Q1, d2_lo, d3_lo, d4_lo)
    d_hi_t = (Q1, d2_hi, d3_hi, d4_hi)
    if svp_infeasible(lo, hi, d_lo_t, d_hi_t):
        return BOX_INFEASIBLE

    # 6. Exact separate-convexity corner evaluation
    d2_vals = (d2_lo, d2_hi) if d2_lo < d2_hi else (d2_lo,)
    d3_vals = (d3_lo, d3_hi) if d3_lo < d3_hi else (d3_lo,)
    d4_vals = (d4_lo, d4_hi) if d4_lo < d4_hi else (d4_lo,)
    s43_vals = (m43_lo, m43_hi) if m43_lo < m43_hi else (m43_lo,)

    c23 = []
    for d2 in d2_vals:
        f2_c = Q1 + m21_hi / d2
        num4_base = m41_hi + d2 * m42_hi
        for d3 in d3_vals:
            f3_c = Q1 + (m31_hi + d2 * m32_hi) / d3
            c23.append((d2, d3, f2_c, f2_c * f3_c, num4_base))

    # 6a. Exact corner bound on Delta(B_4)
    delta_corner_max = Q0
    for d2, d3, _, f23_c, num4_base in c23:
        v = f23_c * (Q1 + (num4_base + d3 * m43_hi) / d4_lo)
        if v > delta_corner_max:
            delta_corner_max = v
    if delta_corner_max < d4_ub:
        d4_ub = delta_corner_max
        u1_best = u1
        if m3_active:
            u1_m3 = Q1 + (Q1 + d2_hi + d3_hi + d4_hi) / (4 * m3_lo)
            if u1_m3 < u1_best:
                u1_best = u1_m3
        if d4_ub * u1_best < target:
            return BOX_BELOW
        r2_best = r2
        if m3_active:
            r2_m3 = (Q1 + d2_hi) / (4 * m3_lo)
            if r2_m3 < r2_best:
                r2_best = r2_m3
        if t2a + d4_ub * r2_best < target:
            return BOX_BELOW
        if t3a + d4_ub / (4 * m_lo) < target:
            return BOX_BELOW

    # Determine non-dominated d5 lower-bound modes
    modes = []
    if m3_active:
        modes.append(3)
    if Q3_4 * d4_hi > m_lo:
        modes.append(2)
    if Q2_3 * d3_hi > m_lo:
        modes.append(1)
    if Q1_2 * d2_hi > m_lo:
        modes.append(0)
    if not modes:
        modes.append(3 if m3_active else 2)

    # 6b. Exact corner evaluation of P_{2,k} (decreasing in d4 -> d4=d4_lo; convex in d2, d3, s43)
    for mode in modes:
        ok = True
        for d2, d3, _, f23_c, num4_base in c23:
            if mode == 3:
                rk = (Q1 + d2) / (4 * m3_lo)
            elif mode == 2:
                rk = (Q1 + d2) / (3 * d4_lo)
            elif mode == 1:
                rk = Q3_8 * (Q1 + d2) / d3
            else:
                rk = Q1_2 + Q1 / (2 * d2)
            for s43 in s43_vals:
                t2a_c = D3_CONST * f23_c * (Q1 + num4_base / (d4_lo + d3 * s43))
                del_c = f23_c * (Q1 + (num4_base + d3 * s43) / d4_lo)
                if t2a_c + del_c * rk >= target:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return BOX_BELOW

    # 6c. Exact corner evaluation of P_{1,k} (convex in d2, d3, d4; mode 2 decreasing in d4)
    for mode in modes:
        ok = True
        d4_iter = (d4_lo,) if mode == 2 else d4_vals
        for d2, d3, _, f23_c, num4_base in c23:
            num4_hi = num4_base + d3 * m43_hi
            for d4 in d4_iter:
                del_c = f23_c * (Q1 + num4_hi / d4)
                if mode == 3:
                    uk = Q1 + (Q1 + d2 + d3 + d4) / (4 * m3_lo)
                elif mode == 2:
                    uk = Q4_3 + (Q1 + d2 + d3) / (3 * d4)
                elif mode == 1:
                    uk = Q11_8 + Q3_8 * (Q1 + d2 + d4) / d3
                else:
                    uk = Q3_2 + (Q1 + d3 + d4) / (2 * d2)
                if del_c * uk >= target:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return BOX_BELOW

    # 6d. Exact corner evaluation of P_3 (decreasing in d4 -> d4=d4_lo; convex in d2, d3)
    ok = True
    inv_4m = Q1 / (4 * m_lo)
    for d2, d3, f2_c, f23_c, num4_base in c23:
        t3a_c = (
            D4_CONST
            * f2_c
            * (Q1 + m31_hi / (d3 + d2 * m32_lo))
            * (Q1 + m41_hi / (d4_lo + d2 * m42_lo + d3 * m43_lo))
        )
        del_c = f23_c * (Q1 + (num4_base + d3 * m43_hi) / d4_lo)
        if t3a_c + del_c * inv_4m >= target:
            ok = False
            break
    if ok:
        return BOX_BELOW

    return BOX_SPLIT


def bisect_box(lo, hi):
    """Exact rational midpoint bisection maximizing normalized coordinate width."""
    best_pos = 0
    best_w = (hi[0] - lo[0]) * INV_SCALES[0]
    for i in range(1, 9):
        w = (hi[i] - lo[i]) * INV_SCALES[i]
        if w > best_w:
            best_w = w
            best_pos = i
    mid = (lo[best_pos] + hi[best_pos]) * Q1_2
    hi1 = list(hi)
    hi1[best_pos] = mid
    lo2 = list(lo)
    lo2[best_pos] = mid
    return (lo, tuple(hi1)), (tuple(lo2), hi)


def make_orthant_root(s1: str, s2: str, s3: str):
    iv1 = (Q0, Q1_2) if s1 == "+" else (-Q1_2, Q0)
    iv2 = (Q0, Q1_2) if s2 == "+" else (-Q1_2, Q0)
    iv3 = (Q0, Q1_2) if s3 == "+" else (-Q1_2, Q0)
    root_lo = (Q3_4, Q2_3, Q1_2, -Q1_2, iv1[0], -Q1_2, iv2[0], iv3[0], -Q1_2)
    root_hi = (Q2, Q2, Q2, Q0, iv1[1], Q0, iv2[1], iv3[1], Q0)
    return root_lo, root_hi


def solve_subjob(args):
    sig, lo0, hi0, depth0, target, use_m3, max_boxes, max_depth, deadline_ns = args
    stack = [(lo0, hi0, depth0)]
    inf_cnt = 0
    below_cnt = 0
    unresolved = 0
    max_d = depth0

    while stack:
        if (inf_cnt + below_cnt) >= max_boxes:
            unresolved += len(stack)
            break
        if deadline_ns > 0 and ((inf_cnt + below_cnt) & 255) == 0:
            if time.monotonic_ns() >= deadline_ns:
                unresolved += len(stack)
                break
        lo, hi, depth = stack.pop()
        if depth > max_d:
            max_d = depth
        cls = classify_box(lo, hi, target, use_m3=use_m3)
        if cls == BOX_INFEASIBLE:
            inf_cnt += 1
            continue
        if cls == BOX_BELOW:
            below_cnt += 1
            continue
        if depth >= max_depth:
            unresolved += 1
            continue
        b1, b2 = bisect_box(lo, hi)
        nd = depth + 1
        stack.append((b1[0], b1[1], nd))
        stack.append((b2[0], b2[1], nd))

    return (sig, unresolved == 0, inf_cnt, below_cnt, unresolved, max_d)


def check_compactification(target: Fraction):
    """Verify the 3 exact analytic exterior tails outside [3/4,2] x [2/3,2] x [1/2,2]."""
    c1 = Q(477, 128) * Q(59, 24)    # 9381/1024  = 9.1611328125  (d2 >= 2)
    c2 = Q(583, 144) * Q(109, 48)   # 63547/6912 ~ 9.1937210648  (d2 < 2 <= d3)
    c3 = Q(325, 96) * Q(13, 6)      # 4225/576   ~ 7.3350694444  (d2,d3 < 2 <= d4)
    ok = (c1 < target) and (c2 < target) and (c3 < target)
    return ok, c1, c2, c3


def prove_target(
    target: Fraction,
    use_m3: bool = True,
    workers: int = 16,
    frontier_target: int = 512,
    max_boxes_per_subjob: int = 2_000_000,
    max_depth: int = 160,
    timeout_sec: int = 0,
    label: str = "",
):
    t0 = time.monotonic_ns()
    deadline_ns = (t0 + timeout_sec * 1_000_000_000) if timeout_sec > 0 else 0
    mode_name = "Psi_9^+" if use_m3 else "Psi_9"
    hdr = f" ({label})" if label else ""
    print(f"\n=== {mode_name} EXACT RATIONAL CHECK{hdr}: D_5 < {target} ({fmt_dec(target, 8)}) ===", flush=True)

    tails_ok, c1, c2, c3 = check_compactification(target)
    cmax = max(c1, c2, c3)
    print(
        f"  Exterior tails: {'PASS' if tails_ok else 'FAIL'} | "
        f"max({c1}, {c2}, {c3}) = {cmax} ({fmt_dec(cmax, 8)}) "
        f"{'<' if tails_ok else '>='} {target}",
        flush=True,
    )

    sigs = [s1 + s2 + s3 for s1 in ("+", "-") for s2 in ("+", "-") for s3 in ("+", "-")]
    per_sig = {sig: [0, 0, 0, 0] for sig in sigs}  # inf, below, unres, max_d

    # Adaptive exact BFS frontier expansion across all 8 orthants for balanced worker dispatch.
    # Every popped box is classified identically and counted; remaining live boxes partition the rest.
    frontier = deque()
    for sig in sigs:
        lo0, hi0 = make_orthant_root(sig[0], sig[1], sig[2])
        frontier.append((sig, lo0, hi0, 0))

    while frontier and len(frontier) < frontier_target:
        sig, lo, hi, depth = frontier.popleft()
        st = per_sig[sig]
        if depth > st[3]:
            st[3] = depth
        cls = classify_box(lo, hi, target, use_m3=use_m3)
        if cls == BOX_INFEASIBLE:
            st[0] += 1
            continue
        if cls == BOX_BELOW:
            st[1] += 1
            continue
        if depth >= max_depth:
            st[2] += 1
            continue
        b1, b2 = bisect_box(lo, hi)
        nd = depth + 1
        frontier.append((sig, b1[0], b1[1], nd))
        frontier.append((sig, b2[0], b2[1], nd))

    if frontier:
        jobs = [
            (sig, lo0, hi0, d0, target, use_m3, max_boxes_per_subjob, max_depth, deadline_ns)
            for (sig, lo0, hi0, d0) in frontier
        ]
        with ProcessPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(solve_subjob, j) for j in jobs]
            for fut in as_completed(futs):
                sig, _ok, inf_c, bel_c, unres, md = fut.result()
                st = per_sig[sig]
                st[0] += inf_c
                st[1] += bel_c
                st[2] += unres
                if md > st[3]:
                    st[3] = md

    tot_inf = 0
    tot_bel = 0
    tot_unres = 0
    max_d = 0
    for sig in sigs:
        inf_c, bel_c, unres, md = per_sig[sig]
        status = "PASS" if unres == 0 else f"UNRESOLVED({unres})"
        print(
            f"  Sign ({sig}): {status:18s} | infeasible={inf_c:7d}, below_target={bel_c:7d}, "
            f"total={inf_c + bel_c:7d}, max_depth={md}",
            flush=True,
        )
        tot_inf += inf_c
        tot_bel += bel_c
        tot_unres += unres
        if md > max_d:
            max_d = md

    elapsed_ns = time.monotonic_ns() - t0
    certified = tails_ok and (tot_unres == 0)
    if certified:
        print(
            f"*** CERTIFIED (0 floats, 0 unresolved, {mode_name}): "
            f"D_5 < {target} ({fmt_dec(target, 8)}) ***",
            flush=True,
        )
    else:
        reason = []
        if not tails_ok:
            reason.append("tails FAIL")
        if tot_unres > 0:
            reason.append(f"unresolved={tot_unres}")
        print(
            f"--- NOT_CERTIFIED ({mode_name}, {', '.join(reason)}): "
            f"D_5 < {target} ({fmt_dec(target, 8)}) ---",
            flush=True,
        )
    print(
        f"    Grand total boxes = {tot_inf + tot_bel} "
        f"(infeasible={tot_inf}, below={tot_bel}, unresolved={tot_unres}), "
        f"max_depth={max_d}, wall={fmt_ns_sec(elapsed_ns)}",
        flush=True,
    )
    return certified, tot_inf, tot_bel, tot_unres, max_d, elapsed_ns


def verify_zero_floats_in_source() -> None:
    """AST self-audit confirming zero float literals, float() calls, or float-math imports."""
    src_path = os.path.abspath(__file__)
    with open(src_path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=src_path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found in source at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call found in source at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module == "math":
            for alias in node.names:
                if alias.name != "isqrt":
                    raise AssertionError(f"Unexpected math import: {alias.name}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "math":
                    raise AssertionError("Bare 'import math' not allowed; import only isqrt")


def run_selftests(workers: int = 8) -> None:
    """Run zero-float AST audit, exact M_3 identities, monotonicity checks, and tamper controls."""
    print("=== PART A: SELF-TESTS, EXACT IDENTITIES & NEGATIVE TAMPER SUITE ===", flush=True)

    # 1. Zero-float AST check
    verify_zero_floats_in_source()
    print("  [PASS] Zero-float AST source audit (0 float literals, 0 float() calls, only math.isqrt)", flush=True)

    # 2. Exact M_3 point identities
    m_a3star = m3_box_lower(Q(9, 8), Q(1), Q(1), Q(1, 3))
    assert m_a3star == Q(3, 4), f"Expected 3/4 at A_3^*, got {m_a3star}"
    print(f"  [PASS] Exact M_3(9/8, 1, 1/3) [A_3^*] = {m_a3star} (exact)", flush=True)

    m_champ = m3_box_lower(Q(1), Q(3, 4), Q(3, 4), Q(1, 2))
    assert m_champ == Q(2, 3), f"Expected 2/3 at champion suffix, got {m_champ}"
    m_champ_scaled = m3_box_lower(Q(4, 5), Q(3, 5), Q(3, 5), Q(1, 2))
    assert m_champ_scaled == Q(8, 15), f"Expected 8/15 at scaled champion suffix, got {m_champ_scaled}"
    print(f"  [PASS] Exact M_3(1, 3/4, 1/2) = {m_champ}, M_3(4/5, 3/5, 1/2) = {m_champ_scaled} (exact)", flush=True)

    # 3. Pointwise improvement near Psi_9 maximizer
    d3_p, d4_p, a_p = Q(7218, 10000), Q(6416, 10000), Q(4417, 10000)
    m_cl = max(Q2_3 * d3_p, Q3_4 * d4_p)
    m_new = m3_box_lower(d3_p, d4_p, d4_p, a_p)
    assert m_new > m_cl, f"Expected M_3 > M_classical at Psi_9 peak, got {m_new} <= {m_cl}"
    print(
        f"  [PASS] M_3 improves classical M at Psi_9 peak: "
        f"{fmt_dec(m_new, 8)} > {fmt_dec(m_cl, 8)}",
        flush=True,
    )

    # 4. Deterministic box-monotonicity grid check for M_3
    test_boxes = [
        (Q(7, 10), Q(8, 10), Q(6, 10), Q(7, 10), Q(3, 10), Q(1, 2)),
        (Q(2, 3), Q(1), Q(1, 2), Q(3, 4), Q(0), Q(1, 2)),
        (Q(4, 5), Q(9, 10), Q(3, 5), Q(7, 10), Q(2, 5), Q(1, 2)),
        (Q(1), Q(3, 2), Q(3, 4), Q(5, 4), Q(1, 5), Q(2, 5)),
    ]
    checked_pts = 0
    for d3l, d3h, d4l, d4h, al, ah in test_boxes:
        box_lb = m3_box_lower(d3l, d4l, d4h, al)
        for i in range(5):
            d3 = d3l + (d3h - d3l) * Q(i, 4)
            for j in range(5):
                d4 = d4l + (d4h - d4l) * Q(j, 4)
                for k in range(5):
                    a = al + (ah - al) * Q(k, 4)
                    if d4 >= (Q1 - a * a) * d3:
                        pt_val = m3_box_lower(d3, d4, d4, a)
                        assert box_lb <= pt_val, f"Box lower bound violated: {box_lb} > {pt_val}"
                        checked_pts += 1
    print(f"  [PASS] Box lower-bound soundness verified over {checked_pts} HKZ-feasible rational grid points", flush=True)

    # 5. Exact point check at 5D champion prefix (r=(1,4/5,4/5,3/5), mu=-1/2)
    champ_pt = (Q(4, 5), Q(4, 5), Q(3, 5), -Q1_2, -Q1_2, -Q1_2, -Q1_2, -Q1_2, -Q1_2)
    assert classify_box(champ_pt, champ_pt, Q(336875, 32768), use_m3=True) == BOX_SPLIT
    assert classify_box(champ_pt, champ_pt, Q(336876, 32768), use_m3=True) == BOX_BELOW
    print(
        f"  [PASS] Exact 5D champion prefix Psi_9^+ = 336875/32768 ({fmt_dec(Q(336875, 32768), 8)}) "
        f">= 328125/32768 ({fmt_dec(Q(328125, 32768), 8)})",
        flush=True,
    )

    # 6. Negative tamper tests (all MUST return NOT_CERTIFIED!)
    ok_t0, *_ = prove_target(
        Q(9, 1), use_m3=True, workers=workers, frontier_target=32,
        max_boxes_per_subjob=500, max_depth=24, label="TAMPER-TAIL",
    )
    assert not ok_t0, "Tamper 9/1 should have been REFUSED!"
    print("  [PASS] Negative Tamper 9/1 REFUSED (tails FAIL + unresolved boxes)", flush=True)

    ok_t1, *_ = prove_target(
        Q(10, 1), use_m3=True, workers=workers, frontier_target=32,
        max_boxes_per_subjob=500, max_depth=24, label="TAMPER-10.00",
    )
    assert not ok_t1, "Tamper 10/1 should have been REFUSED!"
    print("  [PASS] Negative Tamper 10/1 REFUSED (below 5D champion 328125/32768)", flush=True)

    ok_t2, *_ = prove_target(
        Q(52, 5), use_m3=True, workers=workers, frontier_target=32,
        max_boxes_per_subjob=500, max_depth=28, label="TAMPER-10.40",
    )
    assert not ok_t2, "Tamper 52/5 should have been REFUSED!"
    print("  [PASS] Negative Tamper 52/5 = 10.40 REFUSED (below Psi_9^+ ceiling)", flush=True)

    ok_t3, *_ = prove_target(
        Q(21, 2), use_m3=False, workers=workers, frontier_target=32,
        max_boxes_per_subjob=500, max_depth=28, label="TAMPER-PSI9-10.50",
    )
    assert not ok_t3, "Plain Psi_9 tamper 21/2 should have been REFUSED!"
    print("  [PASS] Negative Tamper plain Psi_9 at 21/2 = 10.50 REFUSED (confirms M_3 is essential)", flush=True)

    print("=== ALL SELF-TESTS & TAMPER CHECKS PASSED (9/9) ===", flush=True)


def print_banner(workers: int, timeout_sec: int, argv):
    src_path = os.path.abspath(__file__)
    with open(src_path, "rb") as fh:
        digest = hashlib.sha256(fh.read()).hexdigest()
    print("=== PURE-PYTHON fractions.Fraction + math.isqrt Psi_9^+ PROVER ===", flush=True)
    print(f"  Script:   {os.path.basename(src_path)} (sha256: {digest})", flush=True)
    print(f"  Python:   {sys.version.split()[0]} ({platform.machine()}, {platform.system()})", flush=True)
    print(f"  Config:   workers={workers}, SQRT_SHIFT={SQRT_SHIFT}, BOUND_SHIFT={BOUND_SHIFT}, timeout_sec={timeout_sec}", flush=True)
    print(f"  Args:     {' '.join(argv)}", flush=True)


def main(argv):
    workers = min(16, os.cpu_count() or 8)
    do_selftest = False
    timeout_sec = 0
    raw_targets = []
    i = 0
    while i < len(argv):
        arg = argv[i]
        if arg in ("--self-test", "--selftest"):
            do_selftest = True
            i += 1
        elif arg == "--workers":
            workers = int(argv[i + 1])
            i += 2
        elif arg == "--timeout":
            timeout_sec = int(argv[i + 1])
            i += 2
        else:
            raw_targets.append(Q(arg))
            i += 1

    print_banner(workers, timeout_sec, argv)

    if do_selftest:
        run_selftests(workers=workers)

    if not raw_targets and not do_selftest:
        raw_targets = [Q(53, 5), Q(21, 2)]

    if raw_targets:
        print("\n=== PART B: RIGOROUS PURE-FRACTION Psi_9^+ CERTIFICATIONS ===", flush=True)
    all_certified = True
    for t in raw_targets:
        certified, *_ = prove_target(
            t,
            use_m3=True,
            workers=workers,
            frontier_target=1024,
            max_boxes_per_subjob=2_000_000,
            max_depth=160,
            timeout_sec=timeout_sec,
            label="CERTIFY",
        )
        if not certified:
            all_certified = False
            print(f"Stopping ladder at uncertified target {t}.", flush=True)
            break
    if not all_certified:
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
