#!/usr/bin/env python3
"""Primary exact verifier for `atg-economics` (Python 3.10+ standard library only).

Checks finite algebraic identities, exact rational / finite-field linear algebra,
matroid submodularity and Ingleton inequalities, outward-rounded Decimal interval
enclosures, nilpotent jet projections in R_2 and R_3, and incentive anti-concentration
bounds across Theorems 1--4.

Refuses execution under `python3 -O` (when `__debug__` is False).
"""
if not __debug__:
    import sys as _sys
    _sys.stderr.write("ERROR: Verification requires assertions; python -O is refused.\n")
    _sys.exit(2)

import argparse
from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
import hashlib
from itertools import combinations, permutations, product
import json
import math
from pathlib import Path
import sys

from functools import lru_cache


# ---------------------------------------------------------------------------
# Outward-rounded Decimal interval arithmetic (45-digit precision)
# ---------------------------------------------------------------------------

getcontext().prec = 45


def dec_add_iv(a, b):
    ctx = getcontext()
    old = ctx.rounding
    try:
        ctx.rounding = ROUND_FLOOR
        lo = a[0] + b[0]
        ctx.rounding = ROUND_CEILING
        hi = a[1] + b[1]
        return (lo, hi)
    finally:
        ctx.rounding = old


def dec_sub_iv(a, b):
    ctx = getcontext()
    old = ctx.rounding
    try:
        ctx.rounding = ROUND_FLOOR
        lo = a[0] - b[1]
        ctx.rounding = ROUND_CEILING
        hi = a[1] - b[0]
        return (lo, hi)
    finally:
        ctx.rounding = old


def dec_mul_pos_iv(a, b):
    assert a[0] >= 0 and b[0] >= 0, "dec_mul_pos_iv requires nonnegative intervals"
    ctx = getcontext()
    old = ctx.rounding
    try:
        ctx.rounding = ROUND_FLOOR
        lo = a[0] * b[0]
        ctx.rounding = ROUND_CEILING
        hi = a[1] * b[1]
        return (lo, hi)
    finally:
        ctx.rounding = old


def dec_div_pos_iv(a, b):
    assert a[0] >= 0 and b[0] > 0, "dec_div_pos_iv requires a >= 0, b > 0"
    ctx = getcontext()
    old = ctx.rounding
    try:
        ctx.rounding = ROUND_FLOOR
        lo = a[0] / b[1]
        ctx.rounding = ROUND_CEILING
        hi = a[1] / b[0]
        return (lo, hi)
    finally:
        ctx.rounding = old


def dec_exp_iv(x_iv):
    ctx = getcontext()
    old = ctx.rounding
    eps = Decimal("1e-40")
    try:
        ctx.rounding = ROUND_FLOOR
        lo = max(Decimal(0), x_iv[0].exp() - eps)
        ctx.rounding = ROUND_CEILING
        hi = x_iv[1].exp() + eps
        return (lo, hi)
    finally:
        ctx.rounding = old


def dec_ln_iv(x_iv):
    assert x_iv[0] > 0
    ctx = getcontext()
    old = ctx.rounding
    eps = Decimal("1e-40")
    try:
        ctx.rounding = ROUND_FLOOR
        lo = x_iv[0].ln() - eps
        ctx.rounding = ROUND_CEILING
        hi = x_iv[1].ln() + eps
        return (lo, hi)
    finally:
        ctx.rounding = old


def dec_sqrt_iv(x_iv):
    assert x_iv[0] >= 0
    ctx = getcontext()
    old = ctx.rounding
    eps = Decimal("1e-40")
    try:
        ctx.rounding = ROUND_FLOOR
        lo = max(Decimal(0), x_iv[0].sqrt() - eps)
        ctx.rounding = ROUND_CEILING
        hi = x_iv[1].sqrt() + eps
        return (lo, hi)
    finally:
        ctx.rounding = old


PI_IV = (
    Decimal("3.1415926535897932384626433832795028841971"),
    Decimal("3.1415926535897932384626433832795028841973"),
)
LN2_IV = dec_ln_iv((Decimal(2), Decimal(2)))


def h_bin_iv(p_iv):
    """Interval enclosure of binary natural-log entropy -p ln p - (1-p) ln(1-p) on [0,1]."""
    lo_p, hi_p = p_iv
    assert Decimal(0) <= lo_p <= hi_p <= Decimal(1)

    def half_point(p):
        # Here 0 <= p <= 1/2 and p is rounded to the working context.
        assert 0 <= p <= Decimal("0.5")
        if not p:
            return (Decimal(0), Decimal(0))
        piv = (p, p)
        qiv = dec_sub_iv((Decimal(1), Decimal(1)), piv)
        # Evaluate -x ln x directly. Forming 1/x can overflow even when
        # x and its entropy contribution are representable. Negation is
        # exact and reverses interval endpoints.
        def contribution(x):
            assert x[0] > 0
            low, high = dec_ln_iv(x)
            assert low <= 0
            neglog = max(Decimal(0), high.copy_negate()), low.copy_negate()
            return dec_mul_pos_iv(x, neglog)

        t1, t2 = contribution(piv), contribution(qiv)
        # Integrating 1/(1-t) from 0 to p gives
        # p(1-p) <= -(1-p) ln(1-p) <= p. Intersect when p is tiny.
        t2 = max(t2[0], dec_mul_pos_iv(piv, qiv)[0]), min(t2[1], p)
        assert t2[0] <= t2[1]
        return dec_add_iv(t1, t2)

    def eval_pt_iv(p):
        # Reflect BEFORE rounding. Rounding p = 1-10^-k to 1 would lose
        # the entire entropy, and ln(p) can require k digits internally.
        # Both operations below round outwards at the working precision.
        if p > Decimal("0.5"):
            a, b = dec_sub_iv((Decimal(1),)*2, (p, p))
        else:
            a, b = dec_add_iv((Decimal(0),)*2, (p, p))
        assert 0 <= a <= b <= Decimal("0.5")
        # H(p) = H(1-p), and H'(x) = ln((1-x)/x) >= 0 on (0, 1/2].
        # Use continuity at zero, including an outward-rounded subnormal.
        low = half_point(a)
        if a == b:
            return low
        return low[0], half_point(b)[1]

    v_lo = eval_pt_iv(lo_p)
    v_hi = v_lo if lo_p == hi_p else eval_pt_iv(hi_p)
    lo_val = min(v_lo[0], v_hi[0])
    if lo_p <= Decimal("0.5") <= hi_p:
        hi_val = LN2_IV[1]
    else:
        hi_val = max(v_lo[1], v_hi[1])
    return (lo_val, hi_val)


# ---------------------------------------------------------------------------
# Exact linear algebra over Q (Fraction) and F_p (int mod p)
# ---------------------------------------------------------------------------

def rank_fraction(mat):
    if not mat or not mat[0]:
        return 0
    rows = [[Fraction(x) for x in r] for r in mat]
    m, n = len(rows), len(rows[0])
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, m):
            if rows[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][col]
        rows[r] = [v / pv for v in rows[r]]
        for i in range(m):
            if i != r and rows[i][col] != 0:
                fac = rows[i][col]
                rows[i] = [rows[i][j] - fac * rows[r][j] for j in range(n)]
        r += 1
    return r


def rank_mod_p(mat, p):
    if not mat or not mat[0]:
        return 0
    rows = [[int(x) % p for x in r] for r in mat]
    m, n = len(rows), len(rows[0])
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, m):
            if rows[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][col], -1, p)
        rows[r] = [(v * inv) % p for v in rows[r]]
        for i in range(m):
            if i != r and rows[i][col] != 0:
                fac = rows[i][col]
                rows[i] = [(rows[i][j] - fac * rows[r][j]) % p for j in range(n)]
        r += 1
    return r


def det_fraction(mat):
    n = len(mat)
    rows = [[Fraction(x) for x in r] for r in mat]
    sign = Fraction(1)
    for col in range(n):
        piv = None
        for i in range(col, n):
            if rows[i][col] != 0:
                piv = i
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            rows[col], rows[piv] = rows[piv], rows[col]
            sign = -sign
        pv = rows[col][col]
        for i in range(col + 1, n):
            if rows[i][col] != 0:
                fac = rows[i][col] / pv
                for j in range(col, n):
                    rows[i][j] -= fac * rows[col][j]
    out = sign
    for i in range(n):
        out *= rows[i][i]
    return out


# ---------------------------------------------------------------------------
# Suite 1: Theorem 1 — Spatial Logistic Matroidal Random Utility & Cut-Entropy
# ---------------------------------------------------------------------------

def build_vamos_bases():
    non_bases = {
        frozenset({0, 1, 2, 3}),
        frozenset({0, 1, 4, 5}),
        frozenset({0, 1, 6, 7}),
        frozenset({2, 3, 4, 5}),
        frozenset({2, 3, 6, 7}),
    }
    return {
        frozenset(s)
        for s in combinations(range(8), 4)
        if frozenset(s) not in non_bases
    }


def exterior_rank1_tensor_flattening(n, ks, side_A):
    """Build exact flattening matrix of T_n(k) for rank-1 list v_1=...=v_s=1 across cut side_A | side_B."""
    s = len(ks)
    assert sum(ks) == n
    subs_per_site = [list(combinations(range(n), ks[i])) for i in range(s)]
    side_B = [i for i in range(s) if i not in side_A]
    rows_idx = list(product(*(subs_per_site[i] for i in side_A)))
    cols_idx = list(product(*(subs_per_site[i] for i in side_B)))
    mat = []
    for r_tup in rows_idx:
        row_sets = {}
        ok_r = True
        used_r = set()
        for idx, sub in zip(side_A, r_tup):
            if used_r.intersection(sub):
                ok_r = False
                break
            used_r.update(sub)
            row_sets[idx] = sub
        row = []
        for c_tup in cols_idx:
            if not ok_r:
                row.append(0)
                continue
            used = set(used_r)
            full = dict(row_sets)
            ok = True
            for idx, sub in zip(side_B, c_tup):
                if used.intersection(sub):
                    ok = False
                    break
                used.update(sub)
                full[idx] = sub
            if not ok or len(used) != n:
                row.append(0)
            else:
                # Ordered list of colors in site order (0..s-1), each sorted
                seq = []
                for i in range(s):
                    seq.extend(sorted(full[i]))
                # Permutation parity of seq
                inv = 0
                for a in range(n):
                    for b in range(a + 1, n):
                        if seq[a] > seq[b]:
                            inv += 1
                row.append(-1 if (inv % 2) else 1)
        mat.append(row)
    return mat


def check_pi():
    # Alternating arctan sums in Machin's identity.
    def bounds(d):
        partial = sum(Fraction((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(32))
        return partial, partial + Fraction(1, 65*d**65)
    a, b = bounds(5), bounds(239)
    assert Fraction(PI_IV[0]) <= 16*a[0]-4*b[1] < 16*a[1]-4*b[0] <= Fraction(PI_IV[1])


@lru_cache(maxsize=9001)
def normal_tail_grid(k):
    """Enclose 1-Phi(k/1000) with rational Taylor brackets, 0 <= k <= 9000."""
    assert type(k) == int and 0 <= k <= 9000
    # At x=t^2/2, the Taylor polynomials of exp(-x) of degrees 199
    # and 200 are a lower and upper bound on the entire positive axis.
    # Integrate from 0 to t, dividing the j-th term by 2*j+1.
    # Lower and upper integers enclose 10^76 times x^j/j!.
    scale = 10**76
    lo = hi = scale
    low_sum = high_sum = 0
    for j in range(201):
        if j:
            den = 2_000_000*j
            lo = (lo*k*k)//den
            hi = -((-hi*k*k)//den)
        a = lo//(2*j+1)
        b = -((-hi)//(2*j+1))
        if j % 2:
            low_sum -= b
            high_sum -= a
        else:
            if j < 200:
                low_sum += a
            high_sum += b
    assert 0 <= low_sum <= high_sum
    den = Decimal(1000*scale)
    integral = dec_div_pos_iv((Decimal(low_sum*k), Decimal(high_sum*k)), (den, den))
    two = (Decimal(2),)*2
    norm = dec_sqrt_iv(dec_mul_pos_iv(two, PI_IV))
    tail = dec_sub_iv((Decimal("0.5"),)*2, dec_div_pos_iv(integral, norm))
    assert 0 < tail[0] <= tail[1] <= Decimal("0.5")
    return tail


def norm_sf_interval(tau_lo, tau_hi):
    assert 0 <= tau_lo <= tau_hi <= 9
    a, b = (int(x*1000) for x in (tau_lo, tau_hi))
    assert (Fraction(tau_lo)*1000, Fraction(tau_hi)*1000) == (a, b)
    return normal_tail_grid(b)[0], normal_tail_grid(a)[1]


def check_suite1(mutant=None):
    metrics = {}

    # 1A(1): Parallel-element clone invariance (Red-Bus / Blue-Bus resolution)
    # Original U_{2,3} on {0,1,2} (bases of size 2); clone item 0 -> item 3 in parallel ({0,3} is a 2-circuit)
    bases_orig = [frozenset(b) for b in combinations(range(3), 2)]
    bases_cloned = [
        frozenset(b) for b in combinations(range(4), 2) if frozenset(b) != frozenset({0, 3})
    ]
    if mutant == "mut1_clone_independent":
        # Corrupt parallel clone into an independent element (U_{2,4}), breaking Red-Bus/Blue-Bus invariance!
        bases_cloned = [frozenset(b) for b in combinations(range(4), 2)]

    for w0, w1, w2 in [(Fraction(5), Fraction(3), Fraction(1)), (Fraction(7, 2), Fraction(4), Fraction(2))]:
        w_orig = [w0, w1, w2]
        w_clon = [w0, w1, w2, w0]  # identical draw w_3 = w_0 because x_3 = x_0, t_3 = t_0
        opt_orig = max(sum(w_orig[i] for i in b) for b in bases_orig)
        opt_clon = max(sum(w_clon[i] for i in b) for b in bases_cloned)
        assert opt_orig == opt_clon, f"Clone invariance violated: {opt_orig} != {opt_clon}"

    # 1A(3): Exact 1D vertical-differentiation matroid basis-exchange closed form
    # Rank-2 uniform matroid U_{2,4} with 1D qualities x = (0, 1, 3, 6) and utilities t = (5, 6, 7, 4)
    x_1d = [0, 1, 3, 6]
    t_1d = [5, 6, 7, 4]
    bases_u24 = list(combinations(range(4), 2))
    # Compute upper convex hull of {(X(B), T(B))}
    by_X = {}
    for b in bases_u24:
        xb = sum(x_1d[i] for i in b)
        tb = sum(t_1d[i] for i in b)
        if xb not in by_X or tb > by_X[xb][0]:
            by_X[xb] = (tb, frozenset(b))
    pts = sorted((xb, tb, b) for xb, (tb, b) in by_X.items())
    hull = []
    for pt in pts:
        while len(hull) >= 2:
            x1, y1, _ = hull[-2]
            x2, y2, _ = hull[-1]
            x3, y3, _ = pt
            # Upper hull requires strictly decreasing slopes: (y2-y1)/(x2-x1) > (y3-y2)/(x3-x2)
            if (y2 - y1) * (x3 - x2) <= (y3 - y2) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(pt)
    # Verify single basis-exchange property along generic upper envelope
    for a in range(len(hull) - 1):
        assert len(hull[a + 1][2] - hull[a][2]) == 1, "Expected single matroid basis exchange"

    # Closed-form Decimal interval evaluation
    w_iv = (Decimal(hull[0][1]), Decimal(hull[0][1]))
    for a in range(len(hull) - 1):
        dx = Decimal(hull[a + 1][0] - hull[a][0])
        dt = Decimal(hull[a + 1][1] - hull[a][1])
        if mutant == "mut2_drop_quality_scale":
            dx_scale = (Decimal(1), Decimal(1))
        else:
            dx_scale = (dx, dx)
        ratio = dec_div_pos_iv((abs(dt), abs(dt)), (dx, dx))
        arg = (-ratio[1], -ratio[0]) if dt < 0 else ratio
        lse = dec_ln_iv(dec_add_iv((Decimal(1), Decimal(1)), dec_exp_iv(arg)))
        w_iv = dec_add_iv(w_iv, dec_mul_pos_iv(dx_scale, lse))

    # Floating-point piecewise-Simpson quadrature over [-36, 36], split at floating-point approximations of the hull breakpoints (a numerical cross-check)
    kinks = [-36.0, -24.0, -16.0, -10.0, -6.0, -3.0, 0.0, 3.0, 6.0, 10.0, 16.0, 24.0, 36.0]
    for a in range(len(hull) - 1):
        zk = (hull[a][1] - hull[a + 1][1]) / (hull[a + 1][0] - hull[a][0])
        if -36.0 < zk < 36.0:
            kinks.append(zk)
    kinks = sorted(set(kinks))
    num_sum = 0.0
    for seg_i in range(len(kinks) - 1):
        za, zb = kinks[seg_i], kinks[seg_i + 1]
        n_sub = 400  # even
        h_s = (zb - za) / n_sub
        for k in range(n_sub + 1):
            zk = za + k * h_s
            ez = math.exp(-abs(zk))
            dens = ez / ((1.0 + ez) ** 2)
            best = max((tb + xb * zk) for xb, tb, _ in pts)
            wt = 1.0 if (k == 0 or k == n_sub) else (4.0 if (k % 2 == 1) else 2.0)
            num_sum += wt * best * dens * (h_s / 3.0)
    closed_mid = float((w_iv[0] + w_iv[1]) / 2)
    assert abs(closed_mid - num_sum) < 1e-10, f"1D matroid formula mismatch: {closed_mid} vs {num_sum}"
    metrics["thm1_1d_matroid_welfare"] = f"{closed_mid:.8f}"

    # 1B: Exact Vamos V_8 matroid axioms, L^natural-convexity (submodularity), and Ingleton = -1
    bases_v8 = build_vamos_bases()
    assert len(bases_v8) == 65
    for b1 in bases_v8:
        for b2 in bases_v8:
            for x in b1 - b2:
                assert any(((b1 - {x}) | {y}) in bases_v8 for y in b2 - b1)

    indep_v8 = {frozenset(s) for b in bases_v8 for r in range(5) for s in combinations(b, r)}
    assert len(indep_v8) == 1 + 8 + 28 + 56 + 65  # 158 independent sets

    def rk_v8(S):
        return max(len(S & b) for b in bases_v8)

    A, B, C, D = frozenset({0, 1}), frozenset({2, 3}), frozenset({4, 5}), frozenset({6, 7})
    ing_v8 = (
        rk_v8(A | B) + rk_v8(A | C) + rk_v8(A | D) + rk_v8(B | C) + rk_v8(B | D)
        - rk_v8(A) - rk_v8(B) - rk_v8(A | B | C) - rk_v8(A | B | D) - rk_v8(C | D)
    )
    if mutant == "mut3_ingleton_vamos":
        assert ing_v8 >= 0, "Mutant falsely assumes Vamos satisfies Ingleton >= 0"
    assert ing_v8 == -1
    metrics["thm1_vamos_ingleton"] = ing_v8

    # Check exact rational L^natural-convexity g(p v q) + g(p ^ q) <= g(p) + g(q) on Vamos V_8
    shocks = [
        [Fraction((i * (k + 1) * 3) % 7 - 3, 2) for i in range(8)]
        for k in range(5)
    ]

    def g_vamos(p_ext):
        # p_ext has length 9: (p_0..p_7, p_shift) -> V(p - p_shift * 1)
        p_shift = p_ext[8]
        tot = Fraction(0)
        for z in shocks:
            best = max(
                sum(z[i] - (p_ext[i] - p_shift) for i in I)
                for I in indep_v8
            )
            tot += best
        return tot / len(shocks)

    test_vecs = [
        ([Fraction((3 * i + a) % 5, 2) for i in range(9)], [Fraction((2 * i + a + 1) % 5, 2) for i in range(9)])
        for a in range(12)
    ]
    for pv, qv in test_vecs:
        join_pq = [max(a, b) for a, b in zip(pv, qv)]
        meet_pq = [min(a, b) for a, b in zip(pv, qv)]
        lhs = g_vamos(join_pq) + g_vamos(meet_pq)
        rhs = g_vamos(pv) + g_vamos(qv)
        assert lhs <= rhs, f"L^natural-convexity failed: {lhs} > {rhs}"

    # 1C: Exterior-power tensor flattening cut-rank = binom(n, sum_{i in S} k_i) over Q, F_2, F_3
    for n, ks in [(3, [1, 1, 1]), (4, [2, 1, 1])]:
        for r_sz in [1, 2]:
            for side_A in combinations(range(3), r_sz):
                mat = exterior_rank1_tensor_flattening(n, ks, side_A)
                expected_rk = math.comb(n, sum(ks[i] for i in side_A))
                if mutant == "mut4_cut_rank_formula":
                    expected_rk += 1
                assert rank_fraction(mat) == expected_rk
                assert rank_mod_p(mat, 2) == expected_rk
                assert rank_mod_p(mat, 3) == expected_rk

    # 1C(2): Equilateral triangle exact cut-entropy vs spatial logistic entropy sandwich
    # At q = (1/3, 1/3, 1/3) on unit equilateral triangle (W(S) = 3/2):
    # Check both near-endpoint cases, where a logarithm almost vanishes.
    tiny = Decimal("1e-42")
    for prob in (tiny, Decimal(1) - tiny):
        lo, hi = h_bin_iv((prob, prob))
        other = Decimal(1) - prob
        value = -(prob * prob.ln() + other * other.ln())
        assert 0 < lo <= value <= hi
    # 1/x overflows the default Decimal context here. Since
    # 2.302585 < ln(10) < 2.302586, both bounds fit in this window.
    extreme = Decimal("1e-1000000")
    lo, hi = h_bin_iv((extreme, extreme))
    assert 2302585 * extreme < lo <= hi < 2302587 * extreme
    near_one = Decimal("0." + "9" * 1_000_000)
    assert h_bin_iv((near_one, near_one)) == (lo, hi)
    # Below the smallest positive Decimal in this context, both tails
    # must still be enclosed by a zero lower and a positive upper bound.
    digits = 1 - getcontext().Etiny()
    tiny_p = Decimal((0, (1,), -digits))
    huge_p = Decimal("0." + "9" * digits)
    tail_bounds = h_bin_iv((tiny_p, tiny_p))
    assert tail_bounds[0] == 0 < tail_bounds[1]
    assert h_bin_iv((huge_p, huge_p)) == tail_bounds
    assert h_bin_iv((tiny_p, huge_p))[1] == LN2_IV[1]
    p13_iv = dec_div_pos_iv((Decimal(1), Decimal(1)), (Decimal(3), Decimal(3)))
    h13_iv = h_bin_iv(p13_iv)
    three_halves = (Decimal("1.5"), Decimal("1.5"))
    ecut_tri_iv = dec_mul_pos_iv(three_halves, h13_iv)
    wstar_tri_iv = dec_mul_pos_iv(three_halves, LN2_IV)
    four_over_pi = dec_div_pos_iv((Decimal(4), Decimal(4)), PI_IV)
    two_over_pi = dec_div_pos_iv((Decimal(2), Decimal(2)), PI_IV)
    upper_sand_iv = dec_mul_pos_iv(four_over_pi, ecut_tri_iv)
    lower_sand_iv = dec_mul_pos_iv(two_over_pi, ecut_tri_iv)
    if mutant == "mut5_reverse_triangle_gap":
        assert wstar_tri_iv[1] <= ecut_tri_iv[0], "Mutant reverses strict multi-way gap on triangle"
    assert lower_sand_iv[1] < ecut_tri_iv[0] < ecut_tri_iv[1] < wstar_tri_iv[0] < wstar_tri_iv[1] < upper_sand_iv[0]
    gap_iv = dec_sub_iv(wstar_tri_iv, ecut_tri_iv)
    metrics["thm1_triangle_wstar"] = f"{float((wstar_tri_iv[0]+wstar_tri_iv[1])/2):.8f}"
    metrics["thm1_triangle_ecut"] = f"{float((ecut_tri_iv[0]+ecut_tri_iv[1])/2):.8f}"
    metrics["thm1_triangle_synergy_gap"] = f"{float((gap_iv[0]+gap_iv[1])/2):.8f}"

    check_pi()
    # C_inf = sqrt(2*pi) * integral_0^infty h_bin(1-Phi(t)) dt.
    # Monotone interval sum on [0,9] with mesh 1/1000.
    M_steps = 9000
    step_iv = (Decimal("0.001"), Decimal("0.001"))
    sum_iv = (Decimal(0), Decimal(0))
    for k in range(M_steps):
        t_lo = Decimal(k) * Decimal("0.001")
        t_hi = Decimal(k + 1) * Decimal("0.001")
        sf_iv = norm_sf_interval(t_lo, t_hi)
        hb_iv = h_bin_iv(sf_iv)
        sum_iv = dec_add_iv(sum_iv, dec_mul_pos_iv(hb_iv, step_iv))
    # Mills: p(t) <= exp(-t^2/2) for t >= 9. Hence h(p(t)) <=
    # (1+t^2/2) exp(-t^2/2). Integration by parts and Mills again give
    # (9/2 + 3/18) exp(-81/2) < 10^-15 by a finite positive Taylor sum.
    assert sum(Fraction(81, 2)**j / math.factorial(j) for j in range(90)) > 5*10**15
    sum_iv = dec_add_iv(sum_iv, (Decimal(0), Decimal("1e-15")))
    sqrt_2pi_iv = dec_sqrt_iv(dec_mul_pos_iv((Decimal(2), Decimal(2)), PI_IV))
    c_inf_iv = dec_mul_pos_iv(sqrt_2pi_iv, sum_iv)
    assert Decimal("2.2630") < c_inf_iv[0] <= c_inf_iv[1] < Decimal("2.2650"), f"Bad C_inf interval: {c_inf_iv}"
    c_lo = c_inf_iv[0].quantize(Decimal("0.000001"), rounding=ROUND_FLOOR)
    c_hi = c_inf_iv[1].quantize(Decimal("0.000001"), rounding=ROUND_CEILING)
    assert c_lo <= c_inf_iv[0] <= c_inf_iv[1] <= c_hi
    metrics["thm1_c_inf_lo"] = str(c_lo)
    metrics["thm1_c_inf_hi"] = str(c_hi)

    # 1D: Fano F_7 over F_2 (28 bases) and non-representability over char != 2
    fano_cols = [
        (1, 0, 0), (0, 1, 0), (0, 0, 1),
        (1, 1, 0), (1, 0, 1), (0, 1, 1),
        (1, 1, 1),
    ]
    fano_bases_f2 = 0
    for idx_trip in combinations(range(7), 3):
        sub = [[fano_cols[j][r] for j in idx_trip] for r in range(3)]
        if rank_mod_p(sub, 2) == 3:
            fano_bases_f2 += 1
        # Over Q, the triple {(1,1,0), (1,0,1), (0,1,1)} is a Fano line in F_2 (det = -2 ≡ 0 mod 2)
        # but has determinant -2 != 0 over Q!
    assert fano_bases_f2 == 28
    fano_line_q = [[1, 1, 0], [1, 0, 1], [0, 1, 1]]
    assert abs(det_fraction(fano_line_q)) == 2  # vanishes iff char(K) == 2
    metrics["thm1_fano_f2_bases"] = fano_bases_f2
    return metrics


# ---------------------------------------------------------------------------
# Suite 2: Theorem 2 — Universal Spectral & Preconditioned Two-Error Rank
# ---------------------------------------------------------------------------

def two_error_spectral_lb(sigmas, err_frob, M, L_tick, *, err_sq=None):
    """Certified integer lower bound for exactly represented singular values.

    For a square-root radius give its exact square and set err_frob=None.
    Fraction converts any finite floats to their exact binary rationals.
    A singular-value estimate from an SVD is not a certified input.
    """
    assert type(M) is int and M >= 2 and type(L_tick) is int and L_tick > 0
    if err_sq is None:
        assert err_frob >= 0
        err_sq = Fraction(err_frob)**2
    else:
        assert err_frob is None
        err_sq = Fraction(err_sq)
        assert err_sq >= 0
    a = sorted(map(Fraction, sigmas), reverse=True)
    assert all(x >= 0 for x in a)
    tail = sum(x*x for x in a)
    prefix = Fraction()
    best = 0
    scale = 10**18
    for s, sig in enumerate(a, 1):
        if tail <= err_sq:
            break
        prefix += sig
        tail -= sig*sig
        q = (err_sq*scale**2)/s
        r = math.isqrt(q.numerator//q.denominator)
        if r*r < q:
            r += 1
        # u >= mean + radius/sqrt(s). If M^s > u^s (M L)^b,
        # no rank <= b is possible. A tie never raises the bound.
        u = prefix/s + Fraction(r, scale)
        assert u > 0
        rhs, lhs = (M*u.denominator)**s, u.numerator**s*(M*L_tick)**best
        while best < s and lhs < rhs:
            best += 1
            lhs *= M*L_tick
    return best


def check_suite2(mutant=None):
    metrics = {}

    # 2A: Coprime decimal-tick (L_tick = 10^4) and prime-MPC modulus (M = 65537) minor divisibility
    L_tick = 10_000
    M_mod = 65_537  # Fermat prime 2^16 + 1, gcd(10000, 65537) == 1
    assert math.gcd(L_tick, M_mod) == 1
    s = 4
    R = 2
    # Rank-2 matrix Z in (1/10000) Z^{4x4}: Z = U @ V
    U = [[Fraction(3, L_tick), Fraction(-7, L_tick)],
         [Fraction(11, L_tick), Fraction(5, L_tick)],
         [Fraction(-2, L_tick), Fraction(13, L_tick)],
         [Fraction(17, L_tick), Fraction(1, L_tick)]]
    V = [[1, -3, 2, 5], [4, 1, -2, 3]]
    Z = [[sum(U[i][k] * V[k][j] for k in range(R)) for j in range(s)] for i in range(s)]
    assert rank_fraction(Z) == R
    G = [[M_mod * v for v in row] for row in [
        [2, 1, 0, -1],
        [0, 3, 1, 2],
        [1, -1, 2, 0],
        [-1, 0, 1, 4],
    ]]
    B_mat = [[Z[i][j] + G[i][j] for j in range(s)] for i in range(s)]
    D_val = det_fraction(B_mat)
    assert D_val != 0
    scaled = D_val * (L_tick ** R)
    assert scaled.denominator == 1, f"Expected integer L_tick^R * det, got {scaled}"
    div_pow = M_mod ** (s - R)
    if mutant == "mut6_wrong_divisibility_power":
        div_pow = M_mod ** (s - R + 1)
    assert int(scaled) % div_pow == 0, f"Divisibility failed: {scaled} not div by {div_pow}"

    # 2B: Equispaced option-spanning butterfly Delta^2 reduction
    for S in [4, 8, 16, 32]:
        Y_ross = [[max(0, w - j + 1) for j in range(1, S + 1)] for w in range(1, S + 1)]
        D2 = [[0] * S for _ in range(S)]
        for i in range(S):
            D2[i][i] = 1
            if i >= 1:
                D2[i][i - 1] = -2
            if i >= 2:
                D2[i][i - 2] = 1
        if mutant == "mut7_first_diff_only":
            for i in range(1, S):
                D2[i][i - 1] = -1
                if i >= 2:
                    D2[i][i - 2] = 0
        prod = [[sum(D2[i][k] * Y_ross[k][j] for k in range(S)) for j in range(S)] for i in range(S)]
        ident = [[1 if i == j else 0 for j in range(S)] for i in range(S)]
        assert prod == ident, f"Delta^2 Y_Ross != I_S at S={S}"

    # Verify strict operator-norm inequality ||(I - L) v||_2^2 < 4 ||v||_2^2 on an alternating test vector
    for S in [4, 16, 64]:
        v = [(-1) ** i for i in range(S)]
        norm_v2 = sum(x * x for x in v)
        il_v = [v[0]] + [v[i] - v[i - 1] for i in range(1, S)]
        norm_il2 = sum(x * x for x in il_v)
        # Exact identity on alternating +/-1 vector: 1 + 4*(S-1) = 4S - 3 < 4S
        assert norm_il2 == 4 * S - 3 < 4 * norm_v2

    # Quantitative Ross comparison at S = 512, decimal cents L_tick = 100, M = 65536, eps_0 = 1/32
    S_eval = 512
    eps0 = Fraction(1, 32)
    # After Delta^2 preconditioning: Y_tilde = I_512 (all sigmas = 1), ||Delta^2 E||_F < 4 * eps0 * sqrt(S)
    lb_ross_precond = two_error_spectral_lb([1]*S_eval, None, 65536, 100,
                                             err_sq=16*eps0**2*S_eval)
    # Exact equality of the tail with the permitted squared error.
    # Float squaring before adding used to admit a false rank-one lower bound.
    assert 379665221**2 + 77940**2 == 379665229**2
    assert two_error_spectral_lb([379665221.0, 77940.0], 379665229.0, 2**31-1, 1) == 0
    assert lb_ross_precond == 353
    metrics["thm2_ross_S512_precond_lb"] = lb_ross_precond

    # 2C: Kneser disjoint-bundle combinatorial auction matrix K(m, k)
    kneser_table = {}
    for m, k in [(8, 3), (10, 4), (12, 5)]:
        N_b = math.comb(m, k)
        sigmas = []
        for j in range(k + 1):
            mult = math.comb(m, j) - (math.comb(m, j - 1) if j > 0 else 0)
            sv = math.comb(m - k - j, k - j)
            sigmas.extend([sv] * mult)
        assert len(sigmas) == N_b
        # MPC auction over prime p = 2^31 - 1 with decimal basis points L_tick = 10^4 and ||E||_F = 0.05 * sqrt(N_b)
        lb_k = two_error_spectral_lb(sigmas, None, (1 << 31) - 1, 10_000,
                                     err_sq=Fraction(N_b, 400))
        assert lb_k == {8: 38, 10: 140, 12: 522}[m]
        kneser_table[f"K({m},{k})"] = {"bundles": N_b, "rank_lb": lb_k}
    if mutant == "mut8_kneser_overclaim":
        assert kneser_table["K(8,3)"]["rank_lb"] > kneser_table["K(8,3)"]["bundles"]
    metrics["thm2_kneser_mpc_bounds"] = kneser_table
    return metrics


# ---------------------------------------------------------------------------
# Suite 3: real Markov and symmetric positive-diagonal resolvents, joint Gibbs law
# ---------------------------------------------------------------------------

def mat_mul_frac(A, B):
    m, p, n = len(A), len(A[0]), len(B[0])
    assert len(B) == p
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(n)] for i in range(m)]


def mat_add_frac(A, B, scale_B=Fraction(1)):
    return [[A[i][j] + scale_B * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def check_suite3(mutant=None):
    metrics = {}

    # 3A(1): Doubly-stochastic (2n+4) x (2n+4) orthogonal-slack Markov / Bellman / Leontief jet
    n = 3
    N = 2 * n + 4  # 10
    gamma = Fraction(4, 5)
    X = [[Fraction((2 * i - j + 1), 1000) for j in range(n)] for i in range(n)]
    Y = [[Fraction((i + 3 * j - 2), 1000) for j in range(n)] for i in range(n)]
    max_entry = max(abs(a) for matrix in (X, Y) for row in matrix for a in row)
    assert max_entry < Fraction(1, n * n * N)

    def make_xhat(M_in, slack_idx):
        # Embed n x n into (n+2) x (n+2) with slack row & col at slack_idx in {n, n+1}
        sz = n + 2
        out = [[Fraction(0)] * sz for _ in range(sz)]
        for i in range(n):
            rsum = Fraction(0)
            for j in range(n):
                out[i][j] = M_in[i][j]
                rsum += M_in[i][j]
            out[i][slack_idx] = -rsum
        for j in range(n):
            csum = sum(M_in[i][j] for i in range(n))
            out[slack_idx][j] = -csum
        tot = sum(M_in[i][j] for i in range(n) for j in range(n))
        out[slack_idx][slack_idx] = tot
        return out

    slack_y = n if mutant == "mut9_collide_slack_channels" else (n + 1)
    Xh = make_xhat(X, n)
    Yh = make_xhat(Y, slack_y)

    # Assemble N x N matrix P_0 + DeltaP
    P0 = [[Fraction(1, N)] * N for _ in range(N)]
    dP = [[Fraction(0)] * N for _ in range(N)]
    b_sz = n + 2
    for i in range(b_sz):
        for j in range(b_sz):
            dP[i][b_sz + j] = Xh[i][j]
            dP[b_sz + i][j] = Yh[i][j]

    P_mat = mat_add_frac(P0, dP)
    # Check strict positivity, exact row-stochasticity, exact column-stochasticity
    for i in range(N):
        assert all(P_mat[i][j] > 0 for j in range(N)), "P_mat not strictly positive"
        assert sum(P_mat[i]) == 1, "Row sum != 1"
    for j in range(N):
        assert sum(P_mat[i][j] for i in range(N)) == 1, "Col sum != 1"

    # Check P0 @ dP == 0 and dP @ P0 == 0
    assert all(v == 0 for r in mat_mul_frac(P0, dP) for v in r)
    assert all(v == 0 for r in mat_mul_frac(dP, P0) for v in r)

    # Check exact (1,1)-jet of (I - gamma P)^{-1} in R_2 = Q[X,Y]/((X)^2+(Y)^2):
    # In R_2, (X)^2 = 0 and (Y)^2 = 0, so (I - gamma(P0 + dP))^{-1}_{1,1} = gamma^2 * (dP @ dP)
    dP2 = mat_mul_frac(dP, dP)
    XY_true = mat_mul_frac(X, Y)
    extracted = [[gamma * gamma * dP2[i][j] for j in range(n)] for i in range(n)]
    expected = [[gamma * gamma * XY_true[i][j] for j in range(n)] for i in range(n)]
    assert extracted == expected, f"Doubly-stochastic Bellman jet corrupted XY: {extracted} vs {expected}"

    # 3A(2): symmetric positive-diagonal network with 3n+6 states.
    alpha = Fraction(1, 2)
    N_sym = 3 * (n + 2)
    assert max_entry < Fraction(1, n * n * N_sym)
    G0 = [[Fraction(1, N_sym)] * N_sym for _ in range(N_sym)]
    dG = [[Fraction(0)] * N_sym for _ in range(N_sym)]
    for i in range(b_sz):
        for j in range(b_sz):
            # Block (0, 1) and transpose (1, 0) carry Xh
            dG[i][b_sz + j] = Xh[i][j]
            dG[b_sz + j][i] = Xh[i][j]
            # Block (1, 2) and transpose (2, 1) carry Yh
            dG[b_sz + i][2 * b_sz + j] = Yh[i][j]
            dG[2 * b_sz + j][b_sz + i] = Yh[i][j]
    # Check symmetry G == G^T, positivity, zero row/col sums of dG; block (0, 2) of dG^2 equals Xh Yh, and its leading block equals X Y
    for i in range(N_sym):
        assert sum(dG[i]) == 0
        for j in range(N_sym):
            assert dG[i][j] == dG[j][i]
            assert G0[i][j] + dG[i][j] > 0
    dG2 = mat_mul_frac(dG, dG)
    sym_extracted = [[alpha * alpha * dG2[i][2 * b_sz + j] for j in range(n)] for i in range(n)]
    sym_expected = [[alpha * alpha * XY_true[i][j] for j in range(n)] for i in range(n)]
    assert sym_extracted == sym_expected, "Symmetric positive-diagonal jet mismatch"

    # 3A(3): 3-Player Triangle Potential Game Gibbs Free Energy (1,1,1)-jet in R_3
    # Using the zero-sum embedding X = J0 X_tilde (J0^T J0)^{-1} J0^T for m = n - 1 = 2 (n = 3)
    n_q = 3
    m_q = n_q - 1  # 2
    # J0 in Q^{3 x 2}: columns e_1 - e_3, e_2 - e_3
    J0 = [[Fraction(1), Fraction(0)],
          [Fraction(0), Fraction(1)],
          [Fraction(-1), Fraction(-1)]]
    # J0^T J0 = [[2, 1], [1, 2]], inverse = (1/3) [[2, -1], [-1, 2]]
    JTJ_inv = [[Fraction(2, 3), Fraction(-1, 3)],
               [Fraction(-1, 3), Fraction(2, 3)]]
    R_emb = mat_mul_frac(JTJ_inv, [[J0[r][c] for r in range(n_q)] for c in range(m_q)])  # 2 x 3

    def embed_zero_sum(Mt):
        return mat_mul_frac(mat_mul_frac(J0, Mt), R_emb)

    Xt = [[Fraction(2), Fraction(-1)], [Fraction(3), Fraction(5)]]
    Yt = [[Fraction(-2), Fraction(4)], [Fraction(1), Fraction(-3)]]
    Zt = [[Fraction(7), Fraction(2)], [Fraction(-5), Fraction(1)]]
    Xq, Yq, Zq = embed_zero_sum(Xt), embed_zero_sum(Yt), embed_zero_sum(Zt)
    for Mq in (Xq, Yq, Zq):
        for i in range(n_q):
            assert sum(Mq[i]) == 0
            assert sum(Mq[r][i] for r in range(n_q)) == 0

    # In R_3 = Q[X,Y,Z]/((X)^2+(Y)^2+(Z)^2), exp(beta X_ij) = 1 + beta X_ij exactly!
    beta = Fraction(3, 2)
    # Sum_{i,j,k} (1 + beta X_ij)(1 + beta Y_jk)(1 + beta Z_ki) decomposed by multidegree in (X, Y, Z):
    deg_000 = Fraction(n_q ** 3)
    deg_100 = sum(beta * Xq[i][j] for i in range(n_q) for j in range(n_q) for _ in range(n_q))
    deg_010 = sum(beta * Yq[j][k] for _ in range(n_q) for j in range(n_q) for k in range(n_q))
    deg_001 = sum(beta * Zq[k][i] for i in range(n_q) for _ in range(n_q) for k in range(n_q))
    deg_110 = sum((beta ** 2) * Xq[i][j] * Yq[j][k] for i in range(n_q) for j in range(n_q) for k in range(n_q))
    deg_101 = sum((beta ** 2) * Xq[i][j] * Zq[k][i] for i in range(n_q) for j in range(n_q) for k in range(n_q))
    deg_011 = sum((beta ** 2) * Yq[j][k] * Zq[k][i] for i in range(n_q) for j in range(n_q) for k in range(n_q))
    deg_111 = sum((beta ** 3) * Xq[i][j] * Yq[j][k] * Zq[k][i] for i in range(n_q) for j in range(n_q) for k in range(n_q))

    assert deg_100 == 0 and deg_010 == 0 and deg_001 == 0
    assert deg_110 == 0 and deg_101 == 0 and deg_011 == 0
    # Hence in R_3, ln(Z_Gibbs) = ln(n^3 (1 + u)) with u purely of degree (1,1,1), so u^2 = u^3 = 0!
    f_gibbs_111 = ( Fraction(1) / beta ) * (deg_111 / deg_000)
    tr_tilde = sum(Xt[a][b] * Yt[b][c] * Zt[c][a] for a in range(m_q) for b in range(m_q) for c in range(m_q))
    expected_111 = (beta ** 2) * tr_tilde / Fraction(n_q ** 3)
    if mutant == "mut10_gibbs_wrong_prefactor":
        expected_111 = (beta ** 2) * tr_tilde / Fraction(n_q ** 2)
    assert f_gibbs_111 == expected_111, f"Gibbs (1,1,1)-jet mismatch: {f_gibbs_111} != {expected_111}"
    metrics["thm3_gibbs_n3_jet_exact"] = str(f_gibbs_111)
    return metrics


# ---------------------------------------------------------------------------
# Suite 4: Theorem 4 — Bertrand-Undercut CCE & Hurwicz OTC Market Clearing
# ---------------------------------------------------------------------------

def bertrand_undercut_payoffs(a, q, W, L):
    """Payoff vector (u_0, ..., u_{k-1}) of the k-player Bertrand-Undercut Coordination Game G_{k,q}."""
    k = len(a)
    if len(set(a)) == 1:
        return [Fraction(1)] * k
    # Check if exactly k-1 players play c and one player j plays (c - 1) mod q
    for j in range(k):
        others = [a[i] for i in range(k) if i != j]
        if len(set(others)) == 1:
            c = others[0]
            if a[j] == (c - 1) % q:
                out = [-L] * k
                out[j] = W
                return out
    return [Fraction(0)] * k


def check_suite4(mutant=None):
    metrics = {}
    for k, q in [(3, 6), (4, 8)]:
        W = Fraction(q, 2) - 1
        L = W / Fraction(k - 1)
        all_profiles = list(product(range(q), repeat=k))

        # 1. Social welfare SW(a) == k * 1[consensus] on EVERY profile!
        for a in all_profiles:
            u = bertrand_undercut_payoffs(a, q, W, L)
            sw = sum(u)
            is_cons = (len(set(a)) == 1)
            assert sw == (Fraction(k) if is_cons else Fraction(0))
            # No positive-welfare profile is a pure Nash equilibrium
            if sw > 0:
                c = a[0]
                dev = list(a)
                dev[0] = (c - 1) % q
                u_dev = bertrand_undercut_payoffs(tuple(dev), q, W, L)[0]
                assert u_dev == W > u[0]

        # 2. Uniform consensus mu* = (1/q) D_{[k]}(q) is a strict 0-CCE with SW = k
        for x in range(q):
            dev_pay = Fraction(0)
            for c in range(q):
                prof = [c] * k
                prof[0] = x
                dev_pay += Fraction(1, q) * bertrand_undercut_payoffs(tuple(prof), q, W, L)[0]
            assert dev_pay == (1 + W) / q == Fraction(1, 2) < Fraction(1)

        # 3. Incentive anti-concentration bound on skewed optimal-welfare distribution
        # Skewed consensus weights p_c: test that maximum regret detects concentration > (1+eps)/W
        p_skew = [Fraction(3, 4)] + [Fraction(1, 4 * (q - 1))] * (q - 1)
        # Regret for deviating to x = (0 - 1) mod q = q - 1 against p_skew:
        exp_dev = W * p_skew[0] + 1 * p_skew[-1]
        regret = exp_dev - Fraction(1)
        assert p_skew[0] <= (1 + regret) / W
        if mutant == "mut11_cce_pure_equilibrium":
            # Falsely claim pure consensus (1, 0, ..., 0) is a 0-CCE!
            assert W * Fraction(1) <= Fraction(1)

    # 4. Hurwicz decentralized market-clearing protocol Frobenius cosine bound
    # Exact boundary checks: (p1=1, delta_viol=0) -> gamma^2=1; (p1=1, delta_viol=1) -> gamma^2=1/q (0 bits);
    # For constant acceptance p>0 the lower estimate is p/q and the true cosine squared is 1/q.
    q_h = 16
    # Check the two unequal-rate cases against fixed rational answers.
    cases = [(Fraction(1), Fraction(0), Fraction(1)),
             (Fraction(1), Fraction(1), Fraction(1, 16)),
             (Fraction(1, 2), Fraction(1, 2), Fraction(1, 32)),
             (Fraction(7, 8), Fraction(1, 64), Fraction(49, 71))]
    observed = {}
    for p1, dv, expected in cases:
        gamma_sq = (p1 * p1) / (p1 + dv * (q_h - 1))
        if mutant == "mut12_hurwicz_drop_q_factor":
            gamma_sq = (p1 * p1) / (p1 + dv)
        if mutant == "mut13_zero_perfect" and dv == 0:
            gamma_sq = Fraction(0)
        if mutant == "mut14_zero_unequal" and p1 == Fraction(7, 8):
            gamma_sq = Fraction(0)
        assert gamma_sq == expected, ("clearing", p1, dv, expected)
        observed[p1, dv] = gamma_sq
        if dv == p1:
            inner = q_h**2 * p1
            exact_sq = inner**2 / (q_h**3 * p1**2 * q_h**2)
            assert gamma_sq == p1/q_h and gamma_sq <= exact_sq == Fraction(1, q_h)
    gamma_sq_active = observed[Fraction(7, 8), Fraction(1, 64)]
    assert gamma_sq_active * q_h == Fraction(784, 71)
    bits_per_width = math.log2(float(gamma_sq_active * q_h))
    assert 3.4649625 <= bits_per_width < 3.4649635
    metrics["thm4_hurwicz_q16_bits_per_width"] = f"{bits_per_width:.6f}"
    return metrics


MUTANTS = [
    "mut1_clone_independent",
    "mut2_drop_quality_scale",
    "mut3_ingleton_vamos",
    "mut4_cut_rank_formula",
    "mut5_reverse_triangle_gap",
    "mut6_wrong_divisibility_power",
    "mut7_first_diff_only",
    "mut8_kneser_overclaim",
    "mut9_collide_slack_channels",
    "mut10_gibbs_wrong_prefactor",
    "mut11_cce_pure_equilibrium",
    "mut12_hurwicz_drop_q_factor",
    "mut13_zero_perfect",
    "mut14_zero_unequal",
]


def run_all(mutant=None):
    out = {}
    out.update(check_suite1(mutant))
    out.update(check_suite2(mutant))
    out.update(check_suite3(mutant))
    out.update(check_suite4(mutant))
    return out

def audit_mutants():
    # The unaltered suites run separately. Run each negative control in its
    # own suite only, so an unrelated assertion cannot mask its survival.
    by_suite = ((check_suite1, MUTANTS[:5]), (check_suite2, MUTANTS[5:8]),
                (check_suite3, MUTANTS[8:10]), (check_suite4, MUTANTS[10:]))
    expected_errors = {
        "mut12_hurwicz_drop_q_factor": ("clearing", Fraction(1), Fraction(1), Fraction(1, 16)),
        "mut13_zero_perfect": ("clearing", Fraction(1), Fraction(0), Fraction(1)),
        "mut14_zero_unequal": ("clearing", Fraction(7, 8), Fraction(1, 64), Fraction(49, 71)),
    }
    killed = set()
    for checker, controls in by_suite:
        for name in controls:
            try:
                checker(mutant=name)
            except AssertionError as error:
                if name in expected_errors and error.args != (expected_errors[name],):
                    raise
                killed.add(name)
    return killed


def canonical_payload_sha(metrics_dict):
    blob = json.dumps(metrics_dict, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(blob).hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", action="store_true", help="Run solved base-case positive controls")
    ap.add_argument("--mutate", action="store_true", help="Inject false mathematical mutants (must exit 1 when falsified, or use --verify-mutants)")
    ap.add_argument("--verify-mutants", action="store_true", help="Verify all mutants are killed")
    ap.add_argument("--write", action="store_true", help="Write verify/exact_metrics.json")
    ap.add_argument("--check-metrics", action="store_true", help="Check stored verify/exact_metrics.json hash")
    args = ap.parse_args()

    if args.mutate:
        killed = audit_mutants()
        if len(killed) != len(MUTANTS):
            sys.stderr.write(f"UNCAUGHT MUTANTS: {sorted(set(MUTANTS) - killed)}\n")
            sys.exit(0)  # exit 0 signals a surviving mutation; exit 1 below means every mutation was rejected
        sys.stderr.write(f"MUTANT INJECTED AND KILLED ({len(killed)}/{len(MUTANTS)} false variants rejected).\n")
        sys.exit(1)


    metrics = run_all(mutant=None)
    payload_sha = canonical_payload_sha(metrics)
    metrics_path = Path(__file__).resolve().parent / "exact_metrics.json"

    if args.verify_mutants:
        killed = audit_mutants()
        assert len(killed) == len(MUTANTS), sorted(set(MUTANTS) - killed)
        print(f"MUTATION AUDIT: {len(killed)}/{len(MUTANTS)} lethal mathematical mutations killed.")


    if args.write:
        record = {"metrics": metrics, "payload_sha256": payload_sha}
        metrics_path.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    if args.check_metrics:
        stored = json.loads(metrics_path.read_text(encoding="utf-8"))
        assert stored["payload_sha256"] == payload_sha, "Stored metrics SHA-256 mismatch!"
        assert stored["metrics"] == metrics, "Stored metrics values mismatch!"

    mode = "BASE CONTROLS" if args.base else "ALL 4 SUITES"
    print(f"PRIMARY VERIFIER ({mode}): 4/4 suites verified, payload_sha256={payload_sha[:16]}...")


if __name__ == "__main__":
    main()
