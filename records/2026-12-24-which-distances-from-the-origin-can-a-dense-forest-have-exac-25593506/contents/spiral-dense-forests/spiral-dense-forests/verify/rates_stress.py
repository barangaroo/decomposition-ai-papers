#!/usr/bin/env python3
"""Stress tests for rates.py (Section 4 of Version 2).

  [1] independent recomputation: the exact minimum and maximum of |x|^2 over a box,
      used by rates.py through the frame-coordinate formula, are recomputed in world
      coordinates (maximum over all 2^d vertices; minimum over the orthogonal
      projections of the origin onto every face of every dimension that land in the face);
  [2] boundary cases: the empty-shell multiset of Section 4.2 is built for g(r) = r^(-1/2),
      d = 2, and its shell counts are checked exactly against both inequalities of the
      class A(g) at random shells, including shells across a dyadic seam; for c = 1/(4 sqrt d)
      the box is checked against the shell at the extreme admissible parameters;
  [3] mutations: corrupted constants or formulas must be rejected by the checks of rates.py;
  [4] python -O is refused by rates.py and rates_stress.py.

Every summary line is printed only after its asserts pass.
"""
import math
import os
import random
import subprocess
import sys
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rates  # noqa: E402


# ------------------------------------------------------------ [1] independent extremes

def world_extremes(u, z, l):
    d = len(z)
    best_max = None
    for signs in product((-1, 1), repeat=d):
        x = [z[j] + sum(F(s) * li / 2 * u[i][j] for i, (s, li) in enumerate(zip(signs, l))) for j in range(d)]
        v = rates.norm2(x)
        best_max = v if best_max is None or v > best_max else best_max
    # minimum: for each face (each coordinate fixed at -l/2, +l/2 or free), project the origin
    best_min = None
    for choice in product((-1, 0, 1), repeat=d):
        # point = z + sum_i t_i u_i, t_i fixed at choice*l_i/2 when choice != 0, free otherwise;
        # minimizing |point|^2 over free t_i (orthonormal frame): t_i = -(z . u_i) - sum_{fixed} 0 = -(z.u_i)
        t = []
        ok = True
        for i, ch in enumerate(choice):
            if ch == 0:
                ti = -rates.dot(z, u[i])
                if not (-l[i] / 2 < ti < l[i] / 2):
                    ok = False
                    break
                t.append(ti)
            else:
                t.append(F(ch) * l[i] / 2)
        if not ok:
            continue
        x = [z[j] + sum(t[i] * u[i][j] for i in range(d)) for j in range(d)]
        v = rates.norm2(x)
        best_min = v if best_min is None or v < best_min else best_min
    return best_min, best_max


def independent(n=600, seed=7):
    rng = random.Random(seed)
    for _ in range(n):
        d = rng.randint(2, 4)
        u, z, l = rates.box_data(d, rng)
        zeta = [rates.dot(z, ui) for ui in u]
        mn, mx = rates.frame_extremes(zeta, l)
        wmn, wmx = world_extremes(u, z, l)
        assert (mn, mx) == (wmn, wmx), (mn, wmn, mx, wmx)
    return n


# ------------------------------------------------------------ [2] boundary cases

def empty_multiset_counts(trials=400, seed=11):
    """Section 4.2 construction for d = 2, g(r) = r^(-1/2) (C_g = sqrt 2 <= 2, c_g = 1)."""
    d, Cg = 2, 2
    M = 8 * Cg
    # use exact g on powers of two R = 4^j so that g(R) = 2^(-j) is rational
    blocks = []
    for j in range(0, 9):
        for R in (F(4) ** j, 2 * F(4) ** j):
            # g(R) = R^(-1/2); for R = 2*4^j take the rational lower value g' = 2^(-j)/sqrt2 rounded down to 2^(-j-1)*1.414
            g = F(1, 2 ** j) if R == F(4) ** j else F(1414, 2000 * 2 ** j)
            n = -(-(M * R) // g)  # ceil(M R / g)
            t = R / n
            m = -(-(t * R ** (d - 1)) // 1)  # ceil(t R^(d-1))
            blocks.append((R, n, t, int(m), g))
    def A_count(a, b):
        """Number of elements in [a, b) (with multiplicity)."""
        tot = 0
        for R, n, t, m, g in blocks:
            if b <= R or a >= 2 * R:
                continue
            # midpoints R + (i + 1/2) t in [a, b)
            lo = max(0, math.ceil((a - R) / t - F(1, 2)))
            hi = min(n - 1, math.ceil((b - R) / t - F(1, 2)) - 1)
            if hi >= lo:
                tot += (hi - lo + 1) * m
        return tot
    rng = random.Random(seed)
    Rmax = blocks[-1][0]
    checked = 0
    for _ in range(trials):
        r = F(rng.randint(2 * 10**4, int(Rmax) * 10**4 // 2), 10**4)
        if rng.random() < 0.25:  # near a dyadic seam
            R = F(2) ** rng.randint(2, int(math.log2(int(Rmax))) - 1)
            r = R - F(rng.randint(0, 1000), 10**5)
        g_r_upper = 1 / rates.isqrt_frac_lower(r, 10**6)  # >= r^(-1/2) = g(r)
        h = g_r_upper + (1 - g_r_upper) * F(rng.randint(0, 1000), 1000)
        if h > 1:
            continue
        cnt_unit = A_count(r, r + 1 + F(1, 10**9))
        cnt_h = A_count(r, r + h)
        C0 = 6 * (1 + 2 * M) * 2 ** (d - 1)  # 6(1+2M/c_g)(r+1)^(d-1) <= C0 r^(d-1) for r >= 2, c_g = 1
        assert cnt_unit <= C0 * r ** (d - 1), (r, cnt_unit)
        assert cnt_h >= F(3, 4) * h * (r / 2) ** (d - 1), (r, h, cnt_h)
        checked += 1
    return checked


def extreme_box():
    # largest admissible t = R (so t <= R), smallest s = R, every d, k: still inside
    n = 0
    for d in range(2, 9):
        for k in range(1, d):
            for R in (F(1), F(2) ** 10):
                t = min(F(1), R)
                assert rates.empty_box_ok(d, k, R, t, R, rates.c_upper(d))
                n += 1
    return n


# ------------------------------------------------------------ [3] mutations

def expect_fail(fn):
    try:
        fn()
    except AssertionError:
        return True
    return False


def mutations():
    res = []

    def m1():  # radial side t instead of c t: the box leaves the vacant shell
        ok, bad = rates.empty_box_trials(n=200, cfun=lambda d: F(4))
        assert bad is None
    res.append(("R1 box radial side 4t", m1))

    def m2():  # Delta <= U/2 instead of 4dU
        done, fails = rates.geometry_trials(n=300, c_delta=F(1, 2))
        assert not fails
    res.append(("R2 Delta<=U/2", m2))

    def m3():  # w <= Delta/2 instead of w <= 2 Delta
        done, fails = rates.geometry_trials(n=300, c_w=F(1, 2))
        assert not fails
    res.append(("R3 w<=Delta/2", m3))

    def m4():  # wrong critical exponent for b_k
        rates.exponent_rows(6, b_exp=lambda d, k: (F(-k, 2 * d - k + 1), F(2, 2 * d - k + 1)))
    res.append(("R4 b_k exponent 1/(2d-k+1)", m4))

    def m5():  # flipped threshold in the power-cost corollary
        rates.power_cost_check(threshold=lambda d, k, g: F(k) / (2 * g) - d - F(k, 2))
    res.append(("R5 power-cost threshold k/(2g)-d-k/2", m5))

    def m6():  # Chernoff constant 1/2 instead of 1/3 in the upper tail
        rates.constants_check(c_up=F(1, 2))
    res.append(("R6 upper-tail constant 1/2", m6))

    def m7():  # lower-tail constant 2/3 instead of 1/2
        rates.constants_check(c_low=F(2, 3))
    res.append(("R7 lower-tail constant 2/3", m7))

    out = []
    for name, fn in res:
        assert expect_fail(fn), f"mutation not rejected: {name}"
        out.append(name)
    return out


def refuses_O():
    here = os.path.dirname(os.path.abspath(__file__))
    for f in ("rates.py", "rates_stress.py"):
        p = subprocess.run([sys.executable, "-B", "-I", "-O", os.path.join(here, f)], capture_output=True, text=True)
        assert p.returncode != 0 and "Verification requires assertions" in p.stderr, f
    return 2


def main():
    n = independent()
    print(f"[1] independent recomputation: box radius extremes agree with world-coordinate enumeration on {n} random boxes (exact)")
    k = empty_multiset_counts()
    e = extreme_box()
    print(f"[2] boundary cases: empty-shell multiset (d=2, g(r)=r^(-1/2)) meets both class inequalities at {k} random shells incl. dyadic seams; box inside the vacant shell at {e} extreme parameter sets")
    names = mutations()
    print(f"[3] mutations: {len(names)}/{len(names)} corruptions rejected: " + "; ".join(names))
    refuses_O()
    print("[4] python -O refused by rates.py and rates_stress.py")
    print("ALL RATE STRESS CHECKS SUCCEEDED")


if __name__ == "__main__":
    main()
