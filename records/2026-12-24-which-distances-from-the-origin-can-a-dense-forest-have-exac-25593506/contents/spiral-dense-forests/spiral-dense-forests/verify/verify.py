#!/usr/bin/env python3
"""Companion checks for "Which distances from the origin can a dense forest have?
An exact criterion in all dimensions d >= 2".

The theorems are proved on paper. This script checks, for the stated finite
ranges, the elementary statements the proofs use:

  [1] spiral radii n^(1/d): A((0,R]) = floor(R^d) and the shell bounds used in
      Corollary 3 (spiral radii), exact integer/rational arithmetic, d = 2..DMAX, r <= RMAX;
  [2] lemma on disjoint index classes I_k: by exhaustion, k <= KMAX;
  [3] lemma: grids see long segments: exact rational arithmetic on random
      segments with rational endpoints, d = 2..4;
  [4] lemma on lattice points in thin shells: floating-point sanity check for
      Z^2 and Z^3 (labelled; not part of any proof);
  [5] Figure 1(b): every drawn point lies on its circle |x| = sqrt(n) and each n
      is used once (floating point, tolerance 1e-9).

It does not check the proofs. Every summary line is printed only after the
asserts of its block pass.
"""
import math
import os
import random
import sys
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

DMAX, RMAX, KMAX, GRIDSEGS = 6, 60, 8, 3000


def icount_le(x, d):
    """#{n >= 1 : n <= x^d} for rational x >= 0, exactly: floor(x^d)."""
    v = x ** d
    return v.numerator // v.denominator


def icount_lt(x, d):
    """#{n >= 1 : n < x^d} for rational x > 0, exactly."""
    v = x ** d
    q, r = divmod(v.numerator, v.denominator)
    return q if r else q - 1


def shell(r, h, d):
    """A([r, r+h)) for A = {n^(1/d)}: #{n : r^d <= n < (r+h)^d}."""
    return icount_lt(r + h, d) - icount_lt(r, d)


def check_spiral():
    n_checks = 0
    for d in range(2, DMAX + 1):
        for R in range(1, RMAX + 1):
            assert icount_le(F(R), d) == R ** d
            n_checks += 1
        for num in range(4, 4 * RMAX + 1):
            r = F(num, 4)
            for h in (F(1, 8), F(1, 2), F(1)):
                a = shell(r, h, d)
                exact = (r + h) ** d - r ** d
                assert abs(a - exact) <= 1, (d, r, h)
                n_checks += 1
            # (U2) with C = d 2^(d-1) + 1 for r >= 1, closed shell [r, r+1]
            closed = icount_le(r + 1, d) - icount_lt(r, d)
            assert closed <= (d * 2 ** (d - 1) + 1) * r ** (d - 1)
            # (U3) with c(h) = d h / 2 once d h r^(d-1) / 2 >= 1
            for h in (F(1, 8), F(1, 2), F(1)):
                if d * h * r ** (d - 1) / 2 >= 1:
                    assert shell(r, h, d) >= d * h * r ** (d - 1) / 2
            n_checks += 1
    return n_checks


def check_reserve(kmax=KMAX, modshift=0):
    """modshift > 0 is used only by stress.py to corrupt the class (modulus 2^(k+modshift))."""
    n_checks = 0
    for k in range(1, kmax + 1):
        m2 = 2 ** (k + modshift)
        for start in range(1, 2 ** (k + 1) + 1):
            cnt = 0
            for m in range(1, 4 * m2 + 1):
                n = start + m - 1
                if n % m2 == m2 // 2:
                    cnt += 1
                assert cnt >= F(m, 2 ** k) - 1
                n_checks += 1
    for n in range(1, 2 ** 14 if modshift == 0 else 1):
        ks = [k for k in range(1, 16) if n % 2 ** k == 2 ** (k - 1)]
        assert len(ks) == 1          # the classes I_k partition the positive integers
    return n_checks


def check_grid(rng, spacing=1, grids=None, nsegs=GRIDSEGS):
    """Grid lemma with a = 1, B = 3 (rational); exact squared distances.
    spacing > 1 or grids (a subset of coordinates) are used only by stress.py to corrupt the grids."""
    n_checks = 0
    a, B = F(1), F(3)
    for d in (2, 3, 4):
        for _ in range(nsegs // 3):
            p = [F(rng.randint(-400, 400), 7) for _ in range(d)]
            v = [F(rng.randint(-50, 50), 11) for _ in range(d)]
            if all(x == 0 for x in v):
                continue
            # scale v so that |v|^2 >= 9 d B^2 (length at least 3 sqrt(d) B)
            L2 = sum(x * x for x in v)
            s = 1
            while L2 * s * s < 9 * d * B * B:
                s += 1
            v = [x * s for x in v]
            q = [p[i] + v[i] for i in range(d)]
            assert sum(x * x for x in v) >= 9 * d * B * B
            # some coordinate has displacement >= 3B
            allowed = range(d) if grids is None else [j for j in grids if j < d]
            i = max(allowed, key=lambda j: abs(v[j]))
            if grids is None:
                assert abs(v[i]) >= 3 * B
            lo, hi = sorted((p[i], q[i]))
            j = math.floor(lo / B) + 1
            assert lo < j * B < hi                  # crossing in the open segment
            t = (j * B - p[i]) / v[i]
            assert 0 < t < 1
            x = [p[m] + t * v[m] for m in range(d)]
            g = [x[m] if m == i else spacing * a * round(x[m] / (spacing * a)) for m in range(d)]
            dist2 = sum((x[m] - g[m]) ** 2 for m in range(d))
            assert dist2 <= (d - 1) * a * a / 4
            n_checks += 1
    return n_checks


def count_ball_lt(N2, d):
    """#{x in Z^d : |x|^2 < N2} for an integer N2 >= 1, by columns with isqrt (exact)."""
    def col(m):                      # #{y in Z : y^2 < m}
        if m <= 0:
            return 0
        t = math.isqrt(m - 1)
        return 2 * t + 1
    if d == 2:
        R = math.isqrt(N2) + 1
        return sum(col(N2 - x * x) for x in range(-R, R + 1))
    R = math.isqrt(N2) + 1
    return sum(col(N2 - x * x - y * y) for x in range(-R, R + 1) for y in range(-R, R + 1))


def check_shell_lattice():
    """Floating-point comparison for the thin-shell lemma in Z^2 and Z^3 (a sanity check, not a proof).

    Counts are exact integers; only the comparison with d*omega_d*h*r^(d-1) is in floating point.
    Shells use integer r and h = 1, so |x|^2 ranges over [r^2, (r+1)^2)."""
    out = []
    for d, rs in ((2, (1000, 4000, 16000)), (3, (100, 200, 400))):
        wd = math.pi if d == 2 else 4 * math.pi / 3
        for r in rs:
            cnt = count_ball_lt((r + 1) ** 2, d) - count_ball_lt(r * r, d)
            ratio = cnt / (d * wd * r ** (d - 1))
            assert abs(ratio - 1) < 0.03, (d, r, ratio)
            out.append(f"d={d} r={r}: {ratio:.4f}")
    return out


def check_figure():
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, "..", "paper", "figures"))
    import make_figs
    assigned, filled = make_figs.one_scale()
    ns = [n for n, _, _ in assigned] + [n for n, _, _ in filled]
    assert sorted(ns) == list(range(1, make_figs.N + 1))
    for n, x, y in assigned + filled:
        assert abs(math.hypot(x, y) - math.sqrt(n)) < 1e-9
    return len(assigned), len(filled)


def main():
    rng = random.Random(20261215)
    n1 = check_spiral()
    print(f"[1] spiral radii: counts floor(R^d) and shell bounds hold, d=2..{DMAX}, r<={RMAX} ({n1} exact checks)")
    n2 = check_reserve()
    print(f"[2] index-class lemma: classes disjoint, window bound holds for k<={KMAX} ({n2} exact checks)")
    n3 = check_grid(rng)
    print(f"[3] grid lemma: {n3} random rational segments, d=2..4, each within sqrt(d-1)a/2 of the grids (exact)")
    r4 = check_shell_lattice()
    print("[4] thin-shell lemma, sanity check (floating point, not a proof): count/prediction " + "; ".join(r4))
    na, nf = check_figure()
    print(f"[5] Figure 1(b): {na} grid points and {nf} filled points, all on their circles, each n used once")
    print("ALL CHECKS SUCCEEDED")


if __name__ == "__main__":
    main()
