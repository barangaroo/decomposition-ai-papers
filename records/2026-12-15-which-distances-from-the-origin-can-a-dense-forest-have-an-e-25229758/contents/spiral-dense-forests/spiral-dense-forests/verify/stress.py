#!/usr/bin/env python3
"""Stress file for verify.py: tries to break the checks.

  [1] independent recomputation: shell counts of the spiral radii by enumerating
      n and comparing n*q^d with p^d in integers, against verify.shell();
  [2] boundary and excluded cases named in the paper:
      - dimension one: lattice counts in thin "shells" of Z do not converge;
      - radii 1/n: infinitely many below 1, so (U1) fails;
      - radii n^(1/(d-1)): shell counts are o(r^(d-1)), so (R2) fails;
      - radii floor(n^(1/d)): shells strictly between integers are empty, so (R2) fails;
  [3] mutations: each corrupted input must make a check of verify.py fail;
  [4] python -O refusal of both scripts.
Every summary line is printed only after its asserts pass.
"""
import math
import os
import random
import subprocess
import sys
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify  # noqa: E402


def enum_shell(r, h, d):
    """#{n : r <= n^(1/d) < r+h} by enumeration with integer comparisons."""
    lo, hi = r, r + h
    nmax = int(hi ** d) + 2
    cnt = 0
    for n in range(1, nmax + 1):
        # n^(1/d) >= lo  <=>  n * lo.den^d >= lo.num^d ; similarly for hi
        ge_lo = n * lo.denominator ** d >= lo.numerator ** d
        lt_hi = n * hi.denominator ** d < hi.numerator ** d
        cnt += ge_lo and lt_hi
    return cnt


def independent():
    k = 0
    for d, top in ((2, 120), (3, 60), (4, 24)):
        for num in range(1, top + 1):
            r = F(num, 3)
            for h in (F(1, 7), F(2, 5), F(1)):
                assert enum_shell(r, h, d) == verify.shell(r, h, d)
                k += 1
    return k


def boundary():
    # dimension one: Z in the "shell" r <= |x| < r + 1/2 has 2 points for integer r, 0 for r = m + 1/2
    vals = set()
    for r2 in range(2, 400):
        r = F(r2, 2)
        cnt = sum(1 for x in range(-300, 301) if r <= abs(x) < r + F(1, 2))
        vals.add(cnt)
    assert vals == {0, 2}          # oscillates: no limit of the form rho * c * h
    # radii 1/n: N of them lie in (0, 1] for every truncation N, so A((0,1]) is infinite
    for N in (10, 100, 1000):
        assert sum(1 for n in range(1, N + 1) if F(1, n) <= 1) == N
    # radii n^(1/(d-1)): shell [r, r+1/2) count / r^(d-1) -> 0
    for d in (3, 4):
        ratios = []
        for r in (10, 40, 160):
            rr = F(r)
            c = verify.icount_lt(rr + F(1, 2), d - 1) - verify.icount_lt(rr, d - 1)
            ratios.append(c / r ** (d - 1))
        assert ratios[0] > ratios[1] > ratios[2] and ratios[2] < 0.05
    # radii floor(n^(1/d)): ball counts (floor(R)+1)^d - 1, asymptotic to but not equal to the
    # spiral's floor(R^d); every radius is an integer, so the shell [m + 1/4, m + 3/4) is empty
    # while the spiral shell there is not
    def iroot(n, d):
        m = int(round(n ** (1.0 / d)))
        while m ** d > n:
            m -= 1
        while (m + 1) ** d <= n:
            m += 1
        return m
    for d in (2, 3):
        radii = [iroot(n, d) for n in range(1, 30 ** d)]
        for R in (F(1), F(103, 10), F(25)):
            ball = sum(1 for x in radii if x <= R)
            assert ball == (math.floor(R) + 1) ** d - 1
            assert ball != verify.icount_le(R, d)          # not the spiral's floor(R^d)
        assert sum(1 for x in radii if x <= 25) / 25 ** d < 1.2   # same leading order
        for m in range(2, 29):
            lo, hi = F(4 * m + 1, 4), F(4 * m + 3, 4)
            assert sum(1 for x in radii if lo <= x < hi) == 0
            assert verify.shell(lo, F(1, 2), d) > 0
    return True


def expect_fail(fn):
    try:
        fn()
    except AssertionError:
        return True
    return False


def mutations():
    results = []
    # M1-M3 corrupt the inputs of verify.py's own checks, which must then fail.
    # M1: index class of density 2^-(k+1) instead of 2^-k
    results.append(("M1 sparser index class (verify.check_reserve)",
                    expect_fail(lambda: verify.check_reserve(kmax=6, modshift=1))))
    # M2: grid points spaced 2a instead of a along the lines
    results.append(("M2 grid spacing doubled (verify.check_grid)",
                    expect_fail(lambda: verify.check_grid(random.Random(7), spacing=2, nsegs=600))))
    # M3: only the first of the d grids is kept
    results.append(("M3 grids dropped (verify.check_grid)",
                    expect_fail(lambda: verify.check_grid(random.Random(8), grids=[0], nsegs=600))))

    # M4: (U2) with the constant divided by 4 fails
    def m4():
        for d in (2, 3):
            for num in range(4, 200):
                r = F(num, 4)
                closed = verify.icount_le(r + 1, d) - verify.icount_lt(r, d)
                assert closed <= (d * 2 ** (d - 1) + 1) * r ** (d - 1) / 4
    results.append(("M4 weakened (U2) constant", expect_fail(m4)))

    # M5: (U3) claimed with c(h) = 2 d h instead of d h / 2
    def m5():
        for d in (2, 3):
            for num in range(40, 200):
                r = F(num, 4)
                assert verify.shell(r, F(1, 2), d) >= 2 * d * F(1, 2) * r ** (d - 1)
    results.append(("M5 strengthened (U3) constant", expect_fail(m5)))

    # M6: a figure point moved off its circle is caught
    def m6():
        sys.path.insert(0, os.path.join(HERE, "..", "paper", "figures"))
        import make_figs
        assigned, filled = make_figs.one_scale()
        n, x, y = assigned[0]
        assigned[0] = (n, x * 1.001, y * 1.001)   # radius scaled by 1.001
        for n, x, y in assigned + filled:
            assert abs(math.hypot(x, y) - math.sqrt(n)) < 1e-9
    results.append(("M6 figure point off its circle", expect_fail(m6)))

    # M7: a figure index used twice is caught
    def m7():
        sys.path.insert(0, os.path.join(HERE, "..", "paper", "figures"))
        import make_figs
        assigned, filled = make_figs.one_scale()
        filled[0] = (assigned[0][0],) + filled[0][1:]
        ns = [n for n, _, _ in assigned] + [n for n, _, _ in filled]
        assert sorted(ns) == list(range(1, make_figs.N + 1))
    results.append(("M7 figure index reused", expect_fail(m7)))
    return results


def refuses_O():
    for f in ("verify.py", "stress.py"):
        r = subprocess.run([sys.executable, "-O", os.path.join(HERE, f)], capture_output=True, text=True)
        assert r.returncode != 0 and "Verification requires assertions" in r.stderr, f
    return True


def main():
    k = independent()
    print(f"[1] independent recount: {k} spiral shell counts agree with verify.shell (exact)")
    assert boundary()
    print("[2] boundary cases: d=1 counts oscillate; radii 1/n break (U1); n^(1/(d-1)) and floor(n^(1/d)) break (R2); floor(n^(1/d)) ball counts differ from floor(R^d)")
    res = mutations()
    for name, ok in res:
        assert ok, name
    print(f"[3] mutations: {len(res)}/{len(res)} corruptions rejected: " + "; ".join(n for n, _ in res))
    assert refuses_O()
    print("[4] python -O refused by verify.py and stress.py")
    print("ALL STRESS CHECKS SUCCEEDED")


if __name__ == "__main__":
    main()
