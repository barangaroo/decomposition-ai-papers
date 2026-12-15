"""Independent exact replay of Lemma 9 (regular-simplex contact, five common-centre balls)
in the range 321/1000 <= r <= 2/5 used by Theorem 8.

Written separately from threshold_check.py: it does not use the closed-form box maximum
or any convexity argument. For q in [a, b] it enlarges the box of Section 5 to
[-Lup, Hup]^5 with Hup = 5b - 1 and a rational Lup >= L(r, q) valid for every
r in [max(321/1000, q), 2/5], enumerates every vertex of {u in box : sum u = 0}
(four coordinates at box ends, the fifth determined), and asserts that the largest
sum of squares is < 25a/4. Unresolved intervals are bisected.
Standard-library Python, exact rationals; every acceptance is an assertion."""
from fractions import Fraction as F
from itertools import product
from math import isqrt

R0 = F(321, 1000)
DEN = 10**6

def sqrt_up(x):
    """Rational upper bound for sqrt(x), x >= 0 rational, on the grid 1/DEN."""
    n = x.numerator * DEN * DEN
    d = x.denominator
    k = isqrt(n // d) + 1
    assert F(k, DEN) ** 2 >= x
    return F(k, DEN)

def box_max(H, L):
    """max of sum u_i^2 over u in [-L, H]^5 with sum u = 0 (None if infeasible)."""
    best = None
    for ends in product((-L, H), repeat=4):
        fifth = -sum(ends)
        if -L <= fifth <= H:
            v = sum(e * e for e in ends) + fifth * fifth
            best = v if best is None or v > best else best
    return best

def check():
    assert __debug__, "run without -O"
    lo, hi = F(1, 5), F(2, 5)          # q < 1/5 is impossible (all u_i < 0); q <= r <= 2/5
    stack, leaves, depth_max = [(lo, hi, 0)], 0, 0
    while stack:
        a, b, depth = stack.pop()
        r0 = max(R0, a)                # L(r,q) decreases in r and in q (1 - r - q >= 0)
        assert 1 - r0 - a >= 0
        L = sqrt_up(5 * (1 - r0 - a) ** 2 / (4 * r0))
        H = 5 * b - 1
        assert H >= 0 and L > 0
        m = box_max(H, L)
        if m is not None and m < 25 * a / 4:
            leaves += 1
            depth_max = max(depth_max, depth)
            continue
        assert depth < 40, ("unresolved", a, b)
        mid = (a + b) / 2
        stack += [(a, mid, depth + 1), (mid, b, depth + 1)]
    print(f"Lemma 9 replay for 321/1000 <= r <= 2/5: {leaves} q-intervals closed, max depth {depth_max}")

if __name__ == "__main__":
    check()
