"""Second exact check of floor(theta(C_9)^m) for m = 4, 5, 6 (361, 1575, 6870).

theta(C_9) = 9c/(1+c) with c = cos(pi/9), the largest root of 8x^3 - 6x - 1 (since cos 3t = 1/2).
The root is isolated by rational bisection; theta is increasing in c. Standard library only.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from fractions import Fraction as F


def main():
    f = lambda x: 8 * x ** 3 - 6 * x - 1
    lo, hi = F(9, 10), F(1)
    assert f(lo) < 0 < f(hi)          # f is increasing on [9/10, 1] (f' = 24x^2 - 6 > 0)
    for _ in range(200):
        m = (lo + hi) / 2
        if f(m) < 0:
            lo = m
        else:
            hi = m
    for power, expected in ((4, 361), (5, 1575), (6, 6870)):
        a = (9 * lo / (1 + lo)) ** power
        b = (9 * hi / (1 + hi)) ** power
        assert a.numerator // a.denominator == b.numerator // b.denominator == expected
        print("floor(theta(C_9)^%d) = %d" % (power, expected))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    main()
