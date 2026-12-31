"""Exact coefficient and threshold checks for the two cyclic remainders."""

from collections import Counter
from fractions import Fraction as F
from math import comb
import sys

if not __debug__:
    raise RuntimeError("No optimized execution")


def coefficients(j, k, imaginary=False):
    # Expected value of (W+v)^j (Wbar+v)^k plus the reflected copy.
    # Keys are (larger power, smaller power, power of the real shift).
    a = Counter()
    for u in range(j + 1):
        for w in range(k + 1):
            n = j + k - u - w
            f = comb(j, u) * comb(k, w)
            if imaginary:
                if u == w:
                    continue
                f *= (1 - (-1) ** n) * (1 if u > w else -1)
            else:
                f *= 1 + (-1) ** n
            if u + w != 1 and f:
                a[max(u, w), min(u, w), n] += f
    return {k: v for k, v in a.items() if v}


def moments():
    assert coefficients(2, 0) == {(2, 0, 0): 2, (0, 0, 2): 2}
    assert coefficients(2, 1) == {(2, 1, 0): 2}
    assert coefficients(2, 1, True) == {(2, 0, 1): 2}
    assert coefficients(4, 0, True) == {(3, 0, 1): 8}
    assert coefficients(3, 1, True) == {(3, 0, 1): 2, (2, 1, 1): 6}


def check(mutant=False):
    moments()
    # Sine lower bounds for the chord comparisons, with z=alpha/2.
    for z, cap, factor in [
        (F(26, 100), F(1, 2), F(1012, 1000)),
        (F(26, 1000), F(1, 20), F(1001, 1000)),
    ]:
        assert 2 * z * (1 - z * z / 6) > cap
        assert factor * (1 - z * z / 6) > 1
    assert (20 * F(85, 1000) * F(1012, 1000)) ** 2 < 3
    assert (40 * F(43, 1000)) ** 2 < 3
    assert 8 * F(22, 7) * F(68, 1000) < F(1732, 1000)
    assert F(1732, 1000) ** 2 < 3
    assert F(86, 100) ** 2 < F(3, 4)
    assert F(104, 1000) ** 2 * 3 > 4 * F(9, 100) ** 2
    # cos(15 degrees)^2 = (2+sqrt(3))/4.
    assert max(F(193, 200) ** 2, F(3, 4) * F(1114, 1000) ** 2) < (2 + F(1732, 1000)) / 4
    for chord, bound, margin in [
        (15, 120, 0),
        (15, 130 if mutant else 124, 90),
        (30, 116, 0),
        (30, 121, 90),
        (50, 115, 0),
    ]:
        a, b, c = [F(x, 1000) for x in (chord, bound, margin)]
        sigma = F(1, 12)
        rhs = F(1001, 1000) ** 2 * (
            b * b * (sigma + F(3, 5) * (F(1, 25) ** 2 - c * c)) / 2 + a * a * sigma / 4
        )
        assert rhs < F(1, 1600), (chord, bound, margin, rhs)
    # Check the derivative of the K bound in z=s^2 on [2/5,1].
    assert 2 * F(68, 1000) < F(1, 6)


def control():
    # Six natural sectors with equal mass. An upright sector and its
    # one-step image saturate the visit bound.
    for i in range(6):
        assert sum((i + k) % 6 == 0 for k in range(6)) == 1
    # The continuous uniform density on a centered interval attains the
    # variance bound. Integrate x^2 in exact arithmetic on both halves.
    for l in [F(1, 2), F(1), F(11, 7)]:
        assert 2 * (l / 2) ** 3 / (3 * l) == l * l / 12
    # The real and reflected third moments of a centered unit circle vanish.
    for j, k in ((2, 0), (2, 1), (4, 0), (3, 1)):
        assert not sum(
            v for (a, b, n), v in coefficients(j, k).items() if a == b and not n
        )


if __name__ == "__main__":
    if sys.argv[1:] == ["--base"]:
        control()
        print("Sectors, an interval and centered circular moments")
    else:
        assert sys.argv[1:] in ([], ["--mutate"])
        check("--mutate" in sys.argv)
        print("Five moment equations and the five displacement tests")
