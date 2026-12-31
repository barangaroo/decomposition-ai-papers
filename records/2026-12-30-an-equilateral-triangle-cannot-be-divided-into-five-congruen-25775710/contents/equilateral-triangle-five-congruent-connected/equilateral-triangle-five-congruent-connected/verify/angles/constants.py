
"""Rational checks of the elementary comparisons in GEOMETRY.md."""

import argparse
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("checks require normal assertion semantics")


def main():
    parser = argparse.ArgumentParser()
    g = parser.add_mutually_exclusive_group()
    g.add_argument("--base", action="store_true")
    g.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    # With a common edge, the intersection of the two sectors of angles
    # 30 and 60 degrees is a right triangle on the given hypotenuse.
    # Let the hypotenuse run from (0,0) to (D,0) in the ordinary plane,
    # with each vertical coordinate represented by its value / sqrt(3).
    d = F(3, 4)
    x, y = d * 3 / 4, d / 4
    assert x == 3 * y and x + y == d
    assert x * (d - x) == 3 * y * y
    assert d * y / 2 == d * d / 8
    if args.base:
        print("right triangle base case passed")
        return
    lower = F(433, 250)
    assert lower**2 < 3
    assert F(3, 4) < 6 - 3 * lower < F(9, 10) ** 2
    # cos(22.5)^2 = (2+sqrt(2))/4, cos(15)^2 = (2+sqrt(3))/4
    assert F(7, 5) ** 2 < 2
    assert (2 + F(7, 5)) / 4 > F(9, 10) ** 2
    assert (2 + lower) / 4 > F(20, 21) ** 2
    assert 4 < 3 * F(7, 6) ** 2
    diameter_bound = F(1) if args.mutate else F(9, 10)
    assert diameter_bound * (F(7, 6) + F(21, 20)) < 2
    assert F(2, 5) > F(1, 2) ** 2
    assert 4 > 45 * (1 - F(351, 500)) ** 2
    assert F(5, 3) - lower / (2 * F(22, 7)) < F(1393, 1000)
    print("strip length, centroid and variance bounds passed")


if __name__ == "__main__":
    main()
