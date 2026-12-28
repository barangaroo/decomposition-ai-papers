"""Exact checks of the cost comparison and terminal contradiction."""

import argparse
from fractions import Fraction as Q

from bound import outer_exponent, schedule

if not __debug__:
    raise SystemExit("Refusing optimized execution.")


def positive_on_dimensions(c0, c1=0):
    """c0 + c1/g > 0 for all g >= 1, including the limit when c0 > 0."""
    # After multiplication by g, expand at g = 1 + v, where v >= 0.
    assert c0 >= 0 and c0 + c1 > 0, ("power saving lost", c0, c1)


def check_powers(mutate):
    # Each pair is the P exponent c0 + c1/g, before absorption of logarithms.
    envelope = Q(3, 5), -Q(18, 100)
    mesh = Q(1, 8) if mutate else Q(1, 20)
    for c0, c1 in (
        (0, 2 * mesh),
        (Q(3, 5), 2 * mesh - Q(2, 5)),
        (0, 0),
    ):
        positive_on_dimensions(envelope[0] - c0, envelope[1] - c1)
    # Conditioning and a cost threshold based on raising to 6g.
    positive_on_dimensions(Q(1) - Q(2, 5) - envelope[0], -envelope[1] - Q(1, 6))
    # Bin diameter savings, replacing 1/g^2 by 1/g.
    assert mesh - Q(1, 200) - Q(1, 100) >= Q(35, 1000)
    # After removing the weighted involvement cost P^A, for all g >= 1.
    positive_on_dimensions(1000 - 600, 1000 - 204)
    # A-units for ordinary, formal, and correction estimates.
    a, c, b = 1, 10**4, 10**5
    assert b > 2 * (a + c) and 2 * b > c + 200 * a
    assert c // 2 > 200 * a + 1000 * a
    assert 180 * a > 2 * 80 * a and 80 * a > 2 * 21 * a
    assert 20 * a > 2 * 8 * a and 21 * a - 17 * a == 4 * a
    # m_0, ordinary heights and the arithmetic exponent for g = 1 are worst.
    assert (2 * 30001 + 1) * 2 < 3 * (2 * 10**8)
    print("Uniform exponent checks passed.")


def check_instance(g, degree, cost, shift):
    w = schedule(g, degree)
    eta = Q(1, w.u)
    assert w.u == 25 * degree * (4 * w.c0) * w.k
    assert w.copies * eta**2 > 64
    assert 4 * w.k / Q(w.cutoff) < eta / 8
    # Each cost term is < 1/R under the thresholds in Appendix E of the paper.
    r = w.cost_scale
    assert 32 * cost * Q(1, 32 * r * (cost + 1)) < Q(1, r)
    assert shift * Q(1, r * (shift + 1)) / (20 * w.c0) < Q(1, r)
    assert Q(1, 5 * r) < Q(1, r)
    assert w.k * w.cutoff * Q(4, r) == eta / 8
    # The root, clipping, and cost allowances leave half the signal.
    assert eta - eta / 4 - eta / 8 - eta / 8 == eta / 2
    assert Q(200 * g * w.k, 400 * g * w.k * w.u) == eta / 2
    # Exercise the actual compressed output, alternating the dominant log floor.
    for log_floor, p_floor, s_floor in ((1, 1, 1), (1 << 14_000_400, 3, 7)):
        e = outer_exponent(
            g,
            degree,
            cost=cost,
            shift=shift,
            log_floor=log_floor,
            p_floor=p_floor,
            s_floor=s_floor,
        )
        m, rem = divmod(e, 102)
        assert rem == 0
        assert m >= 2 * max(log_floor, (r * (shift + 1)) ** 8, 1000 * g, 10**10)
        assert m >> 14_000_000 >= 8 * (w.r0 + 2 * w.c0 + 2)
        assert m >= max(p_floor.bit_length(), s_floor.bit_length())
        assert m > 104 + 101 * (64 * degree).bit_length()
        assert m >= 6 * g * (32 * r * (cost + 1)).bit_length()
        assert m >= max((400 * g * w.k * w.u).bit_length(), r.bit_length())
    print("Terminal inequalities", (g, degree), "outer exponent bits", e.bit_length())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--base", action="store_true")
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    check_instance(1, 1, 1, 1)
    if not args.base:
        check_powers(args.mutate)
        check_instance(2, 24, 123456789, 2**50)
        check_instance(101, 60, 2**1700 - 1, 10**100)
