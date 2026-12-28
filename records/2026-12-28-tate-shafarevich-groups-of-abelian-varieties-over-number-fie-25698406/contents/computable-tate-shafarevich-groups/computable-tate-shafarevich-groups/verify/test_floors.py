"""Adversarial check for the all-larger-values rule in Appendix E of the paper.

The independent inequalities use factorials and integral powers. For testing
a corrupted threshold we exhibit a specific parameter where the sum exceeds one.
"""

from fractions import Fraction as Q
from math import ceil, factorial
from random import Random

from floors import log_floor_exponent

if not __debug__:
    raise SystemExit("Refusing -O.")


def dominates_power(t, value):
    """2^t > value without expanding 2^t."""
    return (value.numerator // value.denominator).bit_length() <= t


def certify(terms, t):
    # Retain the exact constant part before dividing the remaining budget.
    assert isinstance(t, int) and t >= 2
    constant = sum(c for c, *powers in terms if not any(powers))
    items = [(c, *powers) for c, *powers in terms if c and any(powers)]
    assert constant < 1
    for c, a, b, j in items:
        q = Q(c) * len(items) / (1 - constant)
        assert q > 0
        if a < 0:
            # exp(|a| L) >= (|a| L)^n/n!, L >= 2^t, log L in [1,L].
            n = ceil(max(0, b) + max(0, j)) + 1
            assert dominates_power(t, factorial(n) * q / Q(-a) ** n)
        elif a == 0 and b < 0 and j > 0:
            # exp(|b| x) >= (|b| x)^n/n!, x = log L >= 2t/3.
            n = ceil(j) + 1
            assert Q(-b) ** n * 2 * t > 3 * factorial(n) * q
        else:
            assert a == 0 and b <= 0 and j <= 0 and (b or j)
            # Integral powers after clearing the fractional exponent.
            exponent = Q(-b or -j)
            right = q**exponent.denominator
            if b:
                assert dominates_power(t * exponent.numerator, right)
            else:
                assert Q(2 * t, 3) ** exponent.numerator > right


def expected_error(terms, error=ValueError):
    try:
        log_floor_exponent(terms)
    except error:
        return
    raise AssertionError(("accepted unsound input", terms))


def exercise():
    for terms in (
        [],
        [(0, 1, 7, 4)],
        [(Q(36, 37), 0, 0, 0)],
        [(3, -1, 0, 0)],
        [(64, 0, Q(-1, 8), 0)],
        [(3, 0, -1, 2)],
        [(Q(7, 5), 0, 0, Q(-1, 3))],
        [(3, 0, Q(-1, 2), Q(1, 2)), (2, -1, 0, Q(3, 2))],
    ):
        certify(terms, log_floor_exponent(terms))
    # The mutated cutoff t=2 fails for every L in [4,8] with c=64.
    # In particular 64 L^(-1/8) >= 64/8 > 1 on that interval.
    try:
        certify([(64, 0, Q(-1, 8), 0)], 2)
    except AssertionError:
        pass
    else:
        raise AssertionError("Did not detect an insufficient floor")
    for bad in (
        [(1, 0, 0, 0)],
        [(Q(1, 3), 0, 0, 0), (Q(2, 3), 0, 0, 0)],
        [(Q(1, 10**50), Q(1, 101), -(10**4), 0)],
        [(1, 0, Q(1, 2), -300)],
        [(1, 0, 0, Q(1, 300))],
        [(-1, -2, -3, -4)],
    ):
        expected_error(bad)
    expected_error([(0.5, -1, 0, 0)], TypeError)

    # The exact coefficients shown here are stress inputs. No assignment
    # estimates the actual geometric constants of a particular variety.
    for g in (1, 2, 3, 8, 101, 997):
        inv = Q(1, g)
        a = 1000 * (g + 1)
        c = 10**4 * a
        b = 10 * c
        envelope = Q(3, 5) - Q(9, 50) * inv
        for mesh in (inv / 20, inv / 8):
            growth = [
                (2**500, 2 * mesh - envelope, 5, 0),
                (13, Q(3, 5) - Q(2, 5) * inv + 2 * mesh - envelope, 5, 0),
                (7, 201 - 2 * b + 2 * mesh - envelope, 5, 0),
                (3, a + c - b // 2 - envelope, 0, 0),
                (5**600, -envelope, 6, 0),
            ]
            if mesh == inv / 8:
                expected_error(growth)
            else:
                certify(growth, log_floor_exponent(growth))
        # Coarse bin escape, rare-event defect, root mean square remainder.
        for terms in (
            [(g, -Q(7, 200) * inv, 95, 0)],
            [(40 * g, -Q(3, 5), 5, 0)],
            [(2**5000, 0, Q(-3, 8), Q(1, 2)), (Q(7, 8), 0, 0, 0)],
        ):
            certify(terms, log_floor_exponent(terms))

    rng = Random(113)
    for _ in range(1000):
        terms = [(Q(rng.randrange(32), 32), 0, 0, 0)]
        for _ in range(rng.randrange(1, 12)):
            i = rng.randrange(3)
            powers = [Q(0)] * i + [Q(-rng.randint(1, 7), rng.randint(1, 9))]
            powers.extend(
                Q(rng.randint(-16, 16), rng.randint(1, 5)) for _ in range(2 - i)
            )
            terms.append((Q(rng.getrandbits(80) + 1, rng.randint(1, 30)), *powers))
        certify(terms, log_floor_exponent(terms))
    print("All floor certificates accepted. Growing terms and corrupt floor rejected.")


if __name__ == "__main__":
    exercise()
