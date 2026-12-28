"""Flex fields of the Fermat and Selmer cubics. Local calculation over Q."""

import argparse
from fractions import Fraction
from itertools import product
from math import prod

if not __debug__:
    raise SystemExit("Refusing -O.")


def val(n, q):
    assert n
    v = 0
    while n % q == 0:
        n //= q
        v += 1
    return v


def check(base=False, mutate=False):
    # The flexes of a diagonal cubic are given by setting one coordinate to
    # zero. Adjoin the three cube roots of each of two coefficient ratios.
    a, b, c = (1, 1, 1) if base else (3, 4, 5)
    r, s = a**2 * b, a**2 * c
    primes = 2, 3, 5
    # Over Q(zeta_3) a rational cube class stays nontrivial by norm.
    orbit = {
        tuple(val(r**i * s**j, q) % 3 for q in primes)
        for i, j in product(range(3), repeat=2)
    }
    degree = 2 * len(orbit)
    assert degree == (2 if base else 18)
    diff = {}
    for q in (2, 5):
        # Roots of units have unramified splitting fields at q != 3.
        e = 3 if any(row[primes.index(q)] for row in orbit) else 1
        diff[q] = Fraction(e - 1, e)
    if base:
        diff[3] = Fraction(1, 2)
    else:
        # 4/5 is a local cube at 3. The cubic part is Q_3(u), u^3 = 6.
        assert b * pow(c, -1, 9) % 9 in (1, 8)
        assert r == 6**2 and val(6, 3) == 1
        # Eisenstein polynomial, derivative 3*u^2. Then a tame quadratic.
        diff[3] = Fraction(3 + 2, 3) + Fraction(1, 6)
    # The incorrect control applies the tame estimate at the period prime.
    assert all(d < 1 for q, d in diff.items() if mutate or q != 3), (
        "wild prime included"
    )
    assert all(d <= 1 + val(degree, q) for q, d in diff.items())
    powers = {q: d * degree for q, d in diff.items()}
    assert all(v.denominator == 1 for v in powers.values())
    disc = prod(q ** int(v) for q, v in powers.items())
    assert disc == (3 if base else 2**12 * 3**33 * 5**12)
    print((a, b, c), "degree", degree, "normalized different", diff, "abs disc", disc)


if __name__ == "__main__":
    options = argparse.ArgumentParser()
    options.add_argument("--base", action="store_true")
    options.add_argument("--mutate", action="store_true")
    args = options.parse_args()
    check(args.base, args.mutate)
