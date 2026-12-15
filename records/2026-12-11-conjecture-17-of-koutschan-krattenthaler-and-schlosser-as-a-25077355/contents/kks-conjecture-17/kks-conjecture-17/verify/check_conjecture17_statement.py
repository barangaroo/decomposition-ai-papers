#!/usr/bin/env python3
"""Exact check of the STATEMENT of Conjecture 17 of Koutschan, Krattenthaler and Schlosser
(arXiv:2401.08481v1) for small n.

For 1 <= n <= N it computes Pol_n(x) from its definition in equation (8.10) at integer
points x = 1, 2, ..., and checks the conjectured third-order recurrence at those points.
For fixed n the left-hand side of the recurrence is a polynomial in x of degree at most
2n + 4 (Pol_n has degree 2n - 2 by Theorem 16 of the source), so agreement at more than
2n + 4 points proves the recurrence for that n as an identity in x. The three initial
polynomials are checked the same way.

It checks the statement for n <= N only. It does not check the proof for general n.
Python standard library only.
"""
import argparse
import sys
from fractions import Fraction
from math import factorial

from exact_common import binom, det


def rising(a, k):
    out = Fraction(1)
    for t in range(k):
        out *= a + t
    return out


def pol(n, x, cache={}):
    """Pol_n(x) at a positive integer x, from equation (8.10)."""
    if (n, x) not in cache:
        d = det([[4 ** i * binom(x + i + 2 * j + 3, 2 * j + 3) + binom(x - i + 2 * j + 3, 2 * j + 3)
                  for j in range(n)] for i in range(n)])
        const = Fraction(2 * 6 ** (n * (n - 1) // 2))
        for i in range(n):
            const *= Fraction(factorial(i), factorial(2 * i + 3))
        lin = Fraction((x + 2) * (x + 3))
        for i in range(n):
            lin *= rising(x + 3 * i + 1, n - i)
        cache[(n, x)] = d / (const * lin)
    return cache[(n, x)]


def recurrence(n, x, mutate=False):
    c2 = -2 * (18 * n ** 2 + 9 * n * x + 72 * n - 3 * x ** 2 - 3 * x + 49)
    c1 = (135 * n ** 4 + 108 * n ** 3 * x + 810 * n ** 3 - 54 * n ** 2 * x ** 2 + 108 * n ** 2 * x
          + 1395 * n ** 2 - 52 * n * x ** 3 - 510 * n * x ** 2 - 1100 * n * x + 120 * n
          - 9 * x ** 4 - 152 * x ** 3 - 855 * x ** 2 - 1780 * x - (1020 if not mutate else 1021))
    c0 = -6 * (n + 1) * (n - x - 2) * (n + x + 2) * (3 * n + x + 3) * (3 * n + x + 5) * (3 * n + x + 7)
    return 3 * pol(n + 3, x) + c2 * pol(n + 2, x) + c1 * pol(n + 1, x) + c0 * pol(n, x)


INITIAL = {1: lambda x: Fraction(1),
           2: lambda x: Fraction(3 * x ** 2 + 31 * x + 60, 3),
           3: lambda x: Fraction(9 * x ** 4 + 234 * x ** 3 + 2061 * x ** 2 + 6956 * x + 7680, 9)}

def require(condition, message):
    """Stop with a nonzero exit status unless the check passed."""
    if not condition:
        sys.exit("FAILED: " + message)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8, help="check the recurrence for 1 <= n <= MAX_N")
    args = parser.parse_args()
    for n, f in INITIAL.items():
        points = range(1, 2 * n + 2)               # degree 2n - 2, so 2n - 1 points suffice
        wrong = [x for x in points if pol(n, x) != f(x)]
        require(not wrong, f"Pol_{n} differs from the stated polynomial at x = {wrong}")
        print(f"Pol_{n}: {len(points)} points, 0 mismatches")
    for n in range(1, args.max_n + 1):
        points = range(1, 2 * n + 8)               # 2n + 7 points > degree bound 2n + 4
        wrong = [x for x in points if recurrence(n, x) != 0]
        require(not wrong, f"the recurrence fails at n = {n}, x = {wrong}")
        print(f"recurrence at n = {n} (sizes {n}..{n + 3}): {len(points)} points, 0 nonzero")
    rejected = sum(recurrence(1, x, mutate=True) != 0 for x in range(1, 10))
    require(rejected == 9, "the mutated recurrence was not rejected at every point")
    print(f"mutation test (constant 1020 replaced by 1021): {rejected} of 9 evaluations are nonzero")
    print("Initial values and recurrence agree at every point; the mutated recurrence is rejected.")
