#!/usr/bin/env python3
"""Exact checks of statements on finite grids, for equations (7.19)-(7.21) (Conjecture 13
of Koutschan, Krattenthaler and Schlosser, arXiv:2401.08481v1) and for the two lemmas of
the accompanying paper.

1. Statement. For a in {0,1,2}, 0 <= x <= X and max(1, x) <= n <= x + EXTRA it builds the
   matrix of E_{a, x, a-x, a-3x}(n) from the definition, computes its determinant in exact
   integer arithmetic, and compares it with the right-hand side printed in the source.
2. Lemma 1. D_a(n,x) D_a(x,0) = D_a(x,x) D_a(n,0) on the same grid with x >= 1.
3. Lemma 2. det(B+C)/det(B) and the closed form of det(B) for 1 <= x <= X2, 0 <= a <= x+1.
4. Below the range. It counts the pairs 1 <= n < x at which the printed formula fails.

It evaluates formulas only. It does not check the proofs, and a finite grid proves
nothing about larger x or n. Python standard library only.
"""
import argparse
import sys
from fractions import Fraction

from math import factorial

from exact_common import binom, det, gamma_int, gamma_ratio


def E(alpha, beta, gamma, delta, n):
    return det([[3 ** (i + beta) * binom(i + 3 * j + gamma, 3 * j + alpha)
                 + binom(-i + 3 * j + delta, 3 * j + alpha) for j in range(n)] for i in range(n)])


def xi(x):
    out = Fraction(1)
    for i in range(2, x + 1):
        out *= Fraction(3 * gamma_int(i) * gamma_int(4 * i - 3) * gamma_int(4 * i - 2),
                        2 * gamma_int(3 * i - 2) ** 2 * gamma_int(3 * i - 1))
    return out


def mu(m, x):
    return 2 if (x - m) % 3 == 0 else 1


def rhs(a, x, n, mutate=False):
    sign_shift = (0, 2, 1)[a] + (3 if mutate else 0)  # the mutation flips the sign
    sign = (-1) ** ((x + sign_shift) // 3)
    if a == 0:   # (7.19)
        prod = Fraction(1)
        for i in range(1, n + 1):
            prod *= 2 ** (i - 1) * Fraction(gamma_int(4 * i - 3), gamma_int(3 * i - 2)) \
                * gamma_ratio(Fraction(i + 1, 3), Fraction(4 * i - 2, 3))
        return 2 * mu(1, x) * xi(x) * sign * prod
    if a == 1:   # (7.20)
        prod = Fraction(1)
        for i in range(1, n + 1):
            prod *= Fraction(2) ** (i - 2) * Fraction(gamma_int(4 * i - 1), 3 * gamma_int(3 * i - 1)) \
                * gamma_ratio(Fraction(i, 3), Fraction(4 * i, 3))
        return 2 * mu(2, x) * xi(x) * sign * prod
    prod = Fraction(1)   # (7.21)
    for i in range(2, n + 1):
        prod *= Fraction(2) ** (i - 3) * Fraction(gamma_int(4 * i + 1), 9 * gamma_int(3 * i)) \
            * gamma_ratio(Fraction(i - 1, 3), Fraction(4 * i + 2, 3))
    return Fraction(mu(0, x), n) * xi(x) * sign * prod


def run(max_x, extra, mutate=False):
    checked = failures = 0
    for a in range(3):
        for x in range(max_x + 1):
            for n in range(max(1, x), x + extra + 1):
                checked += 1
                if E(a, x, a - x, a - 3 * x, n) != rhs(a, x, n, mutate):
                    failures += 1
    return checked, failures


def lemma1(max_x, extra):
    checked = failures = 0
    for a in range(3):
        for x in range(1, max_x + 1):
            dxx, dx0 = E(a, x, a - x, a - 3 * x, x), E(a, 0, a, a, x)
            for n in range(x, x + extra + 1):
                checked += 1
                if E(a, x, a - x, a - 3 * x, n) * dx0 != dxx * E(a, 0, a, a, n):
                    failures += 1
    return checked, failures


def lemma2(max_x):
    checked = failures = 0
    for x in range(1, max_x + 1):
        d = 4 * x - 2
        for a in range(0, x + 2):
            k = [3 * j + a for j in range(x)]
            B = [[binom(d - (x - 1 - i), k[j]) for j in range(x)] for i in range(x)]
            BC = [[B[i][j] + 3 ** (d // 2 - (x - 1 - i)) * binom(x - 1 - i, k[j]) for j in range(x)]
                  for i in range(x)]
            det_b = Fraction(3 ** (x * (x - 1) // 2))
            for i in range(x):
                det_b *= Fraction(factorial(i) * factorial(3 * x - 1 + i), factorial(k[i]) * factorial(d - k[i]))
            N = x - a
            K = [t for t in range(0, max(N, 0)) if (t - (N - 1)) % 3 == 0]
            ratio = Fraction(4 if 0 in K else 1)
            for t in K:
                ratio *= (-8) ** t
            checked += 1
            if det(B) != det_b or det(BC) != ratio * det_b:
                failures += 1
    return checked, failures


def below_range(max_x):
    pairs = fails = 0
    for a in range(3):
        for x in range(2, max_x + 1):
            for n in range(1, x):
                pairs += 1
                if E(a, x, a - x, a - 3 * x, n) != rhs(a, x, n):
                    fails += 1
    return pairs, fails


def require(condition, message):
    """Stop with a nonzero exit status unless the check passed."""
    if not condition:
        sys.exit("FAILED: " + message)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-x", type=int, default=9)
    parser.add_argument("--extra", type=int, default=6, help="sizes n run from max(1,x) to x+EXTRA")
    parser.add_argument("--max-lemma2", type=int, default=20)
    args = parser.parse_args()
    checked, failures = run(args.max_x, args.extra)
    require(failures == 0, f"{failures} of {checked} determinants differ from the printed products")
    print(f"(7.19)-(7.21): {checked} determinants compared with the printed products, 0 mismatches")
    m_checked, m_failures = run(min(args.max_x, 4), 2, mutate=True)
    require(m_failures == m_checked, "the mutated formula was not rejected in every case")
    print(f"mutation test (sign exponent shifted by one): {m_failures} of {m_checked} comparisons fail")
    l1_checked, l1_failures = lemma1(args.max_x, args.extra)
    require(l1_failures == 0, f"Lemma 1 fails in {l1_failures} of {l1_checked} cases")
    print(f"Lemma 1: {l1_checked} cases, 0 mismatches")
    l2_checked, l2_failures = lemma2(args.max_lemma2)
    require(l2_failures == 0, f"Lemma 2 fails in {l2_failures} of {l2_checked} cases")
    print(f"Lemma 2 (0 <= a <= x+1, x <= {args.max_lemma2}): {l2_checked} cases, 0 mismatches")
    pairs, fails = below_range(args.max_x)
    print(f"for information, below the range (1 <= n < x <= {args.max_x}): the printed formula fails at {fails} of {pairs} cases")
    print("All comparisons in the stated ranges agree; the mutated formula is rejected in every case.")
