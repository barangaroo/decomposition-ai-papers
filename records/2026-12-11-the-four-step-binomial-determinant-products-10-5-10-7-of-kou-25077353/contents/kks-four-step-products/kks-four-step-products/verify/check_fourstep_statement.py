#!/usr/bin/env python3
"""Exact check of the STATEMENT of equations (10.5)-(10.9) (Conjecture 23 of Koutschan,
Krattenthaler and Schlosser, arXiv:2401.08481v1) for 1 <= n <= N.

It builds each matrix G_{alpha,beta,gamma,delta}(n) from the definition, computes the
determinant in exact rational arithmetic, and compares it with the gamma product printed
in the source. Every gamma quotient in (10.5)-(10.9) has arguments that differ by an
integer, so each factor is an exact rational number.

It evaluates the formulas only. It does not check the proof, and a finite range proves
nothing about larger n. Python standard library only.
"""
import argparse
import sys
from fractions import Fraction

from exact_common import binom, det, gamma_int, gamma_ratio


def G(alpha, beta, gamma, delta, n):
    return det([[Fraction(2) ** (i + beta) * binom(i + 4 * j + gamma, 4 * j + alpha)
                 + binom(-i + 4 * j + delta, 4 * j + alpha) for j in range(n)] for i in range(n)])


def p5(n):
    out = Fraction(1)
    for i in range(1, n + 1):
        out *= Fraction((2 * i - 1) * (4 * i - 3) * (4 * i - 1) * gamma_int(6 * i),
                        i * (i + 1) * (i + 2) * (3 * i - 1) * gamma_int(5 * i - 1)) \
            * gamma_ratio(Fraction(i + 3, 4), Fraction(5 * i + 3, 4))
    return out


def p6(n):
    out = Fraction(1)
    for i in range(1, n + 1):
        out *= Fraction(8 * (2 * i - 1) * (2 * i + 1) ** 2 * (4 * i - 1) * (4 * i + 1) * gamma_int(6 * i + 2),
                        (i + 1) * (i + 2) * (i + 3) * (i + 4) * gamma_int(5 * i + 2)) \
            * gamma_ratio(Fraction(i + 2, 4), Fraction(5 * i + 6, 4))
    return out


def p7(n, mutate=False):
    out = Fraction(-4 if not mutate else 4)   # the mutation drops the minus sign
    for i in range(1, n + 1):
        out *= Fraction((3 * i - 2) * gamma_int(6 * i - 5), 8 * gamma_int(5 * i - 4)) \
            * gamma_ratio(Fraction(i, 4), Fraction(5 * i, 4))
    return out


def p8(n):
    out = Fraction(2)
    for i in range(1, n + 1):
        out *= Fraction(gamma_int(6 * i - 1), gamma_int(5 * i)) \
            * gamma_ratio(Fraction(i + 3, 4), Fraction(5 * i - 1, 4))
    return out


def p9(n):
    out = Fraction(1)
    for i in range(1, n + 1):
        out *= Fraction(gamma_int(6 * i - 1), 2 * (2 * i - 1) * gamma_int(5 * i - 1)) \
            * gamma_ratio(Fraction(i + 2, 4), Fraction(5 * i - 2, 4))
    return out


CASES = [("(10.5)", (0, 2, 3, -1), p5), ("(10.6)", (1, 3, 6, 0), p6), ("(10.7)", (1, 1, 0, -2), p7),
         ("(10.8)", (3, 0, 3, 3), p8), ("(10.9)", (2, 1, 2, 0), p9)]

def require(condition, message):
    """Stop with a nonzero exit status unless the check passed."""
    if not condition:
        sys.exit("FAILED: " + message)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=24)
    args = parser.parse_args()
    for label, params, product in CASES:
        mismatches = [n for n in range(1, args.max_n + 1) if G(*params, n) != product(n)]
        require(not mismatches, f"{label} differs from the printed product at n = {mismatches}")
        print(f"{label} G_{params}: n = 1..{args.max_n}, 0 mismatches")
    rejected = sum(G(1, 1, 0, -2, n) != p7(n, mutate=True) for n in range(1, 9))
    require(rejected == 8, "the mutated formula was not rejected in every case")
    print(f"mutation test ((10.7) without its minus sign): {rejected} of 8 comparisons fail")
    print("All comparisons agree; the mutated formula is rejected in every case.")
