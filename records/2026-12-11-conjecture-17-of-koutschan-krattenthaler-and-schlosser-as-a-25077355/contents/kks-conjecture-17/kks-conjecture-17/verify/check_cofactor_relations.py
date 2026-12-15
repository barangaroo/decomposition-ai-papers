#!/usr/bin/env python3
"""Exact test of relations (1) and (2) of the paper on the ACTUAL normalized cofactors of the
matrices of equation (8.9) of Koutschan, Krattenthaler and Schlosser (arXiv:2401.08481v1).

For 1 <= m <= M and integer points x = 1..X it computes, from the definition (2.1) of the
source,  c_{m,j} = (-1)^(m-1+j) M_{m-1,j} / M_{m-1,m-1}  for j = 0, 1, where M_{i,j} is the
(i,j) minor of the m x m matrix with entries 4^i binom(x+i+2j+1, 2j+1) + binom(x-i+2j+1, 2j+1).
It then checks

  (1)  c_{n+1,0} = (-1)^n (x+2)(x+3) Pol_n(x) / (2n+1)!            for 1 <= n <= M-1,
  (2)  Z_{m+1} = -3 G_m Z_m - 3 T Y_{m+1} + 9 U_m Y_m,
       3 Y_{m+2} = V_m Y_{m+1} + 2 H_m Z_m - 2 W_m Y_m             for 2 <= m <= M-2,

with Pol_n(x) computed from the determinant in (8.10). The authors' operator file is not
used. This is a finite test at integer points. It does not prove the relations for all m.
Python standard library only.
"""
import argparse
import sys
from fractions import Fraction
from math import factorial

from check_conjecture17_statement import pol
from exact_common import binom, det


def matrix(m, x):
    return [[4 ** i * binom(x + i + 2 * j + 1, 2 * j + 1) + binom(x - i + 2 * j + 1, 2 * j + 1)
             for j in range(m)] for i in range(m)]


def cofactor(m, j, x):
    """Normalized cofactor c_{m,j} of the source's equation (2.1)."""
    a = matrix(m, x)
    minor = det([[a[i][k] for k in range(m) if k != j] for i in range(m - 1)])
    last = det([[a[i][k] for k in range(m - 1)] for i in range(m - 1)])
    assert last != 0
    return (-1) ** (m - 1 + j) * minor / last


def run(max_m, max_x, mutate=False):
    ones = twos = failures = 0
    for x in range(1, max_x + 1):
        T = 3 * x + (23 if mutate else 22)             # the mutation changes T = 3x + 22 (first relation)
        w = {m: Fraction((-1) ** (m - 1) * factorial(2 * m - 1), (x + 2) * (x + 3)) for m in range(1, max_m + 1)}
        c0 = {m: cofactor(m, 0, x) for m in range(1, max_m + 1)}
        c1 = {m: cofactor(m, 1, x) for m in range(2, max_m + 1)}
        Y = {m: w[m] * c0[m] for m in c0}
        Z = {m: w[m] * (x + 2) * (2 * x + 3) * c1[m] for m in c1}
        for n in range(1, max_m):
            ones += 1
            if c0[n + 1] != Fraction((-1) ** n * (x + 2) * (x + 3), factorial(2 * n + 1)) * pol(n, x):
                failures += 1
        for m in range(2, max_m - 1):
            U = T * m * (m - 1) + (x + 2) * (x + 4) * (x + 5)
            V = 27 * m ** 2 + 18 * m * x + 9 * m + 3 * x ** 2 + 21 * x + (63 if mutate else 62)   # and V (second relation)
            W = (27 * m ** 4 + 27 * m ** 3 * x - 27 * m ** 3 + 9 * m ** 2 * x ** 2 + 27 * m ** 2 * x + 120 * m ** 2
                 + m * x ** 3 - 3 * m * x ** 2 - 49 * m * x - 126 * m + 3 * x ** 3 + 33 * x ** 2 + 114 * x + 120)
            G = (x + 5 - m) * (m + x + 4)
            H = (x + 4 - m) * (x + 5 - m)
            twos += 2
            if Z[m + 1] != -3 * G * Z[m] - 3 * T * Y[m + 1] + 9 * U * Y[m]:
                failures += 1
            if 3 * Y[m + 2] != V * Y[m + 1] + 2 * H * Z[m] - 2 * W * Y[m]:
                failures += 1
    return ones, twos, failures


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-m", type=int, default=14)
    parser.add_argument("--max-x", type=int, default=6)
    args = parser.parse_args()
    ones, twos, failures = run(args.max_m, args.max_x)
    if failures:
        sys.exit(f"FAILED: {failures} mismatches in {ones + twos} evaluations")
    print(f"relation (1): {ones} evaluations; relations (2): {twos} evaluations; 0 mismatches")
    _, m_twos, m_failures = run(6, 3, mutate=True)
    if m_failures != m_twos:
        sys.exit("FAILED: the mutated relations were not rejected in every evaluation")
    print(f"mutation test (T = 3x + 23 and constant 62 of V replaced by 63): {m_failures} of {m_twos} evaluations of (2) fail")
    print("Relations (1) and (2) hold for the actual cofactors at every tested size and point.")
