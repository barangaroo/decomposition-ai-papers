#!/usr/bin/env python3
"""Comparison of two closed formulas: the Fischer-level Gram determinant behind formula (H1)
of the paper, for the character with eta = 0, and the determinant in Theorem 3 of
C. F. Dunkl, "Symmetric functions and B_N-invariant spherical harmonics"
(arXiv:math/0207122v1, Section 3), for N = 3 variables and parameter kappa = p in {0, 1}.

Dunkl:   Dtilde_n = D_n / D_(n-1) * prod_{i=1}^{n} ( i (2n - i - 1 + N/2 + N kappa) )^d(n-i, N),
         D_n = prod over partitions lambda of n with at most N parts of
               1 / ( lambda! (kappa + 1/2)_lambda m_lambda(1^N) ),
         d(j, N) = number of partitions of j with at most N parts and lambda_1 = lambda_2.
Paper:   F_n / F_(n-1) / prod_{j=1}^{n} ( 2j (2L - 2j + 1) )^h_(n-j),   L = 2n + 3p.

The program asserts, for 2 <= n <= 40 and p = 0, 1 (78 cases), that the product of the two
quantities is 4^(n d(n,3)), that d(n,3) = h_n, and that 4 i (2n - i - 1 + 3/2 + 3p) equals
2 i (2L - 2i + 1). So in this range the determinant used in the paper is the reciprocal of
Dunkl's, up to a power of two. This compares formulas only: it is not a derivation of the
relation, and it does not recompute Dunkl's Gram determinant. Requires SymPy (through the
imported module).
"""
from collections import Counter
from fractions import Fraction
from math import factorial, prod

from harmonic_product_check import fischer_volume, h, pairs


def partitions3(n):
    return [(a, b, n - a - b) for b in range(n + 1) for a in range(b, n + 1) if 0 <= n - a - b <= b]


def rising(x, k):
    out = Fraction(1)
    for i in range(k):
        out *= x + i
    return out


def dunkl_d(n, kappa):
    out = Fraction(1)
    for lam in partitions3(n):
        orbit = 6 // prod(factorial(v) for v in Counter(lam).values())
        out /= prod(factorial(x) for x in lam) * prod(rising(Fraction(2 * kappa + 1, 2), x) for x in lam) * orbit
    return out


def d(n):
    return sum(1 for lam in partitions3(n) if lam[0] == lam[1])


def dunkl_theorem3(n, kappa):
    radial = prod((Fraction(i) * (2 * n - i - 1 + Fraction(3, 2) + 3 * kappa)) ** d(n - i) for i in range(1, n + 1))
    return dunkl_d(n, kappa) / dunkl_d(n - 1, kappa) * radial


def fischer_level(n, p):
    L = 2 * n + 3 * p
    radial = prod((2 * j * (2 * L - 2 * j + 1)) ** len(pairs(n - j)) for j in range(1, n + 1))
    return Fraction(fischer_volume(n, p, 0), fischer_volume(n - 1, p, 0) * radial)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("FAILED: run without -O; the checks are assert statements")
    cases = 0
    for p in (0, 1):
        for n in range(2, 41):
            assert d(n) == len(pairs(n)) == h(n), n
            assert fischer_level(n, p) * dunkl_theorem3(n, p) == Fraction(4) ** (n * d(n)), (p, n)
            L = 2 * n + 3 * p
            for i in range(1, n + 1):
                assert 4 * Fraction(i) * (2 * n - i - 1 + Fraction(3, 2) + 3 * p) == 2 * i * (2 * L - 2 * i + 1)
            cases += 1
    print(f"{cases} cases (2 <= n <= 40, p = 0, 1): the eta = 0 determinant behind (H1) times Dunkl's Theorem 3 determinant equals 4^(n d(n,3))")
