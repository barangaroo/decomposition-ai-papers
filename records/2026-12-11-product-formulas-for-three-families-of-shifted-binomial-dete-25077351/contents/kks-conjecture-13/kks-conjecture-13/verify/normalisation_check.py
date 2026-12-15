#!/usr/bin/env python3
"""Computer-algebra check of the normalisation step (Section 5 of the paper) for equations
(7.19)-(7.21) of Koutschan, Krattenthaler and Schlosser (arXiv:2401.08481v1).

Lemma 2 of the paper gives the diagonal value

    D_a(x,x) = (-1)^(sum_j k_j) * 4^[0 in K] * prod_{k in K} (-8)^k * det(B),

with k_j = 3j + a, N = x - a, K = {0 <= k < N, k = N-1 mod 3} and det(B) in closed form.
This program checks that this value equals the right-hand side of (7.19)-(7.21) at n = x:

(i)   exactly, in rational arithmetic, including the sign, for 1 <= x <= X (default 60);
(ii)  for the absolute values, as an identity in x: the three-step ratios f(x+3)/f(x) are
      typed in as displayed in Section 5 of the paper (the Vandermonde quotient, the power
      2^(3N+6), the gamma factors after the multiplication formula); each display is compared
      with exact values for 1 <= x <= X-3, and the quotient of the displayed expressions is
      simplified symbolically and must be exactly 1.

Step (ii), the nine base values x = 1, 2, 3 from step (i), and the sign argument of Section 5
of the paper (which this program confirms only for x <= X) give the diagonal product for
every x >= 1 by induction in steps of three. In step
(ii) the three gamma functions with arguments in thirds are replaced by hand, using
Gamma(z+1) = z Gamma(z) (DLMF 5.5.1) and Gauss's multiplication formula (DLMF 5.5.6):

    Gamma(v/3) Gamma((v+1)/3) Gamma((v+2)/3) = 2 pi 3^(1/2 - v) Gamma(v),
    Gamma(w/3) Gamma((w+4)/3) Gamma((w+8)/3)
        = Gamma(w/3) * (w+1)/3 * Gamma((w+1)/3) * (w+2)/3 * (w+5)/3 * Gamma((w+2)/3)
        = (w+1)(w+2)(w+5)/27 * 2 pi 3^(1/2 - w) Gamma(w).

The replacement is also compared with the exact rational value for 1 <= x <= X-3. For a = 2
the gamma factors are taken in the form printed in (7.21), with its factor 1/n, which is
equivalent to the form (7.8) used for the display in Section 5 of the paper.

What this does not do: it does not check Lemma 2 or any other part of the proof (the lemma
is tested on a finite grid by check_conjecture13_statement.py), and step (ii) relies on the
correctness of SymPy's simplification of gamma functions of integer-linear arguments.
Requires SymPy.
"""
import argparse
import sys
from fractions import Fraction
from math import factorial

import sympy as sp

from check_conjecture13_statement import rhs
from exact_common import gamma_ratio

x = sp.Symbol("x", positive=True, integer=True)
G = sp.gamma


def det_b(xv, a):
    """Closed form of det(B) from Lemma 2, for integers."""
    d = 4 * xv - 2
    out = Fraction(3 ** (xv * (xv - 1) // 2))
    for i in range(xv):
        out *= Fraction(factorial(i) * factorial(3 * xv - 1 + i),
                        factorial(3 * i + a) * factorial(d - 3 * i - a))
    return out


def k_set(xv, a):
    n_ = xv - a
    return [k for k in range(0, max(n_, 0)) if (k - (n_ - 1)) % 3 == 0]


def diagonal_value(xv, a):
    """D_a(x,x) according to Lemma 2 and the sign (-1)^(k_j) of the entries."""
    ks = k_set(xv, a)
    sign = (-1) ** (sum(3 * j + a for j in range(xv)) + sum(ks))
    return sign * (4 if 0 in ks else 1) * 8 ** sum(ks) * det_b(xv, a)


def vandermonde_step(a):
    """det(B)(x+3)/det(B)(x), the display in Section 5 of the paper, as a function of x."""
    num = sp.Integer(3) ** (3 * x + 3) * G(x + 2 - a)
    for h in range(3):
        num *= G(x + h + 1)
    for h in range(-1, 11):
        num *= G(4 * x + h + 1)
    den = sp.Integer(1)
    for h in range(-1, 8):
        den *= G(3 * x + h + 1)
    for h in range(3):
        den *= G(3 * x + a + 3 * h + 1)
    for h in range(4):
        den *= G(4 * x + 2 - a + 3 * h)
    return num / den


def printed_step(a):
    """|RHS(x+3, n=x+3)| / |RHS(x, n=x)| of (7.19)-(7.21), fractional gammas replaced by hand."""
    out = sp.Integer(1)
    for i in (x + 1, x + 2, x + 3):
        out *= 3 * G(i) * G(4 * i - 3) * G(4 * i - 2) / (2 * G(3 * i - 2) ** 2 * G(3 * i - 1))   # Xi
        if a == 0:
            out *= 2 ** (i - 1) * G(4 * i - 3) / G(3 * i - 2)
        elif a == 1:
            out *= 2 ** (i - 2) * G(4 * i - 1) / (3 * G(3 * i - 1))
        else:
            out *= 2 ** (i - 3) * G(4 * i + 1) / (9 * G(3 * i))
    if a == 2:
        out *= x / (x + 3)                                  # the factor 1/n in (7.21)
    v, w = {0: (x + 2, 4 * x + 2), 1: (x + 1, 4 * x + 4), 2: (x, 4 * x + 6)}[a]
    block = (sp.Integer(3) ** (w - v) * G(v) / G(w)) * 27 / ((w + 1) * (w + 2) * (w + 5))
    return out * block


def fractional_block_exact(xv, a):
    """prod_{i=x+1}^{x+3} Gamma(c_i)/Gamma(c_i') of the printed products, as an exact rational."""
    out = Fraction(1)
    for i in (xv + 1, xv + 2, xv + 3):
        if a == 0:
            out *= gamma_ratio(Fraction(i + 1, 3), Fraction(4 * i - 2, 3))
        elif a == 1:
            out *= gamma_ratio(Fraction(i, 3), Fraction(4 * i, 3))
        else:
            out *= gamma_ratio(Fraction(i - 1, 3), Fraction(4 * i + 2, 3))
    return out


def to_fraction(expr):
    r = sp.Rational(expr)
    return Fraction(int(r.p), int(r.q))


def run(max_x, mutate=False):
    all_one = True
    for a in range(3):
        # (i) exact comparison of the diagonal value with the printed right-hand side at n = x
        for xv in range(1, max_x + 1):
            assert diagonal_value(xv, a) == rhs(a, xv, xv), ("diagonal value", a, xv)
        # the two displays of Section 5 against the exact closed forms
        step = vandermonde_step(a)
        for xv in range(1, max_x - 2):
            assert to_fraction(step.subs(x, xv)) == det_b(xv + 3, a) / det_b(xv, a), ("Vandermonde step", a, xv)
            two_part = Fraction((4 if 0 in k_set(xv + 3, a) else 1) * 8 ** sum(k_set(xv + 3, a)),
                                (4 if 0 in k_set(xv, a) else 1) * 8 ** sum(k_set(xv, a)))
            assert two_part == Fraction(2) ** (3 * (xv - a) + 6), ("power of two", a, xv)
            v, w = {0: (xv + 2, 4 * xv + 2), 1: (xv + 1, 4 * xv + 4), 2: (xv, 4 * xv + 6)}[a]
            if v >= 1:
                replaced = Fraction(3) ** (w - v) * Fraction(factorial(v - 1), factorial(w - 1)) \
                    * Fraction(27, (w + 1) * (w + 2) * (w + 5))
                assert fractional_block_exact(xv, a) == replaced, ("multiplication formula", a, xv)
        # (ii) the three-step quotient as an identity in x
        power = 3 * (x - a) + (5 if mutate else 6)          # the mutation changes 2^(3N+6) to 2^(3N+5)
        quotient = sp.simplify(sp.gammasimp(sp.Integer(2) ** power * step / printed_step(a)))
        print(f"a = {a}: exact agreement at n = x for 1 <= x <= {max_x}; three-step quotient simplifies to {quotient}")
        all_one = all_one and quotient == 1
    return all_one


if __name__ == "__main__":
    if not __debug__:
        sys.exit("FAILED: run without -O; the checks are assert statements")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-x", type=int, default=60)
    args = parser.parse_args()
    ok = run(args.max_x)
    print("mutation test (2^(3N+6) replaced by 2^(3N+5)):")
    mutated_ok = run(6, mutate=True)
    if not ok or mutated_ok:
        sys.exit("FAILED")
    print("Diagonal product: base values and three-step identity verified; the mutated identity is rejected.")
