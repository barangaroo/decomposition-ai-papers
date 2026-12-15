"""Exact helpers shared by the statement checks. Python standard library only."""
from fractions import Fraction
from math import factorial


def binom(top, k):
    """Generalized binomial coefficient of equation (1.2) of the source paper:
    top(top-1)...(top-k+1)/k! for k >= 0 (top any integer), and 0 for k < 0."""
    if k < 0:
        return 0
    num = 1
    for r in range(k):
        num *= top - r
    return num // factorial(k)  # exact: a product of k consecutive integers is divisible by k!


def det(rows):
    """Exact determinant of a square matrix of integers or Fractions (Bareiss elimination)."""
    m = [[Fraction(v) for v in row] for row in rows]
    n = len(m)
    if n == 0:
        return Fraction(1)
    sign = 1
    prev = Fraction(1)
    for k in range(n - 1):
        if m[k][k] == 0:
            pivot = next((r for r in range(k + 1, n) if m[r][k] != 0), None)
            if pivot is None:
                return Fraction(0)
            m[k], m[pivot] = m[pivot], m[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) / prev
        prev = m[k][k]
    return sign * m[n - 1][n - 1]


def gamma_int(m):
    """Gamma(m) for a positive integer m."""
    assert m >= 1
    return factorial(m - 1)


def gamma_ratio(a, b):
    """Gamma(a)/Gamma(b) for positive rationals a, b whose difference is an integer."""
    a, b = Fraction(a), Fraction(b)
    assert a > 0 and b > 0 and (b - a).denominator == 1
    steps = int(b - a)
    out = Fraction(1)
    if steps >= 0:
        for t in range(steps):
            out /= a + t
    else:
        for t in range(-steps):
            out *= b + t
    return out
