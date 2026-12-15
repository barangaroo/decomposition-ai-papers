"""Check the exact reduction for the Conjecture 21 determinant."""
from fractions import Fraction
from math import comb

from sympy import Matrix, eye


def binomial(upper, lower):
    if lower < 0:
        return 0
    if upper >= 0:
        return comb(upper, lower)
    return (-1) ** lower * comb(lower - upper - 1, lower)


def original(n):
    return Matrix(n, n, lambda i, j: (
        2**i * binomial(i + 4*j + 3, 4*j + 3)
        + binomial(-i + 4*j + 3, 4*j + 3)
    )).det(method="bareiss")


def lagrange_coefficient(power, h):
    degree = h - power
    coefficient = sum(
        (-1)**(degree-r) * comb(4*h, degree-2*r) * comb(h+r-1, r)
        for r in range(degree//2 + 1)
    )
    return Fraction(power * coefficient, h * 8**h)


def reduced(n):
    m = (n - 1)//4
    coefficients = {
        (i,h): lagrange_coefficient(4*i, h)
        for i in range(1, m+1) for h in range(4*i, n)
    }
    correction = Matrix(m, m, lambda j, i: sum(
        (-1)**(h-j-1) * (binomial(h,j+1)-comb(n,j+1)) * coefficients[i+1,h]
        for h in range(4*(i+1), n)
    ))
    return 2 * 8**comb(n, 2) * (eye(m)-correction).det(method="domain-ge")


if __name__ == "__main__":
    for n in range(1, 41):
        assert original(n) == reduced(n), n
    print("Original and reduced determinants agree exactly for sizes 1 through 40.")
