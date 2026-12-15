"""Compare the original, reduced, and conjectured evaluations of (10.7)."""
from fractions import Fraction
from math import comb, factorial, prod

from sympy import Matrix, eye

from conjecture_21_check import binomial


def original(n):
    return Matrix(n, n, lambda i, j: (
        2**(i+1) * binomial(i + 4*j, 4*j+1)
        + binomial(-i + 4*j-2, 4*j+1)
    )).det(method="bareiss")


def coefficient(degree, h):
    if degree < 0:
        return 0
    return sum(
        (-1)**(degree+ell) * comb(h+ell-1, ell)
        * sum(comb(4*h+5, j)*comb(degree-2*ell-j+2, 2)
              for j in range(degree-2*ell+1))
        for ell in range(degree//2+1)
    )


def lagrange(k, h):
    d = h-k
    return Fraction(
        k*coefficient(d,h) - 8*coefficient(d-1,h) - (k+4)*coefficient(d-2,h),
        4*h*8**h,
    )


def reduced(n):
    r = n-1
    m = n//4
    coefficients = {
        (i,h): lagrange(4*i+2, h)
        for i in range(m) for h in range(4*i+2, r)
    }
    small_matrix = Matrix(m, m, lambda j, i: sum(
        (-1)**(h-j) * comb(h,j) * coefficients[i,h]
        for h in range(max(j,4*i+2),r)
    ))
    return -2 * 4**r * 8**comb(r,2) * (eye(m)-small_matrix).det(method="domain-ge")


def conjectured_product(n):
    return -4 * prod(
        Fraction((3*i-2)*factorial(6*i-6)*4**i,
                 8*factorial(5*i-5)*prod(i+4*j for j in range(i)))
        for i in range(1,n+1)
    )


if __name__ == "__main__":
    for n in range(1,41):
        assert original(n)==reduced(n)==conjectured_product(n), n
    print("Original, reduced and conjectured products agree exactly for sizes 1 through 40.")
