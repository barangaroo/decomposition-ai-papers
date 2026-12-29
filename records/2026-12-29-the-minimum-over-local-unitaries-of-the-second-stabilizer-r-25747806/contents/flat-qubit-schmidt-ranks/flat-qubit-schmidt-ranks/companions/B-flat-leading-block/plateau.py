"""Exact arithmetic for the localization of a positive contraction with a plateau."""
from fractions import Fraction as Q
from itertools import product
from math import comb
import sys

if not __debug__:
    raise SystemExit("Enable assertions. Do not run with -O.")


def binary(U, V):
    # Residual fourth Pauli traces in the diagonal split on a single bit.
    return ((U+V)**4 + (U-V)**4)/2


def base():
    for r in range(2, 18):
        z = Q(1, r)
        assert binary(Q(1), z) == 1+6*z*z+z**4
    print("One-bit spectra give the sharp two-entry fourth moment")


# The two columns in each row use the left and right halves of the unit interval.
TABLE = (
    ((41, Q(9, 2), Q(5, 2)), (Q(5, 2), Q(1, 2), 33)),
    ((24, -Q(17, 3), -Q(5, 2), Q(11, 4)), (Q(11, 4), 8, Q(46, 3), -6)),
    ((-17, -Q(149, 16), -Q(3, 8), Q(75, 16), Q(27, 4)),
     (Q(27, 4), Q(141, 16), Q(63, 8), Q(77, 16), Q(13, 2))),
    ((0, -Q(4, 3), -Q(5, 6), -Q(1, 4)), (-Q(1, 4), Q(1, 3), 1, 0)))


def bernstein(vector, x):
    n = len(vector)-1
    return sum(c*comb(n, i)*x**i*(1-x)**(n-i) for i, c in enumerate(vector))


def verify(mutate):
    # After multiplying the certificate by z^2, both sides have bidegree <= (5,4).
    for side, zi, yi in product((0, 1), range(1, 7), range(5)):
        z = Q(zi, 96)
        v = Q(yi, 4)
        y = (side+v)/2
        x, w = 1+z, z*y
        h = 1+6*z*z-z**3/4
        b = (x-2*w)/x
        L = x**4/4 + b*b*x*x*(x-x*x/4) - h
        D = 2*x*x*(2*b*b-1)
        S = (12-6*w)*(z-w)*D - ((9 if mutate else 8)*x-14*w)*L - Q(7, 2)*z*z*D
        certificate = sum(z**k*bernstein(row[side], v) for k, row in enumerate(TABLE))
        assert S == z*z*certificate, "failed block certificate"
    bounds = [min(min(a), min(b)) for a, b in TABLE]
    assert bounds == [Q(1, 2), -6, -17, -Q(4, 3)]
    assert sum(b*Q(1, 16)**k for k, b in enumerate(bounds)) > 0
    print("Both halves checked by 60 evaluations of the block certificate")


def limits():
    z = Q(1, 16)
    x = 1+z
    assert x**3/2+x**4/8 < 1-z**3/4
    # If w >= z/4 the contradiction is weakest at the endpoint y = 1/4.
    y = Q(1, 4)
    assert Q(7, 2)*y > (1-y)**3+y**3+Q(1, 4)
    assert Q(7, 2)+3-6 > 0
    assert (12-6*z*y)*(1-y)-8*x*y >= 6
    y = Q(5, 4)*z/6
    assert (12-6*z*y)*(1-y)-8*x*y >= 11
    assert 2*z/11 < Q(1, 4)
    assert 38*x*4*z/121 < Q(1, 4)
    assert Q(5, 4)*z/11 + 2*z/11 < Q(1, 4)
    assert 8*(1-2*z/11) > 38*x*2*z/11
    assert 1-z-5*z*z > 0
    assert 3-3*z > 20*(2*z)+4*(2*z)**2
    print("Large-trace, subgroup, dimension reduction and two-block constants checked")


if __name__ == '__main__':
    base()
    if '--base' not in sys.argv:
        verify('--mutate' in sys.argv)
        limits()
