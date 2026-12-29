"""Independently expand the split polynomial by integer coefficient arithmetic."""
from collections import defaultdict
from math import comb
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")


class Poly(dict):
    def __add__(self, other):
        out = Poly(self)
        for k, v in other.items():
            out[k] = out.get(k, 0)+v
        return out

    def __mul__(self, other):
        if isinstance(other, int):
            return Poly({k: other*v for k, v in self.items()})
        out = Poly()
        for (i, j), a in self.items():
            for (p, q), b in other.items():
                key = (i+p, j+q)
                out[key] = out.get(key, 0)+a*b
        return out

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1)*other


def coefficients(cross):
    one = Poly({(0, 0): 1})
    z = Poly({(1, 0): 1})
    w = Poly({(1, 1): 1})
    x = one+z
    d = 4*(x-2*w)*(x-2*w) - 2*x*x
    # Three times the spare fourth moment before the off-diagonal correction.
    a = 3*x*x*x - 3*x*(4*one-x)*w*(x-w) - 3*one - 18*z*z - 3*z*z*z*z
    f = (36*one-18*w)*(z-w)*d - (cross*(x-w)-6*w)*a
    table = defaultdict(int)
    for (i, j), v in f.items():
        if v:
            assert 2 <= i <= 5 and 0 <= j <= 4
            for h in range(6-i):
                for k in range(5-j):
                    table[i-2+h, j+k] += v*comb(5-i, h)*comb(4-j, k)
    return [[table[i, j] for j in range(5)] for i in range(4)]


def check():
    rows = coefficients(9 if '--mutate' in sys.argv else 8)
    assert rows == [[144, 138, -36, 90, 120], [552, 192, -312, 270, 222],
                    [672, -24, -240, 312, 144], [288, -48, 48, 120, 24]]
    # A row minus 24 on [0,1] and the reciprocal row minus 24 on [0,1].
    # Parameterize the unit interval as t/(1+t).
    for row in rows:
        for coeff in (row, row[::-1]):
            assert all(sum(v*comb(4-i, j-i) for i, v in enumerate(coeff[:j+1]))
                       >= 24*comb(4, j) for j in range(5))
    # Completing a square gives -z + 7z^2/8 >= -2/7.
    # The minimum of 3/8 - 2z + 97z^2/28 exceeds 1/20.
    assert 3*97*20 - 28*8*20 > 8*97
    print('Integer expansion recovered all 20 entries and the quantitative bound')


if __name__ == '__main__':
    check()
