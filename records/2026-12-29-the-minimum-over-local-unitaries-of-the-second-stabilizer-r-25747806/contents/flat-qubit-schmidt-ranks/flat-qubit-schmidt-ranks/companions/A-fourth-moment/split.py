"""Exact checks for the trace bound. Only the Python standard library is needed."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
import sys

if not __debug__:
    raise SystemExit("Enable assertions. Do not run with -O.")


@lru_cache(maxsize=None)
def energy(k):
    """Additive energy of the k shortest binary labels, by highest bit."""
    if k == 0:
        return 0
    a = 2**(k.bit_length()-1)
    s = k-a
    return a**3 + 6*a*s*s + energy(s)


def coordinate(d, k):
    v = sum((sum((-1)**((i & x).bit_count()) for i in range(k)))**4
            for x in range(d))
    assert v % d == 0
    return v//d


def base():
    assert coordinate(4, 3) == energy(3) == 21
    assert coordinate(8, 4) == energy(4) == 64
    assert coordinate(16, 9) == energy(9) == 561
    print('Plane energies for ranks 3, 4 and 9 are 21, 64 and 561')


TABLE = (
    (144, 138, -36, 90, 120),
    (552, 192, -312, 270, 222),
    (672, -24, -240, 312, 144),
    (288, -48, 48, 120, 24),
)


def identity(mutate):
    # Check on a determining grid after clearing denominators.
    for i, j in product(range(1, 7), repeat=2):
        z, y = Q(i, 1+i), Q(j, 1+j)
        w = z*y
        x = 1+z
        h = 1 + 6*z*z + z**4
        t = 1-2*w/x
        a = x**4/4 + (x-x*x/4)*x*x*t*t - h
        den = 2*x*x*(2*t*t-1)
        off = 9 if mutate else 8
        gap = (12-6*w)*(z-w)*den - (off*(x-w)-6*w)*a
        val = sum(el*i**ii*j**jj for ii, row in enumerate(TABLE)
                  for jj, el in enumerate(row))
        assert 3*gap*(1+i)**5*(1+j)**4 == i*i*val, 'off-diagonal coefficient'
    for row in TABLE:
        negative = sum(-el for el in row if el < 0)
        assert row[0] >= negative+24
        assert row[4] >= 24 and row[3]+row[4] >= negative+24 and row[3] > 0
    print('Split identity checked on a determining grid and four positive rows')


def prefixes():
    for d in (1, 2, 4, 8, 16, 32, 64, 128, 256):
        for k in range(d+1):
            v = energy(k)
            assert coordinate(d, k) == v
            assert energy(2*k) == 8*v
            assert d*(v-energy(d-k)) == k**4-(d-k)**4
            assert 2*k**3 <= 3*v <= 3*k**3
            assert all(energy(i)+energy(k-i) <= v for i in range(k+1))
    print('Prefix recurrence, complement and splitting tested through dimension 256')


if __name__ == '__main__':
    base()
    if '--base' not in sys.argv:
        identity('--mutate' in sys.argv)
        prefixes()
