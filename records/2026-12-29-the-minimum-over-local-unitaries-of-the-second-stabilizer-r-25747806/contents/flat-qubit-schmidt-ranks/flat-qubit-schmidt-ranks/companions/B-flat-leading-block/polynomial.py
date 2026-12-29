"""Independent symbolic multiplication on pairs of exponents, with integer scaling."""
from math import comb
from fractions import Fraction
import sys

if not __debug__:
    raise SystemExit("Run without -O.")


class Poly(dict):
    @staticmethod
    def wrap(a):
        return a if isinstance(a, Poly) else Poly({(0, 0): a})

    def __add__(self, q):
        p = Poly(self)
        for key, c in self.wrap(q).items():
            p[key] = p.get(key, 0)+c
        return p

    __radd__ = __add__

    def __neg__(self):
        return self*(-1)

    def __sub__(self, q):
        return self+(-self.wrap(q))

    def __rsub__(self, q):
        return self.wrap(q)+(-self)

    def __mul__(self, q):
        p = Poly()
        for (i, j), b in self.items():
            for (h, k), a in self.wrap(q).items():
                key = i+h, j+k
                p[key] = p.get(key, 0)+a*b
        return p

    __rmul__ = __mul__

    def __pow__(self, n):
        p = self.wrap(1)
        for _ in range(n):
            p = p*self
        return p


def certificate():
    z, y = Poly({(1, 0): 1}), Poly({(0, 1): 1})
    x, w = 1+z, z*y
    d = 4*(x-2*w)**2-2*x*x
    excess = 4*x**3-4*x*(4-x)*w*(x-w)-4-24*z*z+z**3
    factor = 13 if '--mutate' in sys.argv else 14
    result = ((48-24*w)*(z-w)-14*z*z)*d - (8*x-factor*w)*excess
    assert not any((i < 2 or i > 5 or j > 4) and c for (i, j), c in result.items())
    want = [[82, -292, 276], [48, -356, 788, -492],
            [-34, 123, 60, -328, 192], [0, -16, 44, -28]]
    minima = []
    for h, row in enumerate(want, start=2):
        assert all(result.get((h, j), 0) == 2*c for j, c in enumerate(row)), "expanded polynomial"
        assert not any(result.get((h, j), 0) for j in range(len(row), 5))
        # On both halves put y = (side + u/(1+u))/2 and multiply by (1+u)^n.
        n = len(row)-1
        low = []
        for side in range(2):
            b = Poly()
            for j, c in enumerate(row):
                b += c*(2**(n-j))*(side+(1+side)*y)**j*(1+y)**(n-j)
            for j in range(n+1):
                low.append(Fraction(b[0, j], 2**(n+1)*comb(n, j)))
        minima.append(min(low))
    assert minima == [Fraction(1, 2), -6, -17, -Fraction(4, 3)]
    assert sum(coef*16**(3-i) for i, coef in enumerate(minima)) > 0
    # Direct gap at dimension 2a.
    gap = 2+12*z**2-x**4-(1-3*z)**2*(1-z*z)
    assert {key: c for key, c in gap.items() if c} == {
        (1, 0): 2, (2, 0): -2, (3, 0): -10, (4, 0): 8}
    print("Independent polynomial expansion and both rational changes of variable checked")


if __name__ == '__main__':
    certificate()
