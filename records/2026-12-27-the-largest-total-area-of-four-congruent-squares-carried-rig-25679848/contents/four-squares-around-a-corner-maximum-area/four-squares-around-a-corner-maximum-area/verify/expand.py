"""Section 5, second route: direct symbolic expansion, written independently of interpolate.py.

Polynomials in X, Y with coefficients a + b r (r = sqrt 2, r^2 reduced to 2) are multiplied out
term by term. The separation inequality (1) is rebuilt from different identities: the quantity
1 + cos(u-v) + |sin(u-v)| is written through the half-angle of u - v, and the cleared form is
(top*T - sin*depth)*c^2 - (c^2*rhs + penalty)*cos, which agrees with expression (4) of the paper
up to a positive factor. Signs are decided with a rational enclosure of sqrt 2 whose endpoints are
checked by squaring. Also checks six auxiliary inequalities used in Section 3.5 (five in one variable, one between
constants) and the Pythagorean identity.
Standard library only, exact integers.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import sys
from collections import defaultdict

Q_DEN = 10 ** 39
Z_LOW = 1414213562373095048801688724209698078569
assert Z_LOW * Z_LOW < 2 * Q_DEN * Q_DEN < (Z_LOW + 1) ** 2   # Z_LOW/Q_DEN < sqrt2 < (Z_LOW+1)/Q_DEN


class P:
    """Polynomial in X, Y over Z[r], r^2 = 2. Terms {(i, j): (a, b)} meaning (a + b r) X^i Y^j."""

    def __init__(self, terms=None):
        self.t = {k: v for k, v in (terms or {}).items() if v != (0, 0)}

    @staticmethod
    def const(a, b=0):
        return P({(0, 0): (a, b)})

    def __add__(self, o):
        o = o if isinstance(o, P) else P.const(o)
        t = dict(self.t)
        for k, (a, b) in o.t.items():
            x, y = t.get(k, (0, 0))
            t[k] = (x + a, y + b)
        return P(t)
    __radd__ = __add__

    def __neg__(self):
        return P({k: (-a, -b) for k, (a, b) in self.t.items()})

    def __sub__(self, o):
        return self + (-(o if isinstance(o, P) else P.const(o)))

    def __rsub__(self, o):
        return P.const(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, P) else P.const(o)
        t = defaultdict(lambda: [0, 0])
        for (i, j), (a, b) in self.t.items():
            for (k, l), (c, d) in o.t.items():
                e = t[i + k, j + l]
                e[0] += a * c + 2 * b * d
                e[1] += a * d + b * c
        return P({k: tuple(v) for k, v in t.items()})
    __rmul__ = __mul__


X = P({(1, 0): (1, 0)})
Y = P({(0, 1): (1, 0)})
r = P.const(0, 1)
w = 4 * (r - 1)
gap = w - 1


def positive(a, b):
    """a + b sqrt2 > 0, decided on both ends of the enclosure."""
    return min(a * Q_DEN + b * Z_LOW, a * Q_DEN + b * (Z_LOW + 1)) > 0


def check(p, label=""):
    """Every coefficient nonnegative (zero only if identically zero). Returns the number of nonzero ones."""
    count = 0
    for key, (a, b) in p.t.items():
        assert positive(a, b), ("negative or undecided coefficient", label, key, a, b)
        count += 1
    return count


def circle(p, q):
    """cos, sin, normaliser of the angle with half-angle tangent p/q (scaled by q^2 + p^2)."""
    return q * q - p * p, 2 * q * p, q * q + p * p


def motion_polys(width=w, d=gap):
    c, s, t = circle((r - 1) * X, 1 + X)
    one = width * t * (c + s) - t * t - 3 * s * c + d * s * s
    two = width * t * (c + s) - (1 - d) * t * t - 4 * s * c
    return [one, two]


def motion(width=w, d=gap):
    one, two = motion_polys(width, d)
    return [check(one, "motion 1"), check(two, "motion 2")]


def separation_polys(twice_cut, width=w):
    """The eight cleared polynomials, in the row order of Table 3 of the paper."""
    p_, q_ = (r - 1) * X, 1 + X          # larger half-angle tangent r x
    a_, b_ = p_ * Y, q_ * (1 + Y)        # smaller half-angle tangent r x y
    big, small = circle(p_, q_), circle(a_, b_)
    # 2 (cos(delta/2))(cos(delta/2) + sin(delta/2)) * norms, delta = big - small >= 0
    cd, sd = q_ * b_ + p_ * a_, p_ * b_ - q_ * a_
    top = 2 * cd * (cd + sd)
    polys = []
    for outer, central in ((big, small), (small, big)):
        C, S, U = outer
        c, s, V = central
        twice_depth = 2 * width * U * V - (C + S) * V - (c + s) * U
        rhs = 8 * U * V - (3 * C + S) * V - (3 * c + s) * U
        penalty = U * s * (c - s) * (2 * c - twice_cut * V)
        for angle in (outer, central):
            b, a, T = angle
            for co, si in ((b, a), (a, b)):
                lhs = (top * T - si * twice_depth) * c * c
                need = (c * c * rhs + penalty) * co
                polys.append(lhs - need)
    return polys


def separation(twice_cut, width=w):
    """Counts of nonzero coefficients for the eight rows of Table 3."""
    return [check(p, "separation") for p in separation_polys(twice_cut, width)]


def auxiliary():
    """One-variable facts for 0 <= v <= pi/4 (half-angle tangent (sqrt2-1) x, 0 <= x <= 1)."""
    c, s, q = circle((r - 1) * X, 1 + X)
    check(c - s, "sin <= cos")
    check(c, "cos >= 0")
    check(s, "sin >= 0")
    check((c + s - q) * c - s * (c - s), "cos + sin - 1 >= sin - sin^2/cos")
    check(2 * q - r * q, "(2 - sqrt2) T >= 0, i.e. 1/sqrt2 < 1")
    check(r - 2 * gap, "d <= 1/sqrt2")
    assert check(c * c + s * s - q * q) == 0   # Pythagoras holds identically


EXPECTED = {"1/sqrt2": [69, 76, 89, 98, 49, 54, 29, 32], "d": [68, 76, 88, 98, 48, 54, 26, 32]}


def main():
    m = motion()
    assert m == [5, 3], m
    auxiliary()
    for name, cut in (("1/sqrt2", r), ("d", 2 * gap)):
        counts = separation(cut)
        print(f"cut lambda = {name}: nonzero coefficients per row {counts}")
        assert counts == EXPECTED[name], counts
    print(f"motion polynomials: nonzero coefficients {m}")
    print("EXPAND OK: direct expansion, every coefficient positive or zero, counts as in Table 3 for both cuts, 6 auxiliary inequalities and 1 identity")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        raise SystemExit("usage: python3 expand.py")
    main()
