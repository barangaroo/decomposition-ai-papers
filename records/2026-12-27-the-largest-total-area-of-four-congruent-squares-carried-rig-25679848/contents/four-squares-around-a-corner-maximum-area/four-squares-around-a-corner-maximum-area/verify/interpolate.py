"""Section 5, first route: coefficients by exact interpolation on an integer grid.

Every polynomial of Section 5 is evaluated exactly in Z[sqrt 2] at integer points (X, Y), where the
variables x = X/(1+X) and y = Y/(1+Y) of the paper have already been substituted (the forms are
homogeneous, so evaluation at integers gives the cleared polynomial). Newton interpolation then
gives the coefficients of X^k Y^l. The degree bounds follow from the bidegrees of the factors
(Section 5 of the paper) and are confirmed by the direct expansion in expand.py; agreement at a few
further grid points is only a consistency check. Every coefficient must be >= 0, and the numbers of
positive coefficients must equal Table 3 of the paper. Standard library only, exact integers.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from hashlib import sha256
from math import factorial
import json


class R:
    """a + b sqrt(2) with integers a, b; sign decided exactly."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        assert type(a) is int and type(b) is int
        self.a, self.b = a, b

    def __add__(self, o):
        o = o if isinstance(o, R) else R(o)
        return R(self.a + o.a, self.b + o.b)
    __radd__ = __add__

    def __neg__(self):
        return R(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, R) else R(o)))

    def __rsub__(self, o):
        return R(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, R) else R(o)
        return R(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__

    def __eq__(self, o):
        o = o if isinstance(o, R) else R(o)
        return self.a == o.a and self.b == o.b

    def exact(self, d):
        assert self.a % d == 0 and self.b % d == 0
        return R(self.a // d, self.b // d)

    def sign(self):
        a, b = self.a, self.b
        if a == 0 and b == 0:
            return 0
        if a >= 0 and b >= 0:
            return 1
        if a <= 0 and b <= 0:
            return -1
        # opposite signs: compare a^2 with 2 b^2
        big = a if a * a > 2 * b * b else b
        return 1 if big > 0 else -1


SQ2 = R(0, 1)
W = 4 * SQ2 - 4          # least width for unit squares, 4(sqrt2 - 1)
D = W - 1                # d = W - 1
LAMBDAS = {"1/sqrt2": SQ2, "d": 2 * D}   # stored as 2*lambda (1/sqrt2 -> sqrt2, d -> 2d)


def trig(i, j):
    """(T, C, S) with C/T = cos, S/T = sin of the angle whose half-angle tangent is (sqrt2-1) i/j."""
    p = (SQ2 - 1) * i
    return j * j + p * p, j * j - p * p, 2 * j * p


def motion_value(X, k, w=W, d=D):
    """The two motion polynomials of Section 5 at x = X/(1+X)."""
    T, C, S = trig(X, 1 + X)
    if k == 0:
        return w * T * (C + S) - T * T - 3 * S * C + d * S * S
    return w * T * (C + S) - (1 - d) * T * T - 4 * S * C


def pair_value(X, Y, row, twice_lam, w=W):
    """Expression (4) of the paper, row 0..7 of Table 3, at x = X/(1+X), y = Y/(1+Y)."""
    big = trig(X, 1 + X)                    # half-angle tangent r x
    small = trig(X * Y, (1 + X) * (1 + Y))  # half-angle tangent r x y
    chart, t = divmod(row, 4)
    A, C, S = big if chart == 0 else small   # outer square, tilt u
    V, E, J = small if chart == 0 else big   # central square, tilt v
    Q, P, N = (A, C, S) if t < 2 else (V, E, J)
    if t % 2:
        P, N = N, P                          # the angle pi/2 - u or pi/2 - v
    diff = S * E - C * J                     # = 2(a-b)(1+ab) up to the positive factor; sign fixed by chart
    K = A * V + C * E + S * J + (diff if chart == 0 else -diff)
    H = (C + S) * V + (E + J) * A
    G = 2 * w * A * V - H
    M = 2 * C * V + 2 * E * A + H - 8 * A * V
    return 4 * E * E * (Q * K - N * G + P * M) - 4 * P * A * (E - J) * J * (2 * E - twice_lam * V)


def interpolate(values):
    """Newton forward differences at 0, 1, ..., n -> coefficients in the power basis."""
    out = [R(0)] * len(values)
    poly = [1]
    for t in range(len(values)):
        term = values[0].exact(factorial(t))
        for j, v in enumerate(poly):
            out[j] = out[j] + v * term
        values = [y - x for x, y in zip(values, values[1:])]
        poly = [p - t * q for p, q in zip([0] + poly, poly + [0])]
    return out


def evaluate(coeffs, X):
    acc = R(0)
    for c in reversed(coeffs):
        acc = acc * X + c
    return acc


def coefficients_1d(f, n):
    c = interpolate([f(X) for X in range(n + 1)])
    for X in (n + 1, n + 2):                 # consistency check
        assert evaluate(c, X) == f(X), "interpolant disagrees off the grid"
    return [c]


def coefficients_2d(f, m, n):
    """Coefficients c[k][l] of X^k Y^l for f of degree <= m in X and <= n in Y."""
    rows = [interpolate([f(X, Y) for Y in range(n + 1)]) for X in range(m + 1)]
    cols = [interpolate(list(col)) for col in zip(*rows)]      # cols[l][k]
    c = [[cols[l][k] for l in range(n + 1)] for k in range(m + 1)]
    for X, Y in ((m + 1, 0), (0, n + 1), (m + 2, n + 2), (m + 1, n + 1)):
        val = evaluate([evaluate(c[k], Y) for k in range(m + 1)], X)
        assert val == f(X, Y), "interpolant disagrees off the grid"
    return c


Y_DEGREE = (6, 6, 8, 8, 4, 4, 2, 2)
X_DEGREE = 10
EXPECTED = {"1/sqrt2": [69, 76, 89, 98, 49, 54, 29, 32], "d": [68, 76, 88, 98, 48, 54, 26, 32]}
EXPECTED_MOTION = [5, 3]


def certify(c):
    """All coefficients >= 0; return the number of positive ones."""
    flat = [v for row in c for v in row]
    assert all(v.sign() >= 0 for v in flat), "negative coefficient"
    return sum(1 for v in flat if v.sign() > 0)


def all_arrays(w=W, d=D, lambdas=None):
    lambdas = LAMBDAS if lambdas is None else lambdas
    out = {"motion": [coefficients_1d(lambda X, k=k: motion_value(X, k, w, d), 4) for k in (0, 1)]}
    for name, twice in lambdas.items():
        out[name] = [coefficients_2d(lambda X, Y, r=r: pair_value(X, Y, r, twice, w), X_DEGREE, Y_DEGREE[r])
                     for r in range(8)]
    return out


def digest(arrays):
    data = {k: [[[[v.a, v.b] for v in row] for row in arr] for arr in v_] for k, v_ in sorted(arrays.items())}
    return sha256(json.dumps(data, separators=(",", ":")).encode()).hexdigest()


def main():
    arrays = all_arrays()
    motion = [certify(c) for c in arrays["motion"]]
    assert motion == EXPECTED_MOTION, motion
    total = sum(len(row) for c in arrays["motion"] for row in c)
    for name in LAMBDAS:
        counts = [certify(c) for c in arrays[name]]
        print(f"cut lambda = {name}: positive coefficients per row {counts}")
        assert counts == EXPECTED[name], counts
        total += sum(len(row) for c in arrays[name] for row in c)
    print(f"motion polynomials: positive coefficients {motion}")
    print(f"sha256 of all coefficient arrays: {digest(arrays)}")
    print(f"INTERPOLATE OK: {total} coefficients in Z[sqrt2], none negative, positive counts as in Table 3 for both cuts and both motion polynomials")


if __name__ == "__main__":
    main()
