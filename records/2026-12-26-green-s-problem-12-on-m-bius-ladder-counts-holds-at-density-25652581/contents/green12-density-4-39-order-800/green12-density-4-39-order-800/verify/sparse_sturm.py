#!/usr/bin/env python3
"""Sparse range (Theorem 3 of the paper): rational Sturm check of inequality (3.4).

Second, independent exact check of the 6361 sparse pairs. It builds B(h)/108 directly in Q[h]
from (3.1)-(3.3) of the paper (no substitution h = Cz, no Bernstein basis) and proves that it
has no root on [0, C] and is positive at both ends, by Sturm's theorem. It also checks that
F(h) > 0 on [0, C]. Pure Python standard library (fractions); no floating point.
"""
import sys
from fractions import Fraction as R

if not __debug__:
    sys.exit("Verification requires assertions. Run without -O.")


class Poly:
    """Polynomial with Fraction coefficients, lowest degree first."""

    def __init__(self, coeffs):
        c = [R(x) for x in coeffs]
        while c and c[-1] == 0:
            c.pop()
        self.c = c

    def degree(self):
        return len(self.c) - 1  # -1 for the zero polynomial

    def __bool__(self):
        return bool(self.c)

    def __call__(self, x):
        v = R(0)
        for a in reversed(self.c):
            v = v * x + a
        return v

    def __add__(self, o):
        o = o if isinstance(o, Poly) else Poly([o])
        n = max(len(self.c), len(o.c))
        return Poly([(self.c[i] if i < len(self.c) else 0) + (o.c[i] if i < len(o.c) else 0) for i in range(n)])

    __radd__ = __add__

    def __neg__(self):
        return Poly([-a for a in self.c])

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Poly) else Poly([o])))

    def __rsub__(self, o):
        return Poly([o]) - self

    def __mul__(self, o):
        if not isinstance(o, Poly):
            return Poly([a * R(o) for a in self.c])
        if not self.c or not o.c:
            return Poly([])
        out = [R(0)] * (len(self.c) + len(o.c) - 1)
        for i, a in enumerate(self.c):
            for j, b in enumerate(o.c):
                out[i + j] += a * b
        return Poly(out)

    __rmul__ = __mul__

    def __truediv__(self, s):
        return Poly([a / R(s) for a in self.c])

    def __pow__(self, k):
        out = Poly([1])
        for _ in range(k):
            out = out * self
        return out

    def derivative(self):
        return Poly([i * a for i, a in enumerate(self.c)][1:])

    def __mod__(self, d):
        assert d, "division by zero polynomial"
        r = list(self.c)
        while len(r) >= len(d.c):
            q = r[-1] / d.c[-1]
            shift = len(r) - len(d.c)
            for i, b in enumerate(d.c):
                r[shift + i] -= q * b
            assert r[-1] == 0
            r.pop()
            while r and r[-1] == 0:
                r.pop()
        return Poly(r)


def variations(chain, x):
    values = [f(x) for f in chain]
    signs = [v > 0 for v in values if v != 0]
    return sum(u != v for u, v in zip(signs, signs[1:]))


def positive(f, right):
    """True only if f > 0 on [0, right]: positive at both ends and no root inside (Sturm)."""
    assert right > 0
    if f(0) <= 0 or f(right) <= 0:
        return False
    seq = [f, f.derivative()]
    while seq[-1].degree() > 0:
        rem = -(seq[-2] % seq[-1])
        if not rem:
            return False  # common factor: refuse (it could hide a repeated root)
        seq.append(rem)
    assert seq[-1].degree() == 0
    return variations(seq, R(0)) == variations(seq, R(right))


def test(N, m, *, relax=False, weakened=False):
    C = R(N, m)
    d = (m * m - m) % (N - 1)
    mean = 1 + (C - 1) ** 2 / (N - 1)            # Y of (3.3), expanded
    if not relax:
        mean += R(N * d * (N - 1 - d), (N - 1) * m ** 4)
    if C > 11:
        a, b, s = R(13, 10), R(5, 4), 825
    elif C > 10:
        a, b, s = R(23, 20), R(11, 10), 585
    else:
        a, b, s = R(11, 10), R(1), 515
    h = Poly([0, 1])
    P = C ** 2 / m + (h - C / m) ** 2 / (1 - R(1, m))
    F = m ** 2 * P - 3 * C * m * h + 2 * C ** 2
    assert positive(F, C), (N, m, "F")
    lower = (3 * m * C ** 2 * P - 2 * C ** 4) / m ** 2
    if not weakened:
        lower = lower + F * F / (m ** 2 * (m - 1) * (m - 2))   # kappa(h) of (3.2)
    trial = R(64, 9) * a * b * h ** 2 - R(4, 3) * b * h ** 3 - (R(32, 9) * a * a * b + R(4, 3) * b * b) * h
    remainder = trial + h ** 2 * lower / 12 - C ** 2 * h ** 4 / 108 - R(1081, 1080) - (h - mean) * R(s, 108)
    return positive(remainder, C)


def main():
    # Controls: a positive polynomial, a narrow negative dip, a repeated root, a root at an end.
    x = Poly([0, 1])
    assert positive(x ** 2 - x + 1, 1)
    assert not positive((x - R(1, 3)) ** 2 - R(1, 10 ** 20), 1)
    assert not positive((2 * x - 1) ** 2, 1) and not positive(x ** 2, 1)
    assert not test(800, 82, relax=True) and not test(800, 82, weakened=True)
    count = old = 0
    for m in range(1, 801):
        for N in range(39 * m // 4 + 1, 801):    # 4N > 39m
            if N ** 6 >= m ** 10:                # m^5 <= N^3: the star count applies
                break
            assert 3 <= m <= 82
            assert test(N, m), (N, m)
            count += 1
            old += int(N <= 788)
    assert (old, count - old) == (6042, 319)
    print(f"Sturm check: {count} positive remainders on [0,N/m], including {count - old} with 789 <= N <= 800.")


if __name__ == "__main__":
    main()
