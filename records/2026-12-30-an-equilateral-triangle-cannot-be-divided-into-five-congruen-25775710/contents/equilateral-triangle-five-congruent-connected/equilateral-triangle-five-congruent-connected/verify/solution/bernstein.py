"""Third calculation on selected paths, using integer polynomial signs across each entire angular interval."""

import argparse
import json
import sys
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("enable assertions")
sys.dont_write_bytecode = True

from spot import (
    A,
    B,
    C,
    Fxy,
    I,
    Instance,
    O,
    Poly,
    R,
    S,
    Z,
    center,
    dot,
    lam,
    mul,
    scale,
    strict,
    sub,
)

ZERO = (0, 0, 0)


def terms(deg):
    return product(*(range(1 + 2 * n) for n in deg))


def bump(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def convolve(a, b):
    c = {}
    for i, u in a.items():
        for j, v in b.items():
            t = bump(i, j)
            c[t] = c.get(t, 0) + u * v
    return c


class Row:
    """Numerator in three pairs of homogeneous variables, divided by
    angle denominators to powers 'deg'. The monomials are
    prod_i s_i^(2*deg_i-k_i) t_i^k_i, indexed by k.
    """

    def __init__(self, ring, deg, c):
        self.ring = ring
        self.deg = deg
        self.c = c

    def lift(self, p):
        if p == self.deg:
            return self.c
        delta = sub(p, self.deg)
        assert min(delta) >= 0
        return convolve(self.c, self.ring.denom(delta))

    def __add__(self, z):
        z = self.ring.wrap(z)
        p = tuple(map(max, self.deg, z.deg))
        c = self.lift(p).copy()
        for k, v in z.lift(p).items():
            c[k] = c.get(k, 0) + v
        return Row(self.ring, p, c)

    __radd__ = __add__

    def __neg__(self):
        return -1 * self

    def __sub__(self, z):
        return self + -z

    def __rsub__(self, z):
        return z + (-self)

    def __mul__(self, z):
        if isinstance(z, Row):
            assert z.ring is self.ring
            return Row(self.ring, bump(self.deg, z.deg), convolve(self.c, z.c))
        assert isinstance(z, (int, F))
        return Row(self.ring, self.deg, {k: v * z for k, v in self.c.items()})

    __rmul__ = __mul__

    def __truediv__(self, z):
        return self * F(1, z)

    def __eq__(self, z):
        return all(v == 0 for v in (self - z).c.values())

    def __le__(self, z):
        return all(v >= 0 for v in (z - self).c.values())


class Ring:
    def __init__(self, t, j):
        assert t in (0, 2, 3) and len(j) == 2 + int(t != 0)
        assert all(0 <= cell < 72 and h > 0 for cell, h in j)
        assert t == 0 or j[0][0] % 36 < 6
        self.units = []
        self.box = j
        self.t = t
        self.memo = {ZERO: {ZERO: 1}}
        self.L = [I, Fxy if t == 3 else R]
        if not t:
            self.L.append(mul(R, R))
        for i, (cell, h) in enumerate(j):
            e, slot = divmod(cell, 36)
            sector, k = divmod(slot, 6)
            knots = (0, 107, 227, 367, 533, 738, 1000)
            depth = 1 << (h.bit_length() - 1)
            w = knots[k + 1] - knots[k]
            left = knots[k] * depth + w * (h - depth)
            right = left + w
            d = 1000 * depth
            den = (
                d * d + left * d + left * left,
                2 * d * d + (left + right) * d + 2 * left * right,
                d * d + right * d + right * right,
            )
            assert min(den) > 0
            q = tuple(int(i == a) for a in range(3))

            def entries(nums, q=q):
                return {scale(k, q): v for k, v in enumerate(nums)}

            self.units.append(entries(den))
            a = Row(
                self,
                q,
                entries(
                    (
                        d * d - left * left,
                        2 * d * d - 2 * left * right,
                        d * d - right * right,
                    )
                ),
            )
            b = Row(
                self,
                q,
                entries(
                    (
                        2 * left * d + left * left,
                        2 * d * (left + right) + 2 * left * right,
                        2 * right * d + right * right,
                    )
                ),
            )
            L = (a, -b, b, a + b)
            for _ in range(sector):
                L = mul(Z, L)
            if e:
                L = mul(L, S)
            assert L[0] * L[3] - L[1] * L[2] == 1 - 2 * e
            for vec in (B, C, (1, 1)):
                x, y = vec
                u, v = L[0] * x + L[1] * y, L[2] * x + L[3] * y
                assert u * u + v * v + u * v == x * x + y * y + x * y
            self.L.append(L)
        assert len(self.L) == 5

        def inverse(m):
            a, b, c, d = m
            s = a * d - b * c
            assert s == 1 or s == -1
            return scale(1 if s == 1 else -1, (d, -b, -c, a))

        self.mat = {
            (j, i): (I if i == j else mul(self.L[j], inverse(self.L[i])))
            for j in range(5)
            for i in range(5)
        }

    def denom(self, deg):
        if deg not in self.memo:
            i = next(k for k in range(3) if deg[k])
            p = list(deg)
            p[i] -= 1
            self.memo[deg] = convolve(self.units[i], self.denom(tuple(p)))
        return self.memo[deg]

    def wrap(self, z):
        if isinstance(z, Row):
            assert z.ring is self
            return z
        assert isinstance(z, (int, F))
        return Row(self, ZERO, {ZERO: z})


def clear(r):
    d = lcm(*(z.denominator for z in r))
    w = tuple(z.numerator * (d // z.denominator) for z in r)
    h = gcd(*w)
    assert h > 0
    return tuple(z // h for z in w)


def table(ring, calc):
    # All requested rows are affine in [v,x] at fixed angles. Recover
    # each coefficient from the value at zero and the unit vectors.
    dim = 6 if ring.t else 4
    values = []
    for k in range(-1, dim + 2):
        point = tuple(F(int(k == j)) for j in range(dim + 2))
        vals = [ring.wrap(v) for v in calc(point[:dim], point[dim:])]
        values.append(vals)
    assert len(values[0]) and all(len(y) == len(values[0]) for y in values)
    for column in zip(*values):
        p = tuple(map(max, zip(*(r.deg for r in column))))
        n = [r.lift(p) for r in column]
        for i in terms(p):
            x = n[0].get(i, 0)
            yield clear((x, *(u.get(i, 0) - x for u in n[1:])))


class Trial(Instance):
    def __init__(self, ring, v, branch):
        self.c = center(ring.t, v)
        self.t = ring.t
        self.v = v
        self.m = ring.mat
        self.L = ring.L
        self.branch = branch
        self.ring = ring

    def bound(self, i, j, d):
        assert 0 <= i < j < 5 and j >= (2 if self.t else 3) and d > 0
        a, b, c, e = self.m[j, i]
        assert a * e - b * c == 1
        assert self.ring.wrap(2 - a - e) <= d * d

    def cut_result(self, w, num, h):
        if w[0] == "A":
            i = int(w[1])
            assert i == 0 or self.t and i == 2
            q = self.simple(w[2], i, (A, B, C)[i])
        elif w[0] == "D":
            i, j = map(int, w[1:])
            assert i in (0, 1, 2)
            d = F(num, 10**6)
            self.bound(i, j, d)
            assert d <= F(1, 6)
            q = lam(self.act(j, i, (A, B, C)[i]))[i] - F(9143, 10000) - d / 2
        else:
            assert w[0] == "Q" and self.t == 0
            n = int(w[1])
            u, e = self.branch
            assert 0 <= n < 6 or n == 6 and e
            if n == 6:
                q = (2 * e - 3) * (lam(self.c[3])[u] - F(1, 3))
            else:
                k = n // 2
                q = lam(self.act(4, 3, O))[k] - F(1, 3)
                if e == 0:
                    q += 2 * (lam(self.c[3])[k] - F(1, 3))
                q *= (-1) ** n
        return [q + dot(h, (F(1), *self.v)) / 8192]

    def signs(self, x, end):
        w, *args = end.split()
        args = list(map(int, args))
        if w[0] in "WT":
            if w[0] == "T":
                assert w[1] == "0" or self.t and w[1] == "2"
            return self.word(w, x)
        c = self.c
        if w == "C":
            assert len(args) == 1 and 0 <= args[0] < 15
            i, j = divmod(args[0], 3)
            return [lam(c[i])[j] - F(351, 500)]
        if w == "V":
            assert len(args) == 6 and all(0 <= z <= 10**6 for z in args)
            t = center(self.t, tuple(F(z, 10**6) for z in args))

            def sq(v):
                a, b = v
                return a * a + b * b + a * b

            # Difference of two squares is affine, since only one center varies.
            return [
                4 * sum(sq(sub(a, O)) - sq(sub(a, b)) for a, b in zip(c, t))
                - F(1393, 1000)
            ]
        if w[0] == "Y":
            i, j = map(int, w[1:])
            d = F(args[0], 10**6)
            assert d <= F(1, 2)
            self.bound(i, j, d)
            return [
                F(85, 1000) - d / 6 + h * (y - F(1, 3))
                for h in (-1, 1)
                for y in lam(self.act(j, i, O))
            ]
        if w[0] == "G":
            i, j, k = map(int, w[1:])
            d, r = F(args[0], 10**6), F(args[1], 1000)
            assert self.t == 2 and 0 <= k < 3
            assert d <= F(39, 1000) and 0 < r <= F(1, 2)
            self.bound(i, j, d)
            a, b = lam(c[i]), lam(c[j])
            diff = sub(b, a)
            return [
                z
                for h in (-1, 1)
                for z in (
                    r - a[k] + h * diff[(k + 1) % 3],
                    F(49, 1000) - F(6, 5) * d - r * r / 4 + h * diff[k],
                )
            ]
        if w == "B":
            assert self.t == 0
            a, b, l, d = self.m[4, 3]
            assert a * d - b * l == 1
            sine = self.ring.wrap(l)
            s = 1 if sine.c[ZERO] > 0 else -1
            return [-a - d, s * l]
        if w == "L":
            assert self.t == 2
            ids = [i for i, _ in self.ring.box]
            assert ids in [[36, 23, 60], [36, 48, 60]]
            codes = [3, 2 if ids[1] == 23 else 4, 5]
            denom, sz = (14000, 143) if ids[1] == 23 else (13500, 180)
            high = []
            for i, g in enumerate(codes, 2):
                # Relative turn to the exact nearby symmetry.
                inverse = (I, mul(R, R), R, S, mul(R, S), mul(mul(R, R), S))[g]
                a, b, l, d = mul(self.L[i], inverse)
                assert a * d - b * l == 1
                sign = -1 if g == 2 else 1
                assert self.ring.wrap(-sign * l) <= 0
                top = self.ring.wrap(2 + a + d)
                assert min(top.c.values()) > 0 and len(top.c) == 3
                v = max(F(2) * sign * l.c[k] / top.c[k] for k in top.c)
                assert 0 <= v <= F(denom, 10**6)
                high.append(v)
            return [
                F(sz, 1000)
                - sum(high)
                - 3
                + sum(lam(self.act(i, 0, A))[g % 3] for i, g in enumerate(codes, 2))
            ]
        assert w == "F" and self.t == 0
        t, j, k, n = args
        assert 0 <= t <= 5

        def small(y, r):
            a, b = y
            return [
                r * F(193, 100) + s * z
                for s in (-1, 1)
                for z in (a - b, 2 * a + b, a + 2 * b)
            ] + [r * F(1114, 1000) + s * z for s in (-1, 1) for z in (a, b, a + b)]

        if t == 0:
            assert self.branch[1] in (1, 2)
            return [F(43, 1000) + s * (z - F(1, 3)) for z in lam(c[3]) for s in (-1, 1)]
        if t == 1:
            assert self.branch[1] == 0 and 3 <= j <= 4 and 0 <= k < 6
            r = F(86, 100) * (-1) ** k * (lam(self.act(j, 0, A))[k // 2] - F(1, 3))
            return [
                r + s * z
                for s in (-1, 1)
                for z in sub(lam(self.act(3, 0, A)), lam(self.act(4, 0, A)))
            ]
        if t == 2:
            assert 0 <= j < 3 and 60 <= k <= 125 and 1 <= n < 300
            a = 1 - 3 * F(k, 1000)
            assert F(1, 12) - F(3, 5) * F(n, 1000) ** 2 > F(5, 2) * (
                a**4 / 12 - F(68, 1000) * (a * a - F(2, 5)) ** 2
            )
            return small(sub(c[0], O), F(n, 1000)) + [
                lam(self.act(i, 0, z))[j] - F(k, 1000)
                for i in (3, 4)
                for z in (A, B, C)
            ]
        assert self.branch[1] == 0 and 0 <= j <= 2 and 0 <= k <= 6
        self.bound(j, 3, F((15, 30, 50)[t - 3], 1000))
        r = F(((120, 116, 115) if k == 6 else (124, 121, 115))[t - 3], 1000)
        extra = (
            [] if k == 6 else [(-1) ** k * (lam(c[0])[k // 2] - F(1, 3)) - F(104, 1000)]
        )
        return small(sub(c[3], O), F(40, 1000)) + small(sub(c[3], c[j]), r) + extra


def certify(poly, rows, free):
    rows = list(dict.fromkeys(rows))
    assert rows
    assert poly.v
    for v in poly.v:
        z = []
        for r in rows:
            a, b = r[-2:]
            c = dot(r[:-2], v)
            if a == b == 0:
                assert c > 0
            else:
                assert free
                z.append((c, c + a * v[0], c + b * v[0]))
        if free:
            # Start with just the three sides. Add a violated coefficient
            # from the full list until the rational point passes them all.
            test = z[:3]
            while True:
                x, y = strict(test)
                den = x.denominator * y.denominator
                i = x.numerator * y.denominator
                j = y.numerator * x.denominator
                u = den - i - j
                prev = len(test)
                for r in z:
                    if r[0] * u + r[1] * i + r[2] * j <= 0:
                        test.append(r)
                        if len(test) >= prev + 8:
                            break
                if len(test) == prev:
                    break
                assert len(test) <= len(z)
    return len(rows) * len(poly.v)


@lru_cache(None)
def region(items):
    head, *steps = items
    t, *a = map(int, head.split()[1:])
    assert head.startswith("P ") and len(a) == 4 + 2 * (t != 0)
    idx = list(zip(a[::2], a[1::2]))
    poly = Poly(t)
    branch = None
    count = 0
    for step in steps:
        if step[0] in "HSZ":
            s, side = step.split(" /")
            i = int(side)
            if s[0] == "Z":
                assert t == 0 and branch is None and i in (0, 1, 2)
                assert s[1] in "012" and idx[0][0] // 36 != idx[1][0] // 36
                branch = int(s[1]), i
            elif s[0] == "H":
                assert i in (0, 1) and len(s.split()) == 2 + poly.dim
                poly.cut(scale(2 * i - 1, tuple(map(int, s.split()[1:]))))
            else:
                h = int(s[1]) - (t == 0)
                assert 0 <= h < len(idx) and i in (0, 1)
                l, u = idx[h]
                idx[h] = l, 2 * u + i
        elif step == "J":
            assert t == 3
            for r in ((-1, 0, 10), (29, -100), (29, 0, -50), (-21, 100, 50)):
                poly.cut(r)
        else:
            assert step[0] in "ADQ"
            w, *p = step.split()
            num = int(p.pop(0)) if w[0] == "D" else None
            h = tuple(map(int, p))
            assert len(h) == 1 + poly.dim
            ring = Ring(t, idx)

            def values(v, x, ring=ring, br=branch, w=w, n=num, h=h):
                return Trial(ring, v, br).cut_result(w, n, h)

            count += certify(poly, table(ring, values), False)
            poly.cut(h)
    # Force checks of all active constraints, including degeneracies.
    assert len(list(poly.points())) == len(poly.v)
    return poly, Ring(t, idx), branch, count


def one(path):
    poly, ring, branch, n = region(tuple(path[:-1]))

    def values(v, x):
        return Trial(ring, v, branch).signs(x, path[-1])

    count = certify(poly, table(ring, values), path[-1][0] == "W")
    return len(poly.v), n, count


def alternatives(mutate):
    entries = json.loads(Path(__file__).with_name("alternatives.json").read_text())
    assert len(entries) == len({tuple(v[:-2]) for v in entries.values()}) == 12
    totals = [0] * 4
    for name, path in entries.items():
        a, b, c, row = map(int, name.split("_"))
        assert path[0] == f"P 2 {a} 1 {b} 1 {c} 1" and row >= 1
        first, second = path[-2:]
        assert first[0] == second[0] == "W" and first != second
        if mutate:
            first = "T0a"
        v, r, x = one(path[:-2] + [first])
        u, s, y = one(path[:-2] + [second])
        assert (v, r) == (u, s)
        print(name, v, r, x, y, flush=True)
        totals = [p + q for p, q in zip(totals, (v, r, x, y))]
    assert totals == [539, 62442, 189470, 191780]
    print("Both words pass on each of the twelve common paths", totals)


def main():
    cli = argparse.ArgumentParser()
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--all", action="store_true")
    group.add_argument("--long", action="store_true")
    group.add_argument("--alternatives", action="store_true")
    cli.add_argument("--mutate", action="store_true")
    cli.add_argument("keys", nargs="*")
    opt = cli.parse_args()
    if opt.alternatives:
        return alternatives(opt.mutate)
    path = "long_paths.json" if opt.long else "paths.json"
    choices = json.loads(Path(__file__).with_name(path).read_text())
    assert (
        len(choices)
        == len({tuple(p) for p in choices.values()})
        == (31 if opt.long else 33)
    )
    keys = (
        sorted(choices)
        if (opt.all or opt.long)
        else opt.keys or ["Nnested", "IG", "NL", "GP"]
    )
    if opt.mutate:
        choices[keys[0]][-1] = "T0a"
    vertices = restrictions = coefficients = 0
    for k in keys:
        v, r, c = one(choices[k])
        vertices += v
        restrictions += r
        coefficients += c
        print(k, v, r, c, flush=True)
    if opt.all:
        assert (vertices, restrictions, coefficients) == (1313, 253983, 109188)
    if opt.long:
        assert (vertices, restrictions, coefficients) == (1340, 209988, 1364746)
    print(
        len(keys),
        "paths,",
        vertices,
        "vertices,",
        restrictions,
        "restriction tests,",
        coefficients,
        "terminal coefficient tests",
    )


if __name__ == "__main__":
    main()
