"""Separate exact rational leaf tests. Sampled paths, no interval rounding."""

import argparse
import functools
import json
from fractions import Fraction as F
from itertools import product
from math import gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError("checks require assertions")
A, B, C = (0, 0), (1, 0), (0, 1)
O = (F(1, 3),) * 2
I = (1, 0, 0, 1)
R = (-1, -1, 1, 0)
S = (0, 1, 1, 0)
Z = (0, -1, 1, 1)
Fxy = (-1, -1, 0, 1)


def sub(u, v):
    return tuple(x - y for x, y in zip(u, v))


def add(u, v):
    return tuple(x + y for x, y in zip(u, v))


def scale(k, u):
    return tuple(k * x for x in u)


def lam(x):
    return (1 - sum(x), *x)


def squared(x, y=A):
    a, b = sub(x, y)
    return a * a + b * b + a * b


def mt(M, x):
    a, b, c, d = M
    u, v = x
    return (a * u + b * v, c * u + d * v)


def mul(L, M):
    a, b, c, d = M
    q, r = mt(L, (a, c))
    s, t = mt(L, (b, d))
    return (q, s, r, t)


def inv(L):
    a, b, c, d = L
    s = a * d - b * c
    assert s in (-1, 1)
    return scale(s, (d, -b, -c, a))


def about(M, x):
    return add(O, mt(M, sub(x, O)))


def ch2(L):
    a, b, c, d = L
    assert a * d - b * c == 1
    return squared((a, c), B)


def center(t, v):
    m, p = v[:2], v[2:4]
    r = about(Fxy if t == 3 else R, m)
    q = v[4:] if t else about(R, r)
    return m, r, q, p, sub(scale(5, O), add(add(m, r), add(q, p)))


def dot(f, u):
    assert len(f) == len(u)
    return sum(x * y for x, y in zip(f, u))


def rank(rows):
    # Fraction-free Gaussian elimination. These rows include the affine constant.
    a = {}
    for row in rows:
        for i in range(len(row)):
            x = row[i]
            if x:
                if i in a:
                    r = a[i]
                    row = sub(scale(r[i], row), scale(x, r))
                else:
                    a[i] = row
                    break
    return len(a)


class Poly:
    """Each vertex consists of integer homogeneous coordinates and its active facets."""

    def __init__(self, t):
        self.dim = d = 6 if t else 4
        self.faces = []
        self.v = {}
        for q in product([(18, 1), (1, 18), (1, 1)], repeat=d // 2):
            self.v[(20,) + sum(q, ())] = set()
        for i in range(0, d, 2):
            for a, b, c in ((-1, 20, 0), (-1, 0, 20), (19, -20, -20)):
                x = (a,) + (0,) * i + (b, c) + (0,) * (d - i - 2)
                self.cut(x)
        # Derive the last center condition by sampling the affine coefficients.
        for k in range(3):

            def h(v, k=k):
                return 60 * lam(center(t, v)[-1])[k] - 3

            v = [0] * d
            f = [h(v)]
            for i in range(d):
                v[i] = 1
                f.append(h(v) - f[0])
                v[i] = 0
            assert all(int(c) == c for c in f)
            self.cut(tuple(map(int, f)))
        if t == 3:
            self.cut((9, -20, -10))

    def cut(self, f):
        f = f + (0,) * (self.dim + 1 - len(f))
        p = len(self.faces)
        self.faces.append(f)
        lo, hi = [], []
        nextv = {}
        for v, act in self.v.items():
            u = dot(f, v)
            if u > 0:
                hi.append((v, act, u))
                nextv[v] = act
            elif u < 0:
                lo.append((v, act, u))
            else:
                nextv[v] = act | {p}
        for (v, a, r), (w, b, s) in product(hi, lo):
            shared = a & b
            if len(shared) < self.dim - 1:
                continue
            # Recompute adjacency here from all common equalities.
            if rank([self.faces[j] for j in shared]) != self.dim - 1:
                continue
            x = sub(scale(r, w), scale(s, v))
            g = gcd(*x)
            y = tuple(k // g for k in x)
            assert y[0] > 0 and dot(f, y) == 0
            assert y not in nextv
            nextv[y] = shared | {p}
        self.v = nextv

    def points(self):
        for v, a in self.v.items():
            assert rank([self.faces[j] for j in a]) == self.dim
            assert all(
                dot(f, v) == 0 if j in a else dot(f, v) > 0
                for j, f in enumerate(self.faces)
            )
            yield tuple(F(k, v[0]) for k in v[1:])


@functools.lru_cache(None)
def actual(i, h, end):
    if i is None:
        return mul(R, R)
    d, slot = divmod(i, 36)
    sector, j = divmod(slot, 6)
    knot = [F(n, 1000) for n in [0, 107, 227, 367, 533, 738, 1000]]
    a, b = knot[j : j + 2]
    for t in bin(h)[3:]:
        mid = (a + b) / 2
        if t == "0":
            b = mid
        else:
            a = mid
    r = (a, b)[end]
    u = 1 + r + r * r
    x = (1 - r * r) / u
    y = (2 * r + r * r) / u
    L = (x, -y, y, x + y)
    for _ in range(sector):
        L = mul(Z, L)
    if d:
        L = mul(L, S)
    assert all(squared(mt(L, w)) == squared(w) for w in (B, C, (1, 1)))
    return L


def angles(t, j):
    # All two, or all three, angles independently take both endpoints.
    for e in product(range(2), repeat=len(j)):
        a = [actual(i, h, b) for (i, h), b in zip(j, e)]
        yield [I, Fxy if t == 3 else R] + ([] if t else [mul(R, R)]) + a


def strict(triples):
    # A row is represented by its exact values at the three parent corners.
    # Eliminate y from all strict lower/upper pairs, then intersect intervals for x.
    lo = []
    hi = []
    left = F(0)
    right = F(1)

    def cut(c, a):
        nonlocal left, right
        if a > 0:
            left = max(left, -F(c) / a)
        elif a < 0:
            right = min(right, -F(c) / a)
        else:
            assert c > 0

    for a, b, c in triples:
        u = b - a
        v = c - a
        if v > 0:
            lo.append((a, u, v))
        elif v < 0:
            hi.append((a, u, v))
        else:
            cut(a, u)
    for (a, b, c), (p, q, r) in product(lo, hi):
        cut(p * c - r * a, q * c - r * b)
    assert left < right
    x = (left + right) / 2
    slot = max((-a - b * x) / c for a, b, c in lo)
    h = min((-a - b * x) / c for a, b, c in hi)
    assert slot < h
    y = (h + slot) / 2
    assert all(a + (b - a) * x + (c - a) * y > 0 for a, b, c in triples)
    return x, y


class Instance:
    """Evaluate a contradiction at a concrete placement, with no Taylor expansion."""

    def __init__(self, t, L, v, branch):
        self.c = center(t, v)
        self.t = t
        self.L = L
        self.v = v
        self.branch = branch
        self.m = {(j, i): mul(L[j], inv(L[i])) for j in range(5) for i in range(5)}

    def act(self, j, i, x):
        return add(self.c[j], mt(self.m[j, i], sub(x, self.c[i])))

    def simple(self, k, i, x):
        j, slot = divmod(ord(k) - 97, 3)
        h = [0, 2, 3, 4] if self.t else [0, 3, 4]
        if j < len(h):
            return -lam(self.act(h[j], i, x))[slot]
        if self.t == 3 and k == "m":
            u, v = self.act(0, i, x)
            return F(4, 7) * (2 * u + v - 1)
        assert self.t == 0 and k == "j" and self.branch[1] in (1, 2)
        n, e = self.branch
        return (3 - 2 * e) * (lam(self.act(4, i, x))[n] - lam(self.act(3, i, x))[n]) / 2

    def word(self, w, x):
        checks = []
        it = iter(w)

        def digit():
            return int(next(it))

        def go(i, x):
            u = next(it)
            if u.islower():
                checks.append(self.simple(u, i, x))
                return
            if u == "M":
                s, j = digit(), digit()
                M = Fxy if self.t == 3 else R if s == 0 else mul(R, R)
                I, J = {3, 4}, {3, 4}
                if self.t == 3:
                    I = J = {2, 3, 4}
                if self.t == 2:
                    I, J = set(range(5)) - {s}, set(range(5)) - {1 - s}
                assert j in I
                y = about(M, self.act(j, i, x))
                for k in sorted(J):
                    go(k, y)
                return
            assert u in "PX"
            n = digit() if u == "P" else 1
            h, k, s = digit(), digit(), digit()
            assert h != k and 1 <= n <= 8
            if n > 1:
                assert 36 * ch2(self.m[h, k]) <= 1
            y = self.act(h, i, x)
            for _ in range(n - 1):
                y = self.act(h, k, y)
            y = self.act(s, k, y)
            checks.extend(lam(y))
            for j in range(5):
                if j != s:
                    go(j, y)

        if next(it) == "W":
            checks.extend(lam(x))
            for i in range(5):
                go(i, x)
        else:
            assert w[0] == "T"
            i = digit()
            assert i in (0, 2)
            go(i, (A, B, C)[i])
        assert next(it, None) is None and checks
        return checks

    def restriction(self, w, num, plane):
        if w[0] == "A":
            i = int(w[1])
            value = self.simple(w[2], i, (A, B, C)[i])
        if w[0] == "D":
            i, j = map(int, w[1:])
            d = F(num, 1000000)
            assert ch2(self.m[j, i]) <= d * d and d <= F(1, 6)
            value = lam(self.act(j, i, (A, B, C)[i]))[i] - F(9143, 10000) - d / 2
        if w[0] == "Q":
            k = int(w[1])
            u, e = self.branch
            if k == 6:
                value = (2 * e - 3) * (lam(self.c[3])[u] - F(1, 3))
            else:
                n = k // 2
                value = lam(self.act(4, 3, O))[n] - F(1, 3)
                if e == 0:
                    value += 2 * (lam(self.c[3])[n] - F(1, 3))
                value *= (-1) ** k
        assert value + dot(plane, (F(1), *self.v)) / 8192 > 0

    def end(self, row):
        w, *n = row.split()
        args = list(map(int, n))
        c = self.c
        if w[0] == "T":
            assert min(self.word(w, A)) > 0
        elif w[0] == "W":
            x = strict(list(zip(*(self.word(w, u) for u in (A, B, C)))))
            assert min(self.word(w, x)) > 0
        elif w == "V":
            assert 4 * sum(squared(a, O) for a in c) > F(1393, 1000)
        elif w == "C":
            i, j = divmod(args[0], 3)
            assert lam(c[i])[j] > F(351, 500)
        elif w == "B":
            assert 2 < ch2(self.m[4, 3]) < 4
        elif w == "F":
            t, j, k, n = args
            assert 0 <= t <= 5
            if t == 0:
                assert squared(c[3], O) < F(43, 1000) ** 2
            if t == 1:
                assert squared(self.act(3, 0, A), self.act(4, 0, A)) < squared(
                    self.act(j, 0, A), O
                )
            if t == 2:
                assert all(
                    lam(self.act(i, 0, z))[j] > F(k, 1000)
                    for i in [3, 4]
                    for z in [A, B, C]
                )
                a = 1 - 3 * F(k, 1000)
                assert F(1, 12) - F(3, 5) * squared(c[0], O) > F(5, 2) * (
                    a**4 / 12 - F(68, 1000) * (a * a - F(2, 5)) ** 2
                )
            if t >= 3:
                assert squared(c[3], O) < F(40, 1000) ** 2
                assert ch2(self.m[3, j]) <= F((15, 30, 50)[t - 3], 1000) ** 2
                if k != 6:
                    assert squared(c[0], O) > F(9, 100) ** 2
                assert (
                    squared(c[3], c[j])
                    < F(((120, 116, 115) if k == 6 else (124, 121, 115))[t - 3], 1000)
                    ** 2
                )
        elif w[0] == "G":
            i, j, k = map(int, w[1:])
            d = F(args[0], 1000000)
            assert ch2(self.m[j, i]) <= d * d and d <= F(39, 1000)
            a, b = map(lam, (c[i], c[j]))
            h = (k + 1) % 3
            D = sub(b, a)
            vals = [
                D[k] * (int(r == h) - a[h]) - D[h] * (int(r == k) - a[k])
                for r in range(3)
            ]
            assert min(max(vals), -min(vals)) < F(49, 1000) - F(6, 5) * d
        elif w[0] == "Y":
            i, j = map(int, w[1:])
            d = F(args[0], 1000000)
            assert ch2(self.m[j, i]) <= d * d and d <= F(1, 2)
            assert squared(self.act(j, i, O), O) < (F(85, 1000) - d / 6) ** 2
        elif w == "L":
            # Use 2 tan(alpha/2)/sqrt(3) directly as an upper bound on
            # the absolute angle divided by sqrt(3).
            codes = [0, 1, 3]
            bnd = []
            for i in range(2, 5):
                a, k = min(
                    (ch2(mul(self.L[i], inv(M))), b)
                    for b, M in enumerate(
                        (I, R, mul(R, R), S, mul(R, S), mul(mul(R, R), S))
                    )
                    if (M[0] * M[3] - M[1] * M[2])
                    == (self.L[i][0] * self.L[i][3] - self.L[i][1] * self.L[i][2])
                )
                m = mul(
                    self.L[i],
                    inv((I, R, mul(R, R), S, mul(R, S), mul(mul(R, R), S))[k]),
                )
                assert m[0] > 0
                assert m[2] * (-1 if i == 3 and k == 2 else 1) >= 0
                bnd.append(2 * abs(m[2]) / (2 + 2 * m[0] + m[2]))
                if i == 2:
                    assert k == 3
                else:
                    codes.append(k)
            assert codes in ([0, 1, 3, 2, 5], [0, 1, 3, 4, 5])
            # The displayed endpoint cases use only the two named caps.
            gamma, size = (14000, 143) if codes[3] == 2 else (13500, 180)
            assert max(bnd) <= F(gamma, 1000000)
            assert sum(
                1 - lam(self.act(i, 0, A))[codes[i] % 3] for i in range(2, 5)
            ) + sum(bnd) < F(size, 1000)
        else:
            raise ValueError(row)


@functools.lru_cache(None)
def process(p):
    # /0, /1, /2 in a saved path mean the first, second or third child.
    # The first child of H retains the nonpositive side of the cut.
    head, *path = p
    t, *ids = map(int, head.split()[1:])
    j = list(zip(ids[::2], ids[1::2]))
    assert t in (0, 2, 3) and len(j) == 2 + int(t > 0)
    poly = Poly(t)
    branch = None
    tri = 0
    for slot in path:
        if slot[0] in "HZS":
            slot, u = slot.split(" /")
            c = int(u)
            if slot.startswith("H "):
                poly.cut(scale(2 * c - 1, tuple(map(int, slot.split()[1:]))))
            if slot[0] == "Z":
                branch = (int(slot[1]), c)
            if slot[0] == "S":
                k = int(slot[1]) - int(t == 0)
                a, x = j[k]
                j[k] = (a, x * 2 + c)
        elif slot == "J":
            assert t == 3
            for q in ((-1, 0, 10), (29, -100), (29, 0, -50), (-21, 100, 50)):
                poly.cut(q)
        elif slot[0] in "ADQ":
            w, *f = slot.split()
            num = int(f.pop(0)) if slot[0] == "D" else None
            h = tuple(map(int, f))
            for v in poly.points():
                for L in angles(t, j):
                    z = Instance(t, L, v, branch)
                    z.restriction(w, num, h)
                    tri += 1
            poly.cut(h)
        else:
            raise ValueError(slot)
    return t, j, poly, branch, tri


def test(rows):
    t, j, p, br, r = process(tuple(rows[:-1]))
    tests = 0
    for v in p.points():
        for L in angles(t, j):
            z = Instance(t, L, v, br)
            z.end(rows[-1])
            tests += 1
    assert tests
    return r, tests, len(p.v)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--all", action="store_true")
    choice.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    data = json.loads(Path(__file__).with_name("paths.json").read_text())
    assert len(data) == 33 and len({tuple(p) for p in data.values()}) == 33
    keys = sorted(data) if args.all else ["Nnested", "NL", "IG", "GP"]
    if args.mutate:
        # Falsely assert that A has negative first coordinate under the identity.
        data["Nnested"][-1] = "T0a"
    count = 0
    for key in keys:
        _, tests, vertices = test(data[key])
        print(key, vertices, "vertices,", tests, "endpoint tests", flush=True)
        count += tests
    assert count == (9624 if args.all else 120 + 256 + 224 + 44)
    print(len(keys), "paths,", count, "terminal endpoint tests passed")


if __name__ == "__main__":
    main()
