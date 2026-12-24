"""Exact checks for both cubics. Python 3.8+, standard library."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import combinations_with_replacement as mon, product
from math import isqrt, prod
from pathlib import Path

B = (1, 7, 16, 20, 23, 24, 25)
H = (1, 2, 3, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27)
DATA = Path(__file__).with_name("rows.txt")


def prime(p):
    assert p > 1 and all(p % i for i in range(2, isqrt(p) + 1))


def det(matrix, p=None):
    """Bareiss over the integers, forward elimination modulo p."""
    a = [list(row) for row in matrix]
    n = len(a)
    assert n and all(len(row) == n for row in a)
    sign, prev, acc = 1, 1, 1
    if p:
        a = [[z % p for z in row] for row in a]
    for j in range(n - 1):
        k = next((i for i in range(j, n) if a[i][j]), None)
        if k is None:
            return 0
        if k != j:
            a[j], a[k] = a[k], a[j]
            sign = -sign
        pivot = a[j][j]
        if p:
            acc = acc * pivot % p
            inv = pow(pivot, -1, p)
        tail = a[j][j + 1:]
        for i in range(j + 1, n):
            b = a[i][j]
            if p:
                if b:
                    q = b * inv % p
                    a[i][j + 1:] = [(x - q*y) % p for x, y in zip(a[i][j + 1:], tail)]
            else:
                for l, y in enumerate(tail, j + 1):
                    a[i][l], rem = divmod(pivot*a[i][l] - b*y, prev)
                    assert not rem
        prev = pivot
    value = sign * acc * a[-1][-1]
    return value % p if p else value


def kernel(matrix, p, vectors=True):
    """A basis of the right kernel, or just the rank."""
    a = [[z % p for z in row] for row in matrix]
    n = len(a[0])
    assert all(len(row) == n for row in a)
    pivots = []
    for j in range(n):
        k = len(pivots)
        i = next((r for r in range(k, len(a)) if a[r][j]), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        inv = pow(a[k][j], -1, p)
        tail = [inv*z % p for z in a[k][j:]]
        a[k][j:] = tail
        for r in range(k + 1, len(a)):
            q = a[r][j]
            if q:
                a[r][j:] = [(x - q*y) % p for x, y in zip(a[r][j:], tail)]
        pivots.append(j)
    if not vectors:
        return len(pivots)
    out = []
    for j in range(n):
        if j not in pivots:
            v = [int(i == j) for i in range(n)]
            for c, row in reversed(list(zip(pivots, a))):
                v[c] = -sum(x*y for x, y in zip(row, v)) % p
            assert all(sum(x*y for x, y in zip(row, v)) % p == 0 for row in matrix)
            out.append(v)
    return out


def cyclic(b=B, h=H, levels=(0, 3, 1)):
    assert len(b) == 7 and len(set(b)) == 7 and len(h) == 21
    assert set(h) == {(i+j) % 29 for i in b for j in b}
    assert set(h) == set(range(1, 29)) - {29-i for i in b} and set(b) <= set(h)
    slots = [(0, i) for i in b] + [(1, -j) for j in h] + [(2, 0)]
    assert len(slots) == 29
    nz = 0
    for triple in product(slots, repeat=3):
        types, freq = zip(*triple)
        weight = sum(levels[i] for i in types)
        selected = sum(freq) % 29 == 0
        target = (types == (2, 2, 2) or
                  (types.count(0) == 2 and types.count(1) == 1 and sum(freq) % 29 == 0))
        assert not selected or weight >= 3
        assert (selected and weight == 3) == target
        nz += target
    assert nz == 148
    relations = []
    for i in b:
        pairs = [(x, y) for x, y in mon(b, 2) if x != y and (x+y-2*i) % 29 == 0]
        assert len(pairs) == 1 and set(pairs[0]) == {7*i % 29, 24*i % 29}
        if i != 24:
            relations.append([2*(z == i) - pairs[0].count(z) for z in b[1:]])
    assert {pow(7, i, 29) for i in range(7)} == set(b)
    assert abs(det(relations)) == 29
    return len(slots)**3, nz


def read_input(path=DATA):
    rows = [list(map(int, row.split())) for row in path.read_text().splitlines()]
    assert len(rows) == 16 and all(len(row) == 8 for row in rows)
    assert rows[0] == [1] + [0]*7 and [x[0] for x in rows] == [1]*15 + [0]
    return rows


def points(rows, t):
    return rows[:14] + [[a + t*b for a, b in zip(*rows[14:])]]


def monomial(u, s):
    return prod(u[j] for j in s)


def deriv(u, s, y):
    return sum(y[j]*monomial(u, s[:k] + s[k+1:]) for k, j in enumerate(s))


def jac(rows, t):
    u = points(rows, t)
    out = []
    for s in mon(range(8), 3):
        row = []
        for x in u:
            part = [0]*8
            for k, j in enumerate(s):
                part[j] += monomial(x, s[:k] + s[k+1:])
            row.extend(part)
        out.append(row)
    assert len(out) == 120 and all(len(row) == 120 for row in out)
    return out


def trim(a, p):
    a = [t % p for t in a]
    while a and not a[-1]:
        a.pop()
    return a


def rem(a, b, p):
    c = trim(a, p)
    inv = pow(b[-1], -1, p)
    while len(c) >= len(b):
        q = c[-1]*inv % p
        c[-len(b):] = [(x-q*y) % p for x, y in zip(c[-len(b):], b)]
        c = trim(c, p)
    return c


def mul(a, b, f, p):
    c = [0]*(len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return rem(c, f, p)


def irreducible(f, p):
    """A degree-16 divisor of X^(p^16)-X with no factor from X^(p^8)-X."""
    assert len(f) == 17 and f[-1] % p
    x = [0, 1]
    t = x
    for i in range(1, 17):
        out = [1]
        for bit in bin(p)[2:]:
            out = mul(out, out, f, p)
            if bit == "1":
                out = mul(out, t, f, p)
        t = out
        if i == 8:
            a, b = f, trim([z-(k == 1) for k, z in enumerate(t + [0, 0])], p)
            while b:
                a, b = b, rem(a, b, p)
            assert len(a) == 1
    assert t == x


def polynomial(rows):
    p = 79
    prime(p)
    d0, d1 = det(jac(rows, 0)), det(jac(rows, 1))
    assert d0 < 0 < d1
    samples = [det(jac(rows, j), p) for j in range(17)]
    assert samples[:2] == [d0 % p, d1 % p]
    vand = [[pow(i, k, p) for k in range(17)] + [-v] for i, v in enumerate(samples)]
    v, = kernel(vand, p)
    assert v[-1] == 1
    irreducible(v[:-1], p)
    return tuple(v[:-1])


def special(rows, p, t):
    prime(p)
    mat = jac(rows, t)
    ws = kernel(mat, p)
    assert len(ws) == 1
    w = ws[0]
    # Since J is quadratic, J(t+1) - J(t-1) = 2 J'(t).
    col = [sum((a-b)*z for a, b, z in zip(x, y, w))
           for x, y in zip(jac(rows, t+1), jac(rows, t-1))]
    assert kernel([row + [z] for row, z in zip(mat, col)], p, False) == 120
    return [x[1:] for x in points(rows, t)], [w[8*i+1:8*i+8] for i in range(15)]


def evaluate(pair, k, p):
    x, y = pair
    labels = list(mon(range(7), k))
    vals = [[monomial(u, s) % p for s in labels] for u in [y[0]] + x[1:]]
    vals += [[deriv(u, s, v) % p for s in labels] for u, v in zip(x[1:], y[1:])]
    assert len(vals) == 29
    return vals


def hilbert(pair, p):
    assert kernel(evaluate(pair, 1, p), p, False) == 7
    quadrics = kernel(evaluate(pair, 2, p), p)
    assert len(quadrics) == 7
    assert kernel(evaluate(pair, 4, p), p, False) == 29
    idx = {m: i for i, m in enumerate(mon(range(7), 5))}
    mats = []
    for t in mon(range(7), 3):
        addresses = [idx[tuple(sorted(s+t))] for s in mon(range(7), 2)]
        for q in quadrics:
            row = [0]*len(idx)
            for i, z in zip(addresses, q):
                row[i] = z
            mats.append(row)
    assert (len(mats), len(idx)) == (588, 462)
    assert kernel(mats, p, False) == 433
    return 21, 29, 433


if __name__ == "__main__":
    assert cyclic() == (24389, 148)
    print("The 24389 entries agree, with 148 nonzero and exponent index 29.")
    data = read_input()
    coeff = polynomial(data)
    assert coeff == (26, 40, 66, 73, 46, 23, 23, 14, 25, 64, 6, 42, 76, 27, 37, 69, 2)
    print("Opposite determinant signs at 0 and 1. Degree 16, irreducible modulo 79.")
    assert hilbert(special(data, 10007, 9167), 10007) == (21, 29, 433)
    print("The ranks at 9167 modulo 10007 are 119, 120, 7, 21, 29 and 433.")

