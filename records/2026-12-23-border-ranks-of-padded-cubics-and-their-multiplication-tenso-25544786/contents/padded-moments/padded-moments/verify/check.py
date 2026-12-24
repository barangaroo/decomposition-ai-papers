"""Exact modular checks of the interpolation bases and the cubic in six variables."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import combinations_with_replacement, combinations
from math import comb, isqrt

P = 1009


def stream(seed):
    while True:
        seed = (1664525 * seed + 1013904223) % (2**32)
        yield (seed >> 16) % 97 - 48


def unit(n, i):
    return [int(j == i) for j in range(n)]


def dot(x, y):
    assert len(x) == len(y)
    return sum(a * b for a, b in zip(x, y)) % P


def length(n):
    return max(2 * n, 1 + ((n + 1) * (n + 2) + 5) // 6) + int(n == 7)


def frame(n, seed=2):
    """First n columns of a product of rational Householder reflections."""
    m = length(n) - n
    g = stream(seed)
    cols = [unit(m, j) for j in range(n)]
    for _ in range(n + 2):
        v = [next(g) for _ in range(m)]
        norm = dot(v, v)
        assert norm
        for j, c in enumerate(cols):
            a = 2 * dot(v, c) * pow(norm, -1, P)
            cols[j] = [(b - a * d) % P for b, d in zip(c, v)]
    q = [list(row) for row in zip(*cols)]
    return [unit(n, i) for i in range(n)] + q


def check_frame(points, n):
    assert len(points) == length(n)
    assert all(len(x) == n for x in points)
    assert all(0 <= x < P for row in points for x in row)
    assert points[:n] == [unit(n, i) for i in range(n)]
    cols = list(zip(*points))
    for i, row in enumerate(cols):
        for j, col in enumerate(cols):
            assert (dot(row[:n], col[:n]) - dot(row[n:], col[n:])) % P == 0
            assert dot(row[n:], col[n:]) == int(i == j)
    lines = set()
    for x in points:
        assert any(x)
        a = pow(next(v for v in x if v), -1, P)
        lines.add(tuple(a * v % P for v in x))
    assert len(lines) == len(points)


def echelon(rows, width):
    basis = {}
    for row in rows:
        assert len(row) == width
        v = [x % P for x in row]
        for i, x in enumerate(v):
            if not x:
                continue
            if i not in basis:
                a = pow(x, -1, P)
                basis[i] = [z * a % P for z in v]
                break
            v[i+1:] = [(a - x * b) % P for a, b in zip(v[i+1:], basis[i][i+1:])]
            v[i] = 0
    return basis


def kernel(rows, width):
    piv = echelon(rows, width)
    for i in range(width):
        if i not in piv:
            v = unit(width, i)
            for j in sorted(piv, reverse=True):
                v[j] = -dot(piv[j], v) % P
            assert all(dot(row, v) == 0 for row in rows)
            yield v


def cubic_rank(points, monomials):
    size = len(monomials)
    assert len(set(monomials)) == size
    assert points and all(len(x) == len(points[0]) for x in points)

    def rows():
        for x in points:
            mat = [[0] * size for _ in x]
            for col, (i, j, k) in enumerate(monomials):
                mat[i][col] += x[j] * x[k]
                mat[j][col] += x[i] * x[k]
                mat[k][col] += x[i] * x[j]
            yield from mat

    rank = len(echelon(rows(), size))
    assert rank == size, (rank, size)
    return rank


def interpolate(n, seed=2):
    x = frame(n, seed)
    check_frame(x, n)
    # The coordinate points already exclude precisely the monomials
    # containing a square. This leaves only distinct indices.
    u = cubic_rank(x[n:], list(combinations(range(n), 3))) + n * n
    assert u == comb(n + 2, 3)
    # Also test the unreduced matrix without the coordinate shortcut.
    assert u == cubic_rank(x, list(combinations_with_replacement(range(n), 3)))
    v = None
    if n >= 8:
        g = stream(seed + 40)
        points = [a + [0, 0, 0] for a in x]
        points += [[next(g) for _ in range(n + 3)] for _ in range(n + 3)]
        mons = [m for m in combinations_with_replacement(range(n+3), 3) if m[-1] >= n]
        v = cubic_rank(points, mons)
        assert v == comb(n + 5, 3) - u
    return u, v


def products(f):
    """Check multiplication of apolar quadrics in ordinary monomial coordinates."""
    ix = range(6)
    pairs = list(combinations_with_replacement(ix, 2))
    h = [[f[tuple(sorted((a, b, j)))] for a, b in pairs] for j in ix]
    q = list(kernel(h, len(pairs)))
    assert len(q) == 15
    degree4 = {m: i for i, m in enumerate(combinations_with_replacement(ix, 4))}
    degree5 = {m: i for i, m in enumerate(combinations_with_replacement(ix, 5))}
    rows = []
    for u, v in combinations_with_replacement(q, 2):
        row = [0] * len(degree4)
        for a, x in zip(u, pairs):
            for b, y in zip(v, pairs):
                row[degree4[tuple(sorted(x + y))]] += a * b
        rows.append(row)
    r4 = len(echelon(rows, len(degree4)))
    assert r4 == len(rows) == 120, r4

    def multiples():
        for j in ix:
            loc = [degree5[tuple(sorted(m + (j,)))] for m in degree4]
            for row in rows:
                out = [0] * len(degree5)
                for u, val in zip(loc, row):
                    out[u] = val
                yield out

    r5 = len(echelon(multiples(), len(degree5)))
    assert r5 == len(degree5) == 252
    return r4, r5


def cubic(seed=123):
    g = stream(seed)
    return {m: next(g) for m in combinations_with_replacement(range(6), 3)}


def main():
    assert all(P % k for k in range(2, isqrt(P) + 1))
    ranks = [interpolate(n) for n in range(2, 11)]
    assert [x[0] for x in ranks] == [4, 10, 20, 35, 56, 84, 120, 165, 220]
    assert [x[1] for x in ranks[-3:]] == [166, 199, 235]
    assert products(cubic()) == (120, 252)
    print("Prime 1009. Full cubic ranks 4, 10, 20, 35, 56, 84, 120, 165, 220.")
    print("Residual ranks 166, 199, 235. Apolar product ranks 120, 252.")


if __name__ == "__main__":
    main()

