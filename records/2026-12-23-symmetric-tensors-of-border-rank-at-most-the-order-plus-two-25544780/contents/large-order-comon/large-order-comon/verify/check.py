"""Ranks of the three differential matrices using homogeneous monomials."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import combinations_with_replacement
from math import comb, isqrt


def configurations():
    for n in (3, 4):
        points = [tuple(int(i == j) for j in range(n)) for i in range(n)]
        yield n, 3, points + [(1,) * n]
    yield 3, 5, [(0, 0, 1)] + [(1, t, t ** 3) for t in range(6)]


def matrix(n, d, points, p):
    assert all(len(point) == n for point in points)
    powers = [tuple(term.count(i) for i in range(n))
              for term in combinations_with_replacement(range(n), d)]
    rows = []
    for point in points:
        for i in range(n):
            row = []
            for powerset in powers:
                entry = powerset[i]
                if entry:
                    for j, x in enumerate(point):
                        entry *= x ** (powerset[j] - (i == j))
                row.append(entry % p)
            rows.append(row)
    return rows


def rank(rows, p):
    assert p > 1 and all(p % k for k in range(2, isqrt(p) + 1))
    if not rows:
        return 0
    a = [[x % p for x in row] for row in rows]
    width = len(a[0])
    assert all(len(row) == width for row in a)
    size = 0
    for j in range(width):
        pivot = next((i for i in range(size, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[pivot], a[size] = a[size], a[pivot]
        inverse = pow(a[size][j], -1, p)
        for i in range(size + 1, len(a)):
            c = a[i][j] * inverse % p
            for k in range(j, width):
                a[i][k] = (a[i][k] - c * a[size][k]) % p
        size += 1
    return size


def certify(n, d, points, p=101):
    assert n > 0 and 0 < d < p and points
    rows = matrix(n, d, points, p)
    value = rank(rows, p)
    assert value == comb(n + d - 1, d)
    return value


if __name__ == "__main__":
    ranks = [certify(*item) for item in configurations()]
    assert ranks == [10, 20, 21]
    print("The gradient ranks modulo 101 are 10, 20 and 21.")
