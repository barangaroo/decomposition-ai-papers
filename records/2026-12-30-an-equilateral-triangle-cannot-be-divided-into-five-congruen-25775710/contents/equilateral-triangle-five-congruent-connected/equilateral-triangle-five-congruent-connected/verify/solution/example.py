"""Exact checks of the illustration, independent of the main certificates."""

import sys
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

# Permutation of the input coordinates followed by a translation in sixths.
MAPS = [
    ((0, 1, 2), (0, 0, 0)),
    ((2, 0, 1), (0, 0, 0)),
    ((0, 2, 1), (-3, 0, 3)),
    ((1, 2, 0), (2, 0, -2)),
    ((2, 1, 0), (0, 2, -2)),
]
# 'a', 'b', 'c' are the three coordinates in copy 0, then copy 2, then 3 and 4.
LETTERS = "ddbbb"
POINT = (F(2, 7), F(2, 7), F(3, 7))
K = [(F(1), F(0), F(0)), (F(1, 2), F(1, 2), F(0)), (F(1, 2), F(0), F(1, 2))]


def apply(i, x):
    p, d = MAPS[i]
    return tuple(x[p[k]] + F(d[k], 6) for k in range(3))


def inverse(i, x):
    p, d = MAPS[i]
    y = [None] * 3
    for k in range(3):
        y[p[k]] = x[k] - F(d[k], 6)
    return tuple(y)


def norm_squared(x, y):
    assert sum(x) == sum(y) == 1
    return sum((u - v) ** 2 for u, v in zip(x, y)) / 2


def check(mutate=False):
    origin = (F(1, 3),) * 3
    m = (F(2, 3), F(1, 6), F(1, 6))
    centers = [apply(i, m) for i in range(5)]
    assert tuple(map(sum, zip(*centers))) == (F(5, 3),) * 3
    assert all(F(1, 20) <= x <= F(351, 500) for c in centers for x in c)
    assert 4 * sum(norm_squared(c, origin) for c in centers) < F(1393, 1000)
    assert inverse(2, (0, 0, 1)) == K[1]
    values = []
    bounds = []
    for i, (p, d) in enumerate(MAPS):
        assert sum(d) == 0 and sorted(p) == [0, 1, 2]
        for x, y in product(K, repeat=2):
            assert norm_squared(x, y) == norm_squared(apply(i, x), apply(i, y))
            assert inverse(i, apply(i, x)) == x
        h = tuple(min(c) for c in zip(*(apply(i, v) for v in K)))
        assert min(h) >= 0 and sum(h) == F(1, 2)
        assert any(a < b for a, b in zip(POINT, h))
        bounds.append(tuple(int(v * 6) for v in h))
        j, k = divmod(ord(LETTERS[i]) - ord("a"), 3)
        target = (0, 2, 3, 4)[j]
        values.append(apply(target, inverse(i, POINT))[k])
    assert values == [F(-3, 14), F(-3, 14), F(-1, 14), F(-1, 21), F(-1, 21)]
    assert min(POINT) > 0 and sum(POINT) == 1
    epsilon = F(1, 80 if mutate else 100)
    assert (8 * epsilon) ** 2 < 3 * max(values) ** 2
    return bounds


if __name__ == "__main__":
    assert sys.argv[1:] in ([], ["--mutate"])
    print("Allowed triangles, offsets in sixths", check(bool(sys.argv[1:])))
    print("Point and neighborhood checks passed")
