"""Positive controls on both sides of five and on the five-part example without connectedness."""

import argparse
from itertools import combinations, pairwise, permutations

if not __debug__:
    raise RuntimeError("Assertions are required")


def det(p, q, r):
    x, y = p
    return (q[0] - x) * (r[1] - y) - (q[1] - y) * (r[0] - x)


def sides(t):
    return (t, t[1:] + t[:1], t[2:] + t[:2])


def distances(t):
    return tuple(
        (a - x) ** 2 + (b - y) ** 2 + (a - x) * (b - y)
        for (a, b), (x, y), _ in sides(t)
    )


def separated(t, s):
    return any(all(det(p, q, r) * det(p, q, v) <= 0 for v in s) for p, q, r in sides(t))


def check(proto, motions):
    area = 0
    tiles = []
    for f in motions:
        for t in proto:
            u = tuple(map(f, t))
            for x, y in u:
                assert min(x, y, 30 - x - y) >= 0
            assert distances(t) == distances(u)
            a = abs(det(*u))
            assert a > 0
            area += a
            tiles.append(u)
    assert area == 900
    for i, j in combinations(tiles, 2):
        assert separated(i, j) or separated(j, i), (i, j)
    print(
        len(motions),
        "congruent copies,",
        len(tiles),
        "triangles, disjoint interiors and total determinant 900",
    )


def bary(v):
    x, y = v
    return 30 - x - y, x, y


def point(v):
    x, y = v
    return 2 * x + y - 30


def controls(mutate=False):
    # Four equilateral triangles. Six sectors from the medians.
    check(
        [((0, 0), (15, 0), (0, 15))],
        [
            lambda v: v,
            lambda v: (15 + v[0], v[1]),
            lambda v: (v[0], 15 + v[1]),
            lambda v: (15 - v[0], 15 - v[1]),
        ],
    )
    check(
        [((0, 0), (15, 0), (10, 10))],
        [lambda v, s=s: (bary(v)[s[1]], bary(v)[s[2]]) for s in permutations(range(3))],
    )

    # Patrakeev's disconnected pattern, in thirtieths. See REPLAY.md for attribution.
    chain = ((12, 0), (14, 2), (12, 3), (12, 6), (0, 6))
    cells = [((0, 0), p, q) for p, q in pairwise(chain)]
    cells.extend(
        [
            ((12, 6), (14, 2), (15, 3)),
            ((6, 18), (6, 15), (8, 14)),
            ((8, 14), (12, 12), (9, 15)),
            ((8, 14), (6, 12), (9, 12)),
            ((14, 2), (15, 0), (18, 0)),
        ]
    )

    def reflect(v):
        a, _, c = bary(v)
        return a, c

    motions = [
        lambda v: v,
        reflect,
        lambda v: (v[0], v[1] + 6),
        lambda v: (v[1], bary(v)[0]),
        lambda v: (bary(v)[0] - 6, v[0] + 6),
    ]
    if mutate:
        motions[2] = lambda v: (v[0], v[1] + 5)
    check(cells, motions)

    # The two strictly interior test points are the centroids of these triangles.
    def side(t):
        return sum(map(point, t))

    assert side(cells[0]) < 0 < side(cells[-1])
    assert all(point(reflect(z)) == -point(z) for t in cells for z in t)
    assert all(max(y for x, y in t) <= 6 or min(y for x, y in t) >= 12 for t in cells)
    assert max(y for x, y in cells[0]) <= 6 and min(y for x, y in cells[5]) >= 12
    print(
        "Five-copy control is disconnected and has interior on both sides of the mirror"
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mutate", action="store_true")
    controls(p.parse_args().mutate)
