"""Prove the obstruction even for a freely translated half-open cell.
Input is the output of enumerate.cpp. Python checks all listed sets and quotients them.
"""

import sys
from functools import reduce
from itertools import combinations, product
from operator import xor

from witness import edges

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")


def families():
    points = list(product(range(3), repeat=3))
    dirs = [d for d in points if d < tuple((-x) % 3 for x in d)]
    masks = {}
    for d in dirs:
        masks[d] = [
            sum(1 << i for i, p in enumerate(points) if sum(a * b for a, b in zip(p, d)) % 3 == c)
            for c in range(3)
        ]
    for k in range(1, 4):
        for group in combinations(dirs, k):
            if k == 3:
                (a, b, c), (d, e, f), (g, h, i) = group
                if (a * (e * i - f * h) + b * (f * g - d * i) + c * (d * h - e * g)) % 3 == 0:
                    continue
            yield [reduce(xor, chosen) for chosen in product(*(masks[v] for v in group))]


def shift(j, i):
    return (
        (j % 24 + i % 24) % 24
        + 24 * ((j // 24 % 3 + i // 24 % 3) % 3)
        + 72 * ((j // 72 + i // 72) % 3)
    )


def check():
    neighbors = [0] * 216
    for x, y in edges():
        neighbors[x] |= 1 << y
        neighbors[y] |= 1 << x
    all_bits = (1 << 216) - 1
    rooted = set()
    larger = set()
    for line in sys.stdin:
        vertices = set(map(int, line.split()))
        assert len(vertices) == 85 and 0 in vertices and vertices <= set(range(216))
        blocked = reduce(int.__or__, (neighbors[v] for v in vertices))
        mask = sum(1 << i for i in vertices)
        assert not blocked & mask and mask not in rooted
        rooted.add(mask)
        choices = all_bits ^ (blocked | mask)
        while choices:
            larger.add(mask | (choices & -choices))
            choices &= choices - 1
    assert len(rooted) == 10030 and len(larger) == 86
    print(len(rooted), "rooted 85-sets and", len(larger), "rooted 86-sets")
    motifs = list(families())
    assert [sum(len(m) == 3**i for m in motifs) for i in (1, 2, 3)] == [13, 78, 234]
    for size, pool in [(86, larger), (85, rooted)]:
        orbits = 0
        while pool:
            w = min(pool)
            sites = [i for i in range(216) if w >> i & 1]
            orbit = {sum(1 << shift(j, i) for j in sites) for i in range(216)}
            assert len(orbit) == 216
            same = {v for v in orbit if v & 1}
            assert same <= pool and len(same) == size
            pool -= same
            orbits += 1
            slices = [
                sum(
                    1 << (9 * (i % 24 // 8) + 3 * (i // 24 % 3) + i // 72)
                    for i in sites
                    if i % 8 == a
                )
                for a in range(8)
            ]
            for colors in motifs:
                # A failed slice for this direction set, allowing every offset and either parity.
                assert any(all((u & v) not in (0, v) for u in colors) for v in slices)
        print(size, orbits, "orbits excluded even with free offsets")
        assert orbits == (118 if size == 85 else 1)


if __name__ == "__main__":
    check()
