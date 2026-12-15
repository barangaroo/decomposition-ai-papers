"""Independent replay using original-coordinate enumeration and plane fibers."""

import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")
from itertools import product, combinations


def vect(a):
    return (a % 24, a // 24 % 3, a // 72)


def minus(a, b):
    return ((a[0] - b[0]) % 24, (a[1] - b[1]) % 3, (a[2] - b[2]) % 3)


def sets(path):
    return {
        frozenset(vect(int(i)) for i in l.split())
        for l in Path(path).read_text().splitlines()
    }


known = sets(sys.argv[1])
assert len(known) == 10030
pts = set(product(range(24), range(3), range(3)))
D = {(1, 0, 0), (3, 1, 0), (4, 0, 1)}
D.update({minus((0, 0, 0), d) for d in D})
expanded = set()
for g in known:
    free = pts - g - {minus(i, h) for i in g for h in D}
    for v in free:
        expanded.add(g | {v})
assert len(expanded) == 86


def orbits(g):
    g = g.copy()
    while g:
        w = next(iter(g))
        orb = {frozenset(minus(j, i) for j in w) for i in w}
        assert len(orb) == len(w) and orb <= g
        g -= orb
        yield w


L = list(orbits(known))
H = list(orbits(expanded))
assert (len(L), len(H)) == (118, 1)
# Every plane is the fiber of its normalized equation, slope first nonzero coefficient one.
ter = list(product(range(3), repeat=3))
dirs = [v for v in ter if next((c for c in v if c), 0) == 1]


def dot(p, d):
    return sum(x * y for x, y in zip(p, d)) % 3


def rules(dirs):
    for k in [1, 2, 3]:
        for fam in combinations(dirs, k):
            image = [tuple(dot(p, d) for d in fam) for p in ter]
            if len(set(image)) != 3**k:
                continue
            levels = set()
            for target in set(image):
                pos = {
                    p
                    for p, i in zip(ter, image)
                    if sum(a == b for a, b in zip(i, target)) % 2
                }
                levels.add(frozenset(pos))
                levels.add(frozenset(set(ter) - pos))
            yield fam, levels


R = list(rules(dirs))
assert [sum(len(f) == k for f, _ in R) for k in range(1, 4)] == [13, 78, 234]


def condition(w):
    slices = [set() for i in range(8)]
    for x, y, z in w:
        slices[x % 8].add((x // 8, y, z))
    return max(
        sum(any(s.issubset(l) for l in levels) for s in slices) for fam, levels in R
    )


for g, expected in [(H, 4), (L, 6)]:
    scores = [condition(w) for w in g]
    print("max matching slice distribution", {s: scores.count(s) for s in set(scores)})
    assert max(scores) == expected < 8
assert sets(sys.argv[2]) == known
print("Independent lists match")
