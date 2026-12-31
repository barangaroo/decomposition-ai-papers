"""Independent dual check of the three tilted-mean cones. No simplex data used."""
import json
import math
import sys
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def facets(rays):
    @lru_cache(None)
    def minor(rows, cols):
        if not rows:
            return 1
        return sum((-1)**i * rays[rows[-1]][c] * minor(rows[:-1], cols[:i]+cols[i+1:])
                   for i, c in enumerate(cols))
    normal = set()
    cols = tuple(range(6))
    assert all(dot(v, (12,12,12,4,3,2)) > 0 for v in rays)
    assert any(minor(rows, cols) for rows in combinations(range(len(rays)), 6))
    for rows in combinations(range(len(rays)), 5):
        w = tuple((-1)**i * minor(rows, cols[:i]+cols[i+1:]) for i in cols)
        scale = math.gcd(*w)
        if scale == 0:
            continue
        sign = [dot(w, v) for v in rays]
        if max(sign) <= 0:
            scale *= -1
        elif min(sign) < 0:
            continue
        normal.add(tuple(x//scale for x in w))
    minor.cache_clear()
    return sorted(normal)


def unary(state, v):
    # A parent may be selected on any input, absent on states B and C.
    # Entries are multiplied by 9, including the 1/3 activity if selected.
    w = [0]*6
    for i, mass in enumerate(v[:3]):
        for take in (0, 1):
            if i == 2 and not take:
                continue
            out = 0 if take else i+1
            toll = 1 + 2*(state == 2) - 3*take
            w[out] += mass * (9//3**take)
            w[out+3] += (3*v[i+3]+toll*mass) * (3//3**take)
    return (state-1) % 3, w


def binary(a, b):
    out = [0]*6
    for i, j in product(range(3), repeat=2):
        k = 2 if 2 in (i,j) else int(i == j == 1)
        out[k] += a[i]*b[j]
        out[k+3] += a[i+3]*b[j] + b[j+3]*a[i]
    return out


def main():
    rays = json.loads(Path(__file__).with_name("tilt.json").read_text())["rays"]
    for R in rays:
        R.extend([[0,0,0,1,-1,0],[0,0,0,0,1,-1],[0,0,0,-1,0,4]])
    if "--mutate" in sys.argv:
        rays[2].append([1,0,0,-3,0,0])
    H = list(map(facets, rays))
    trees = [unary(0, [0,1,0,0,0,0])]
    trees += [unary(i, r) for i, R in enumerate(rays) for r in R]
    for i, a in trees:
        assert 3*sum(a[3:5]) >= -(2 if i == 2 else 0)*sum(a[:2])
        assert all(dot(a, w) >= 0 for w in H[i])
        for j, R in enumerate(rays):
            for b in R:
                u = binary(a, b)
                assert all(dot(u, w) >= 0 for w in H[max(i,j)])
    print("PASS. Facet counts", list(map(len, H)), "tree rays", len(trees))


if __name__ == "__main__":
    main()
