#!/usr/bin/env python3
"""Exact check of Proposition 9 (the 13-vertex 4-polytope P13), facet method.

P13 = conv of the ten vertices of the unit 4-cube [0,1]^4 that are not endpoints of
the edges A = (0,1), B = (2,6), C = (13,15) (vertex label v = sum_j 2^j x_j), together
with the midpoints of A, B, C.  Coordinates are doubled (cube [0,2]^4) so that all
arithmetic is integer.

Checks (each by assert; any failure stops the script with exit status 1):
  1. every two of the 13 generators differ by the full side length in some coordinate,
     so they lie on opposite supporting hyperplanes x_j = 0 and x_j = 2 of the cube
     (hence no single direction illuminates two of them, and I(P13) >= 13);
  2. all facets of P13 are recovered from all 4-point subsets by integer determinants,
     and each generator is a vertex (its active facet normals span R^4);
  3. the tangent-cone depth D(u) = #{vertices p : p + t u in P13 for some t > 0} is at
     most 4 for every nonzero u.  Since the common intersection of vertex tangent cones
     is a pointed polyhedral cone, a nonzero element exists iff an extreme ray exists, and
     every extreme ray is the kernel of three linearly independent facet normals; all such
     kernels (both signs) are tested.

It does not check the proof of Lemma 8 or the paper's prose argument for D(u) <= 4.
An independent second check by linear programming on vertex cones is verify_p13_lp.py.

Usage: python3 verify_p13_facets.py [--mutate]
  --mutate replaces P13 by the full cube (16 vertices); check 3 must then fail.
"""
import sys
from collections import Counter
from itertools import combinations
from math import gcd


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def det3(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def perpendicular(rows):
    """Integer vector orthogonal to three vectors of Z^4 (None if they are dependent)."""
    minors = [(-1) ** j * det3([r[:j] + r[j + 1:] for r in rows]) for j in range(4)]
    g = 0
    for x in minors:
        g = gcd(g, x)
    return tuple(x // g for x in minors) if g else None


def corner(v):
    return tuple(2 * ((v >> j) & 1) for j in range(4))


def generators(mutate):
    if mutate:
        return [corner(v) for v in range(16)]
    cut = [(0, 1), (2, 6), (13, 15)]
    removed = {v for e in cut for v in e}
    pts = [corner(v) for v in range(16) if v not in removed]
    for a, b in cut:
        pts.append(tuple((x + y) // 2 for x, y in zip(corner(a), corner(b))))
    return pts


def main():
    mutate = "--mutate" in sys.argv[1:]
    points = generators(mutate)
    n = len(points)
    print("generators:", n, "(mutated: full cube)" if mutate else "")

    # 1. pairwise incompatibility through opposite cube supports
    for a, b in combinations(points, 2):
        assert any(abs(x - y) == 2 for x, y in zip(a, b)), (a, b)
    print("check 1: every pair lies on opposite cube facets x_j=0, x_j=2 -> OK")

    # 2. facets
    facets = set()
    for p, q, r, s in combinations(points, 4):
        normal = perpendicular([sub(q, p), sub(r, p), sub(s, p)])
        if normal is None:
            continue
        slack = [dot(normal, sub(x, p)) for x in points]
        if max(slack) == 0 and min(slack) < 0:
            facets.add((normal, dot(normal, p)))
        if min(slack) == 0 and max(slack) > 0:
            facets.add((tuple(-x for x in normal), -dot(normal, p)))
    for a, h in facets:
        assert all(dot(a, x) <= h for x in points)
    cones = [[a for a, h in facets if dot(a, p) == h] for p in points]
    for cone in cones:
        assert any(perpendicular(list(t)) is not None
                   and any(dot(perpendicular(list(t)), a) != 0 for a in cone)
                   for t in combinations(cone, 3)), "generator is not a vertex"
    print("check 2:", len(facets), "facets; all", n, "generators are vertices -> OK")

    # 3. maximum tangent-cone depth over all nonzero directions
    def depth(u):
        return sum(all(dot(a, u) <= 0 for a in cone) for cone in cones)

    normals = sorted({a for a, h in facets})
    rays = set()
    for triple in combinations(normals, 3):
        ray = perpendicular(list(triple))
        if ray is not None:
            rays.add(ray)
            rays.add(tuple(-x for x in ray))
    counts = Counter(depth(r) for r in rays)
    best = max(counts)
    print("check 3:", len(rays), "candidate extreme rays; maximum depth", best,
          "; histogram", dict(sorted(counts.items())))
    assert best <= 4, "some direction admits weak steps from more than 4 vertices"
    print("  every oriented line has at least", n - best,
          "lower-endpoint vertices, pairwise incompatible -> OK")
    axis = [[depth(tuple(s * int(i == j) for i in range(4))) for s in (1, -1)] for j in range(4)]
    print("  axis depths (+,-):", axis)
    print("ALL CHECKS PASSED (exact integer arithmetic): I(P13) >= 13 and lower-endpoint cost >= 9")


if __name__ == "__main__":
    main()
