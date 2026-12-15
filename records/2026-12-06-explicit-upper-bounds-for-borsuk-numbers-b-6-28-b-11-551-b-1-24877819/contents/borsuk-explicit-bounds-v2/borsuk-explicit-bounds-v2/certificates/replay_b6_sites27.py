"""Exact 27-site replay by supporting facets and rank-three face intersections."""

import json
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def minor3(a, b, c, i, j, k):
    return (a[i]*(b[j]*c[k]-b[k]*c[j])
            - a[j]*(b[i]*c[k]-b[k]*c[i])
            + a[k]*(b[i]*c[j]-b[j]*c[i]))


def primitive(vector):
    divisor = gcd(*vector)
    assert divisor > 0
    return tuple(v//divisor for v in vector)


def normal_to_four(edges):
    """A primitive normal, or None if the four rows are dependent."""
    a, b, c, d = edges
    minors = {cols: minor3(b, c, d, *cols) for cols in combinations(range(5), 3)}
    cofactors = []
    for omit in range(5):
        i, j, k, l = (t for t in range(5) if t != omit)
        minor = (a[i]*minors[j,k,l] - a[j]*minors[i,k,l]
                 + a[k]*minors[i,j,l] - a[l]*minors[i,j,k])
        cofactors.append((-1)**omit * minor)
    return primitive(cofactors) if any(cofactors) else None


def incident_facet_normals(sites):
    # A facet contains five affinely independent sites. Enumerate their
    # candidate hyperplanes and keep the supporting ones, oriented outwards.
    rays = [set() for _ in sites]
    differences = {(i,j): tuple(b-a for a, b in zip(sites[i], sites[j]))
                   for i, j in combinations(range(len(sites)), 2)}
    for i, *others in combinations(range(len(sites)), 5):
        normal = normal_to_four([differences[i,j] for j in others])
        if normal is None:
            continue
        offset = dot(normal, sites[i])
        face = []
        side = 0
        for j, site in enumerate(sites):
            value = dot(normal, site) - offset
            if value == 0:
                face.append(j)
            elif side and side * value < 0:
                break
            else:
                side = 1 if value > 0 else -1
        else:
            # Four independent differences and an off-plane site prove
            # that the affine hull has ambient dimension five.
            assert side
            outward = tuple(-side*v for v in normal)
            for j in face:
                rays[j].add(outward)
    return rays


@lru_cache(maxsize=16384)
def has_rank_three(normals):
    return any(minor3(*rows, *cols)
               for rows in combinations(normals, 3)
               for cols in combinations(range(5), 3))


def bisect(generators, plane):
    positive, negative, on = {}, {}, {}
    for ray, active in generators.items():
        score = dot(ray, plane)
        if score > 0:
            positive[ray] = (score, active)
        elif score < 0:
            negative[ray] = (score, active)
        else:
            on[ray] = active | {plane}
    assert positive and negative
    for x, (sx, ax) in positive.items():
        for y, (sy, ay) in negative.items():
            common = ax & ay
            # The least face containing x and y has dimension five minus
            # the rank of its common tight normals. Since x,y are distinct
            # independent rays, that rank is at most three.
            if len(common) < 3 or not has_rank_three(tuple(sorted(common))):
                continue
            crossing = primitive(tuple(sx*b-sy*a for a, b in zip(x, y)))
            on[crossing] = common | {plane}
    # Active rows describe hyperplanes, so their sign is immaterial.
    return (on | {r: data[1] for r, data in positive.items()},
            on | {r: data[1] for r, data in negative.items()})


def integer_vector(value):
    return (isinstance(value, list) and len(value) == 5
            and all(type(v) is int for v in value))


def visit(node, left, right, p, q):
    if node is None or integer_vector(node):
        if node is None:
            assert all(dot(x, y) >= 0 for x in left for y in right)
        else:
            axis = node
            length_squared = dot(axis, axis)
            assert length_squared > 0
            terms = [(y, dot(y, axis)) for y in right]
            for x in left:
                coeff = 2*p*dot(x, axis)
                assert all((q-p)*length_squared*dot(x, y) + coeff*t >= 0
                           for y, t in terms)
        return 1, len(left)*len(right)

    assert isinstance(node, list) and len(node) == 4
    side, cut, upper, lower = node
    assert type(side) is int and side in (0, 1) and integer_vector(cut) and any(cut)
    positive, negative = bisect((left, right)[side], tuple(cut))
    if side == 0:
        l1, p1 = visit(upper, positive, right, p, q)
        l2, p2 = visit(lower, negative, right, p, q)
    else:
        l1, p1 = visit(upper, left, positive, p, q)
        l2, p2 = visit(lower, left, negative, p, q)
    return l1+l2, p1+p2


def main():
    data = json.loads(Path(__file__).with_name("b6-sites27.json").read_text())
    sites, trees = data["sites"], data["trees"]
    assert all(integer_vector(s) for s in sites)
    assert len(sites) == len(trees) == len(set(map(tuple, sites))) == 27
    p, q = data["mu"]
    assert (p, q) == (1569, 20000)
    margin = 12*q*q - 5*(q+7*p)**2
    assert margin == 268555 > 0
    all_rays = incident_facet_normals(sites)
    incidences = leaves = pairs = 0
    for i, (rays, tree) in enumerate(zip(all_rays, trees)):
        normals = [tuple(a-b for a, b in zip(sites[i], other))
                   for j, other in enumerate(sites) if j != i]
        assert len(rays) >= 5 and all(dot(n, r) >= 0 for n in normals for r in rays)
        interior = tuple(map(sum, zip(*rays)))
        assert all(dot(n, interior) > 0 for n in normals)
        active = {r: frozenset(n for n in normals if dot(n, r) == 0) for r in rays}
        branch_leaves, comparisons = visit(tree, active, active, p, q)
        incidences += len(rays)
        leaves += branch_leaves
        pairs += comparisons
    assert (incidences, leaves, pairs) == (1350, 1268, 1224234)
    print(f"Facet and rank-three replay: {incidences} initial ray incidences, "
          f"{leaves} leaves, {pairs} integer inequalities, margin {margin}.")


if __name__ == "__main__":
    main()
