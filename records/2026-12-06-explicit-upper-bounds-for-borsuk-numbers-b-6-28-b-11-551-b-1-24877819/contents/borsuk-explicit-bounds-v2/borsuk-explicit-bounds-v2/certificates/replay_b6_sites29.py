"""Verify the 29-cell certificate by exact incremental halfspace intersection.

Only Python's standard library is required. By default read the JSON next
to the script. All coordinates and ray comparisons in the cone replay
are integral. The spectral inequalities use rational completing squares.
"""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
import json
import sys


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def rank(rows):
    work = [list(row) for row in rows]
    pos = 0
    for col in range(5):
        pivot = next((i for i in range(pos, len(work)) if work[i][col]), None)
        if pivot is None:
            continue
        work[pos], work[pivot] = work[pivot], work[pos]
        for i in range(pos+1, len(work)):
            a, b = work[pos][col], work[i][col]
            if b:
                work[i] = [a*y - b*x for x, y in zip(work[pos], work[i])]
        pos += 1
    return pos


def determinant(mat):
    if len(mat) == 1:
        return mat[0][0]
    return sum((-1)**j * value * determinant([r[:j]+r[j+1:] for r in mat[1:]])
               for j, value in enumerate(mat[0]) if value)


def primitive(x):
    scale = gcd(*x)
    assert scale > 0
    return tuple(a//scale for a in x)


def initial_rays(normals):
    # Start with five independent halfspaces. Their exact dual basis
    # vectors span the initial cone; cofactor signs select the inward ray.
    chosen = []
    for i, normal in enumerate(normals):
        if rank([normals[j] for j in chosen]+[normal]) > len(chosen):
            chosen.append(i)
            if len(chosen) == 5:
                break
    assert len(chosen) == 5
    rays = {}
    for i in chosen:
        others = [normals[j] for j in chosen if j != i]
        ray = primitive([(-1)**j*determinant([r[:j]+r[j+1:] for r in others])
                         for j in range(5)])
        if dot(normals[i], ray) < 0:
            ray = tuple(-v for v in ray)
        assert dot(normals[i], ray) > 0 and all(dot(row, ray) == 0 for row in others)
        rays[ray] = sum(1 << j for j in chosen if j != i)
    return rays, chosen


def cone_rays(site, others):
    normals = [tuple(a-b for a, b in zip(site, other)) for other in others]
    rays, chosen = initial_rays(normals)
    for index, normal in enumerate(normals):
        if index in chosen:
            continue
        bit = 1 << index
        positive, negative, kept = [], [], {}
        for ray, mask in rays.items():
            value = dot(normal, ray)
            if value > 0:
                positive.append((ray, mask, value))
                kept[ray] = mask
            elif value == 0:
                kept[ray] = mask | bit
            else:
                negative.append((ray, mask, value))
        for p, p_mask, p_value in positive:
            for n, n_mask, n_value in negative:
                shared = p_mask & n_mask
                if bin(shared).count("1") < 3:
                    continue
                # The common tight constraints cut out the least face
                # containing both rays. It has dimension two exactly when
                # these are its only extreme rays (the cone is pointed).
                if any(mask & shared == shared and ray != p and ray != n
                       for ray, mask in rays.items()):
                    continue
                ray = primitive([p_value*b-n_value*a for a, b in zip(p, n)])
                kept[ray] = shared | bit
        rays = kept
    for ray, mask in rays.items():
        values = [dot(ray, normal) for normal in normals]
        assert min(values) >= 0
        assert mask == sum(1 << j for j, v in enumerate(values) if v == 0)
    return sorted(rays)


def positive_definite(matrix):
    a = [[Fraction(entry) for entry in row] for row in matrix]
    assert all(a[i][j] == a[j][i] for i in range(5) for j in range(5))
    while a:
        pivot = a[0][0]
        assert pivot > 0
        a = [[a[i][j]-a[i][0]*a[0][j]/pivot for j in range(1, len(a))]
             for i in range(1, len(a))]


def check(path):
    data = json.loads(path.read_text())
    sites, matrices = data["sites"], data["corrections"]
    scale, mu = data["scale"], Fraction(*data["mu"])
    assert type(scale) is int and scale > 0 and 0 <= mu < 1
    assert len(sites) == len(matrices) == 29
    assert len({tuple(row) for row in sites}) == len(sites)
    assert all(len(s) == 5 and all(type(v) is int for v in s) for s in sites)
    total_pairs = 0
    degrees = []
    for i, site in enumerate(sites):
        e = matrices[i]
        assert len(e) == 5 and all(len(row) == 5 for row in e)
        assert all(type(v) is int for row in e for v in row)
        assert all(e[j][k] == e[k][j] for j in range(5) for k in range(5))
        for sign in (-1, 1):
            positive_definite([[mu*scale*(j == k)+sign*e[j][k] for k in range(5)]
                               for j in range(5)])
        rays = cone_rays(site, sites[:i]+sites[i+1:])
        assert len(rays) >= 5
        degrees.append(len(rays))
        corrected = [[scale*(j == k)+e[j][k] for k in range(5)] for j in range(5)]
        images = [tuple(dot(row, r) for row in corrected) for r in rays]
        for j, k in combinations_with_replacement(range(len(rays)), 2):
            assert dot(rays[j], images[k]) >= 0, (i, j, k)
            total_pairs += 1
    assert 5*(1+7*mu)**2 < 12
    print(f"Checked {len(sites)} site cones, {sum(degrees)} ray incidences, "
          f"{total_pairs} nonnegative corrected products, mu={mu}; b(6) <= 30.")


if __name__ == "__main__":
    check(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("b6-sites29.json"))
