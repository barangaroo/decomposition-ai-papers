"""Exact support bounds for the two nine-direction constructions."""

import json
from itertools import combinations, permutations, product
from math import gcd, isqrt
from pathlib import Path

DATA = json.loads(Path(__file__).with_name("rows.json").read_text())
PERMS = []
for p in permutations(range(4)):
    inversions = sum(p[i] > p[j] for i, j in combinations(range(4), 2))
    PERMS.append((p, (-1) ** inversions))


def det(rows):
    return sum(sign * rows[0][i] * rows[1][j] * rows[2][k] * rows[3][l]
               for (i, j, k, l), sign in PERMS)


def ceil_sqrt(n):
    return isqrt(n) + (isqrt(n)**2 < n)


def polar_bounds(key, split, bounds):
    rows = DATA[key]
    den = DATA["denominator"]
    scale = DATA["bound_denominator"]
    assert len(rows) == 9
    for row in rows:
        for block in (row[:split], row[split:]):
            assert sum(x*x for x in block) <= den*den
    vertices = set()
    for basis in combinations(rows, 4):
        denominator = det(basis)
        if denominator == 0:
            continue
        for signs in product((-1, 1), repeat=4):
            numerator = [det([r[:k] + [den*s] + r[k+1:] for r, s in zip(basis, signs)])
                         for k in range(4)]
            if any(abs(sum(r*x for r, x in zip(row, numerator))) > abs(denominator)*den
                   for row in rows):
                continue
            divisor = gcd(abs(denominator), *numerator)
            sign = 1 if denominator > 0 else -1
            vertices.add(tuple(sign*n//divisor for n in numerator) + (abs(denominator)//divisor,))
            left = sum(n*n for n in numerator[:split])
            right = sum(n*n for n in numerator[split:])
            for alpha, beta, limit in bounds:
                upper = alpha*ceil_sqrt(scale*scale*left) + beta*ceil_sqrt(scale*scale*right)
                assert upper <= limit*abs(denominator), (key, alpha, beta, limit)
    # A bounded full-dimensional polar has at least one vertex. A nonsingular
    # active basis seen here also proves boundedness of the intersection.
    assert vertices
    print(key, len(vertices), "distinct polar vertices checked")


def check_strip():
    # At dyadic squares, floor both radicals before testing the separating weight.
    scale = 2**16
    rootscale = 10**7
    pending = [(0, 0, scale)]
    leaves = 0
    while pending:
        a, b, side = pending.pop()
        if 3*max(a-(b+side), b-(a+side)) > scale:
            continue
        low = isqrt(2*a*b*rootscale**2)
        high = isqrt(2*(scale-a-side)*(scale-b-side)*rootscale**2)
        if any((alpha*low + beta*high)*DATA["bound_denominator"] > bound*rootscale*scale
               for alpha, beta, bound in DATA["planar_bounds"]):
            leaves += 1
            continue
        assert side > 1, (a, b)
        half = side//2
        pending.extend((a+i, b+j, half) for i, j in product((0, half), repeat=2))
    return leaves


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    polar_bounds("planar", 2, DATA["planar_bounds"])
    polar_bounds("spatial", 3, [(1, 1, 1400)])
    print(check_strip(), "dyadic squares separated on the closed strip")
    assert 15*625 > 16*24**2  # sqrt(15/16) > 24/25
