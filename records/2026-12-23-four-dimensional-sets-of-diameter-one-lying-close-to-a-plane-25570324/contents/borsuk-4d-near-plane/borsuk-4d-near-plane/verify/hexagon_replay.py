"""Independent exact check of the five-piece hexagon split (Proposition 3) by a tiling with prescribed rational polygons.
It does not clip polygons or solve line systems; it checks convexity, cell membership of each vertex and total area.
It also checks the twelve-point obstruction of Proposition 4."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'data'
PIN = 'd45e758e94d0c6412c720ca021a6af052469606995b93c54761dd1a3d0656e5f'

# Homogeneous coordinates (X,Y,D) represent (sqrt(3) x, y) = (X/D,Y/D).
# The first six points run counterclockwise around the regular hexagon.
TABLE = (
    (1,0,1), (1,1,2), (-1,1,2), (-1,0,1), (-1,-1,2), (1,-1,2),
    (1706917,-9444523,53196676), (1888,-1117,3005),
    (4313,1410,5723), (-5129275,2679853,71383520),
    (-1720805,789989,13849464), (-562,1217,2434),
    (-342,-401,802), (-10655,457,11112),
)
RINGS = ((6,7,0,8,9), (10,9,8,1,11), (4,12,6,9,10,13,3),
         (12,5,7,6), (13,10,11,2))
P = tuple((Q(x,d), Q(y,d)) for x,y,d in TABLE)


def signed_area2(a, b, c):
    x,y = a
    u,v = b
    s,t = c
    return (u-x)*(t-y) - (v-y)*(s-x)


def convex_area(poly):
    area2 = 0
    for a,b in zip(poly, poly[1:] + poly[:1]):
        assert a != b
        # Each segment is a strict supporting side of the convex hull.
        assert all(signed_area2(a,b,c) > 0 for c in poly if c not in (a,b))
        area2 += signed_area2((0,0), a, b)
    assert area2 > 0
    return area2 / 2


def distance2(i,j):
    # Direct integer homogeneous formula, including the metric change.
    x,y,d = TABLE[i]
    u,v,e = TABLE[j]
    return Q((e*x-d*u)**2 + 3*(e*y-d*v)**2, 3*(d*e)**2)


def tiling(data, rings=RINGS):
    assert data['zeta'] == [354,1000] and all(type(a) is int for a in data['zeta'])
    rows = data['walls']
    assert len(rows) == len(rings) == 5
    assert all(len(row) == 5 and row[3:] == [0,0] and
               all(type(a) is int for a in row) for row in rows)
    assert len({tuple(row) for row in rows}) == 5
    assert len(set(P)) == len(P)
    assert all(2*abs(y) <= 1 and abs(x)+abs(y) <= 1 for x,y in P)
    assert convex_area(P[:6]) == Q(3,2)
    area = 0
    bounds = []
    for i,ring in enumerate(rings):
        assert len(set(ring)) == len(ring)
        area += convex_area(tuple(P[j] for j in ring))
        for j in ring:
            x,y,d = TABLE[j]
            scores = [a*d+b*x+c*y for a,b,c,_,_ in rows]
            assert scores[i] == max(scores), 'vertex outside its claimed cell'
        bounds.append(max((distance2(j,k),j,k) for j,k in combinations(ring,2)))
    # Distinct scores can tie only on a set of zero area. The closed cells
    # fill the whole hexagon if their areas sum to its area.
    assert area == Q(3,2), 'area deficit'
    return bounds


def product_obstruction():
    # Two heights in the orthogonal disc at each hexagon vertex.
    points = list(product(range(6), (-1,1)))
    def sep2(a,b,squared_height):
        return distance2(a[0],b[0]) + (a[1]-b[1])**2*squared_height
    for t in (Q(1,6), Q(21,50)**2):
        assert all(max(sep2(a,b,t) for a,b in combinations(r,2)) >= 1
                   for r in combinations(points,3))
        assert max(sep2(a,b,t) for a,b in combinations(points,2)) > 1
    # Below 1/sqrt(6) three adjacent vertical pairs suffice for these 12 points.
    groups = [points[start:start+4] for start in (0,4,8)]
    assert all(sep2(a,b,Q(39,100)**2) < 1
               for group in groups for a,b in combinations(group,2))
    assert sep2(points[0], points[3], Q(1,6)) == 1


if __name__ == '__main__':
    raw = (SOURCE / 'hexagon_walls.json').read_bytes()
    assert sha256(raw).hexdigest() == PIN
    assert len(sys.argv) == 1
    limits = tiling(json.loads(raw))
    for i,(v,j,k) in enumerate(limits):
        print(f'cell {i}   vertices {len(RINGS[i])}   farthest {j},{k}   d^2 = {v}')
    worst = max(limits)[0]
    assert worst == Q(225523632237427,582116479702572)
    assert worst <= Q(3885,10000)
    assert worst + 4*Q(39,100)**2 < Q(9969,10000) < 1
    assert worst + 4*Q(40,100)**2 > 1
    assert worst + 4*Q(391,1000)**2 < 1 < worst + 4*Q(392,1000)**2
    print('full product at 39/100', worst+4*Q(39,100)**2)
    product_obstruction()
    print('12-point product obstruction at h^2 = 1/6. All 220 triples checked.')
