"""Exact finite examples for Sections 5 and 6. Standard library only."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, prod

MEANS = (Q(1, 3), Q(1, 4), Q(1, 6))
RARE = (31, 25, 19)


def indices(k):
    return sorted((a for a in product(range(k+1), repeat=3) if sum(a) <= k), key=sum)


def falling(x, a):
    return prod(comb(n, r) * factorial(r) for n, r in zip(x, a))


def moments(a):
    return prod(v**r for v, r in zip(MEANS, a))


def finite_law(k):
    """Solve the triangular equations for a law on three counts."""
    law = {RARE: Q(1, 10**14)}
    for a in reversed(indices(k)):
        rem = moments(a) - sum(w * falling(x, a) for x, w in law.items())
        law[a] = rem / falling(a, a)
    return law


def verify_law(k, law):
    assert law[RARE] == Q(1, 10**14)
    assert all(w >= 0 for w in law.values()) and sum(law.values()) == 1
    for a in indices(k):
        assert sum(w * falling(x, a) for x, w in law.items()) == moments(a)
    assert sum(w * falling(x, (k+1,0,0)) for x,w in law.items()) != MEANS[0]**(k+1)


def circle(m):
    result = []
    for turn in range(4):
        for i in range(m):
            a = Q(m*m-i*i, m*m+i*i)
            b = Q(2*m*i, m*m+i*i)
            for _ in range(turn):
                a, b = -b, a
            result.append((a,b))
    return result


def slab():
    corners = [(-4,-1),(4,-1),(4,1),(-4,1),(-4,-1)]
    result = []
    for (a,b),(x,y) in zip(corners,corners[1:]):
        n = 2*(abs(a-x)+abs(b-y))
        result.extend((a+Q(i*(x-a),n), b+Q(i*(y-b),n)) for i in range(n))
    return result


def distance2(p, q):
    return Q((p[0]-q[0])**2+(p[1]-q[1])**2)


def planar_ratios(points):
    """Largest squared degree-one ratios by exact F2 boundary reduction."""
    edges = sorted((distance2(points[i],points[j]),i,j)
                   for i,j in combinations(range(len(points)),2))
    assert edges and edges[0][0] > 0
    index = {(i,j): r for r,(_,i,j) in enumerate(edges)}
    triangles = []
    for i,j,k in combinations(range(len(points)),3):
        rows = [index[i,j],index[i,k],index[j,k]]
        a,b,c = sorted(edges[r][0] for r in rows)
        # Work throughout with four times squared radius.
        circ = c if a+b <= c else 4*a*b*c/(4*a*b-(a+b-c)**2)
        triangles.append((circ,c,sum(1<<r for r in rows)))
    out = []
    for filtration in (0,1):
        low = {}
        best = Q(0)
        for tri in sorted(triangles,key=lambda x:x[filtration]):
            col=tri[-1]
            while col:
                r = col.bit_length()-1
                if r not in low:
                    low[r] = col
                    value = tri[filtration]/edges[r][0]
                    assert value >= 1
                    if value > 1:
                        best = max(best,value)
                    break
                col ^= low[r]
        assert len(low) == len(edges)-len(points)+1
        out.append(best)
    return tuple(out)


def verify_geometry(points, expected):
    ce, ri = planar_ratios(points)
    assert (ce,ri) == expected
    assert ri <= max(1,ce) and 3*ce <= 4*max(1,ri)


if __name__ == '__main__':
    for k in (2,3,4):
        verify_law(k, finite_law(k))
    verify_geometry(circle(1), (Q(2), Q(2)))
    verify_geometry(slab(), (Q(17), Q(17)))
    for n in (2,3,4,6):
        ce, ri = planar_ratios(circle(n))
        assert ce == n*n+1 and 3*ce <= 4*ri <= 4*ce
    print("Matched three count laws and checked six planar configurations.")
