"""Checker A: exact check of a periodic Voronoi colouring of the plane by half-plane clipping.

Usage: python3 check_halfplane.py [certificate.json] [claimed lower bound on d*^2, rational]
Defaults: k11_colouring.json and 1.73724^2 = 3.0180028176.

Input JSON: k (colours), B (two period vectors, rational strings, rows), F (sites in fractional
coordinates, rational strings), c (colour of each site). A point gets the colour of a closed Voronoi cell of
the periodic site set that contains it (boundary points: any one such cell).

Algorithms (exact rationals only; no floating point in any decision):
  - each cell is a large square clipped by the bisector half-planes of all site translates within a radius
    rho; the radius is proved sufficient afterwards (every cell vertex lies within rho/2 of its site);
  - the cells tile a period: their areas add up to |det B|;
  - D2 = largest squared cell diameter (largest squared vertex-to-vertex distance);
  - delta2 = smallest squared distance between distinct cells of the same colour, as the minimum over
    vertex-to-edge distances, over every translate whose centre distance could give a value below 16 D2;
  - d*^2 = delta2 / D2, and the script asserts d*^2 > claimed bound.
"""
import json
import sys
from fractions import Fraction as Q

if not __debug__:
    sys.exit("Verification requires assertions: do not run with python -O")

DEFAULT_CERT = "k11_colouring.json"
DEFAULT_CLAIM = "3.0180028176"          # 1.73724^2


def dot(u, v): return u[0]*v[0] + u[1]*v[1]
def sub(u, v): return (u[0]-v[0], u[1]-v[1])
def add(u, v): return (u[0]+v[0], u[1]+v[1])


def clip(poly, n, b):  # keep {x: n.x <= b}
    out = []
    for i in range(len(poly)):
        P, R = poly[i], poly[(i+1) % len(poly)]
        fp, fr = dot(n, P) - b, dot(n, R) - b
        if fp <= 0:
            out.append(P)
        if (fp < 0 < fr) or (fr < 0 < fp):
            t = fp / (fp - fr)
            out.append((P[0] + t*(R[0]-P[0]), P[1] + t*(R[1]-P[1])))
    res = []
    for p in out:
        if not res or p != res[-1]:
            res.append(p)
    if len(res) > 1 and res[0] == res[-1]:
        res.pop()
    return res


def lattice_pts(B, rho2):
    """All integer (a,b) with |aB0+bB1|^2 <= rho2 (box from the inverse Gram matrix)."""
    g00, g01, g11 = dot(B[0], B[0]), dot(B[0], B[1]), dot(B[1], B[1])
    det = g00*g11 - g01*g01
    ia2, ib2 = rho2*g11/det, rho2*g00/det
    A = 0
    while (A+1)**2 <= ia2:
        A += 1
    Bb = 0
    while (Bb+1)**2 <= ib2:
        Bb += 1
    res = []
    for a in range(-A, A+1):
        for b in range(-Bb, Bb+1):
            v = (a*B[0][0] + b*B[1][0], a*B[0][1] + b*B[1][1])
            if dot(v, v) <= rho2:
                res.append(((a, b), v))
    return res


def seg_pt2(P, R, X):
    d = sub(R, P); w = sub(X, P); dd = dot(d, d)
    t = dot(w, d) / dd
    if t < 0: t = Q(0)
    if t > 1: t = Q(1)
    y = (P[0] + t*d[0] - X[0], P[1] + t*d[1] - X[1])
    return dot(y, y)


def polydist2(A, Bp):
    """Squared distance of two convex polygons with disjoint interiors."""
    m = None
    for (S, T) in ((A, Bp), (Bp, A)):
        for i in range(len(S)):
            for X in T:
                v = seg_pt2(S[i], S[(i+1) % len(S)], X)
                if m is None or v < m:
                    m = v
    return m


def main(fn=DEFAULT_CERT, claim=DEFAULT_CLAIM):
    J = json.load(open(fn))
    k = J['k']; B = [tuple(Q(x) for x in r) for r in J['B']]; F = [tuple(Q(x) for x in r) for r in J['F']]; c = J['c']
    N = len(F)
    assert len(c) == N and all(0 <= ci < k for ci in c) and len(set(c)) == k, 'colours must be exactly 0..k-1'
    assert all(0 <= f[0] < 1 and 0 <= f[1] < 1 for f in F), 'fractional coordinates must lie in [0,1)'
    assert len(set(F)) == N, 'repeated site'
    S = [(f[0]*B[0][0] + f[1]*B[1][0], f[0]*B[0][1] + f[1]*B[1][1]) for f in F]
    span2 = dot(B[0], B[0]) + dot(B[1], B[1])
    rho2 = 4*span2
    L = lattice_pts(B, 16*span2)
    cells = []
    for i in range(N):
        big = 4*span2 + 4
        poly = [(S[i][0]-big, S[i][1]-big), (S[i][0]+big, S[i][1]-big), (S[i][0]+big, S[i][1]+big), (S[i][0]-big, S[i][1]+big)]
        for j in range(N):
            for (ab, v) in L:
                if j == i and ab == (0, 0):
                    continue
                p = add(S[j], v); dv = sub(p, S[i])
                if dot(dv, dv) > rho2:
                    continue
                poly = clip(poly, dv, (dot(p, p) - dot(S[i], S[i])) / 2)
        r2 = max(dot(sub(v, S[i]), sub(v, S[i])) for v in poly)
        # a site p with |p - s| > 2r cannot cut the cell; every site within 2r was used
        assert 4*r2 <= rho2, 'neighbourhood too small'
        cells.append(poly)
    area = sum(sum(P[t][0]*P[(t+1) % len(P)][1] - P[(t+1) % len(P)][0]*P[t][1] for t in range(len(P))) for P in cells) / 2
    assert area == abs(B[0][0]*B[1][1] - B[0][1]*B[1][0]), 'area mismatch'
    D2 = max(dot(sub(p, q), sub(p, q)) for P in cells for p in P for q in P)
    R2 = max(dot(sub(v, S[i]), sub(v, S[i])) for i, P in enumerate(cells) for v in P)
    M = 16*D2
    # a pair with cell distance^2 < M has centre distance^2 <= (sqrt(M) + 2 sqrt(R2))^2 <= 2M + 8 R2
    Lb = lattice_pts(B, 4*(2*M + 8*R2) + 4*span2)
    best = None
    for i in range(N):
        for j in range(N):
            if c[i] != c[j]:
                continue
            for (ab, v) in Lb:
                if i == j and ab == (0, 0):
                    continue
                dv = sub(add(S[j], v), S[i])
                if dot(dv, dv) > 2*M + 8*R2:
                    continue
                d2 = polydist2(cells[i], [add(x, v) for x in cells[j]])
                if best is None or d2 < best:
                    best = d2
    assert best is not None and 0 < best < M, 'no same-colour pair found within the searched range'
    ratio2 = best / D2
    print('checker A (half-plane clipping): N =', N, 'k =', k)
    print('  D2 =', D2, '~', float(D2))
    print('  delta2 =', best, '~', float(best))
    print('  d*^2 = delta2/D2 =', ratio2)
    assert ratio2 > Q(claim), 'claimed bound not reached'
    print('check_halfplane: d*^2 ~ %.12f > %s; d* ~ %.9f; PASS' % (float(ratio2), claim, float(ratio2) ** 0.5))
    return ratio2


if __name__ == '__main__':
    main(*sys.argv[1:])
