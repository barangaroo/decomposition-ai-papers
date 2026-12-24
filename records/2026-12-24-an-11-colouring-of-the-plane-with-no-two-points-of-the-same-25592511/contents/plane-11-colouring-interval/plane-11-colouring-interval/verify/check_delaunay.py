"""Checker B: exact check of a periodic Voronoi colouring of the plane via empty circumcircles.

Usage: python3 check_delaunay.py [certificate.json] [claimed lower bound on d*^2, rational]
Defaults: k11_colouring.json and 1.73724^2 = 3.0180028176.

Algorithms differ from checker A (exact rationals only):
  - Voronoi vertices are the circumcentres of site triples whose circumcircle contains no site in its
    interior (Delaunay), tested against every site translate in a window that is proved large enough;
  - cell i is the convex hull (monotone chain) of the Voronoi vertices equidistant-nearest to site i;
  - the cells tile a period (areas add up to |det B|), which also proves that no vertex was missed;
  - polygon distance = minimum over edge pairs of the exact segment-segment squared distance;
  - lattice translates are enumerated in a plain integer box whose size comes from a lower bound on the
    smallest eigenvalue of the Gram form.
"""
import json
import sys
from fractions import Fraction as Fr
from math import isqrt

if not __debug__:
    sys.exit("Verification requires assertions: do not run with python -O")

DEFAULT_CERT = "k11_colouring.json"
DEFAULT_CLAIM = "3.0180028176"          # 1.73724^2


def sqrt_down(x):
    x = Fr(x); s = 10 ** 12
    return Fr(isqrt(x.numerator * s * s // x.denominator), s)


def sqrt_up(x):
    return sqrt_down(x) + Fr(1, 10 ** 12)


def main(fn=DEFAULT_CERT, claim=DEFAULT_CLAIM):
    J = json.load(open(fn)); k = J['k']
    b0 = [Fr(x) for x in J['B'][0]]; b1 = [Fr(x) for x in J['B'][1]]
    F = [(Fr(f[0]), Fr(f[1])) for f in J['F']]
    col = J['c']; N = len(F)
    assert len(col) == N and set(col) == set(range(k)), 'colours must be exactly 0..k-1'
    assert all(0 <= f[0] < 1 and 0 <= f[1] < 1 for f in F), 'fractional coordinates must lie in [0,1)'
    assert len(set(F)) == N, 'repeated site'
    sites = [(f[0]*b0[0] + f[1]*b1[0], f[0]*b0[1] + f[1]*b1[1]) for f in F]
    def T(a, b): return (a*b0[0] + b*b1[0], a*b0[1] + b*b1[1])
    d2 = lambda p, q: (p[0]-q[0])**2 + (p[1]-q[1])**2
    g00 = b0[0]**2 + b0[1]**2; g11 = b1[0]**2 + b1[1]**2; g01 = b0[0]*b1[0] + b0[1]*b1[1]
    lam = (g00*g11 - g01**2) / (g00 + g11)     # <= smallest eigenvalue of the Gram matrix
    W = 3
    pts = [(sites[i][0] + T(a, b)[0], sites[i][1] + T(a, b)[1], i, a, b)
           for i in range(N) for a in range(-W, W+1) for b in range(-W, W+1)]

    def circ(p, q, r):
        ax, ay, bx, by, cx, cy = p[0], p[1], q[0], q[1], r[0], r[1]
        d = 2*(ax*(by-cy) + bx*(cy-ay) + cx*(ay-by))
        if d == 0:
            return None
        ux = ((ax*ax+ay*ay)*(by-cy) + (bx*bx+by*by)*(cy-ay) + (cx*cx+cy*cy)*(ay-by)) / d
        uy = ((ax*ax+ay*ay)*(cx-bx) + (bx*bx+by*by)*(ax-cx) + (cx*cx+cy*cy)*(bx-ax)) / d
        return (ux, uy)

    hull_pts = {i: set() for i in range(N)}
    maxr2 = Fr(0); maxu2 = Fr(0)
    for i in range(N):
        s = sites[i]
        near = sorted([p for p in pts if p[:2] != s], key=lambda p: d2(p, s))[:40]
        for x in range(len(near)):
            for y in range(x+1, len(near)):
                u = circ(s, near[x], near[y])
                if u is None:
                    continue
                r = d2(u, s)
                if all(d2(u, p) >= r for p in pts):
                    hull_pts[i].add(u)
                    maxr2 = max(maxr2, r); maxu2 = max(maxu2, u[0]**2 + u[1]**2)
    # window adequacy: a translate s_j + T(a,b) with max(|a|,|b|) > W has |T(a,b)|^2 >= mu (W+1)^2, mu the
    # smallest eigenvalue of the Gram matrix; an accepted vertex u of cell i has |u - s_i| <= max radius, so
    # |u - s_j - T| >= sqrt(mu)(W+1) - max|s_j - s_i| - max radius, which must exceed the max radius.
    tr, dt = g00 + g11, g00*g11 - g01**2
    mu = (tr - sqrt_up(tr*tr - 4*dt)) / 2
    assert 0 < mu <= lam * 2 and mu * mu - tr * mu + dt >= 0, 'eigenvalue bound'
    smax = sqrt_up(max((p[0]-q[0])**2 + (p[1]-q[1])**2 for p in sites for q in sites))
    gap = sqrt_down(mu) * (W + 1) - smax - 2 * sqrt_up(maxr2)
    assert gap > 0, 'window too small for the empty-circle test'

    def hull(P):
        P = sorted(P)
        cr = lambda o, a, b: (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])
        lo, up = [], []
        for p in P:
            while len(lo) >= 2 and cr(lo[-2], lo[-1], p) <= 0: lo.pop()
            lo.append(p)
        for p in reversed(P):
            while len(up) >= 2 and cr(up[-2], up[-1], p) <= 0: up.pop()
            up.append(p)
        return lo[:-1] + up[:-1]
    cells = [hull(hull_pts[i]) for i in range(N)]
    assert all(len(P) >= 3 for P in cells)
    def area(P): return abs(sum(P[t][0]*P[(t+1) % len(P)][1] - P[(t+1) % len(P)][0]*P[t][1] for t in range(len(P)))) / 2
    tot = sum(area(P) for P in cells); detB = abs(b0[0]*b1[1] - b0[1]*b1[0])
    assert tot == detB, ('area', float(tot), float(detB))
    D2 = max(d2(p, q) for P in cells for p in P for q in P)

    def segseg2(p, q, r, s):
        def sp(a, b, x):
            dx, dy = b[0]-a[0], b[1]-a[1]; t = ((x[0]-a[0])*dx + (x[1]-a[1])*dy) / (dx*dx + dy*dy)
            t = min(max(t, Fr(0)), Fr(1)); return d2((a[0]+t*dx, a[1]+t*dy), x)
        def orient(a, b, x):
            v = (b[0]-a[0])*(x[1]-a[1]) - (b[1]-a[1])*(x[0]-a[0]); return (v > 0) - (v < 0)
        o1, o2, o3, o4 = orient(p, q, r), orient(p, q, s), orient(r, s, p), orient(r, s, q)
        if o1*o2 < 0 and o3*o4 < 0:
            return Fr(0)
        return min(sp(p, q, r), sp(p, q, s), sp(r, s, p), sp(r, s, q))

    def pd2(A, B):
        return min(segseg2(A[i], A[(i+1) % len(A)], B[j], B[(j+1) % len(B)]) for i in range(len(A)) for j in range(len(B)))
    # translates whose cell could lie within distance 4 sqrt(D2): |T|^2 >= lam (a^2 + b^2)
    R2 = max(d2(v, sites[i]) for i, P in enumerate(cells) for v in P)
    span2 = 2*(g00 + g11)
    need2 = 4*(16*D2 + 4*R2) + 2*span2  # >= (4 sqrt(D2) + 2 sqrt(R2) + |s_i - s_j|)^2
    A = 0
    while lam*(A+1)**2 <= need2:
        A += 1
    best = None
    for i in range(N):
        for j in range(N):
            if col[i] != col[j]:
                continue
            for a in range(-A, A+1):
                for b in range(-A, A+1):
                    if i == j and a == 0 and b == 0:
                        continue
                    t = T(a, b)
                    Pj = [(x[0]+t[0], x[1]+t[1]) for x in cells[j]]
                    v = pd2(cells[i], Pj)
                    if best is None or v < best:
                        best = v
    assert best is not None and 0 < best < 16*D2, 'nearest same-colour pair outside the searched range'
    ratio = best / D2
    print('checker B (empty circumcircles): N =', N, 'k =', k, 'translate box', A)
    print('  d*^2 = delta2/D2 =', ratio)
    assert ratio > Fr(claim), 'claimed bound not reached'
    print('check_delaunay: d*^2 ~ %.12f > %s; d* ~ %.9f; PASS' % (float(ratio), claim, float(ratio) ** 0.5))
    return ratio


if __name__ == '__main__':
    main(*sys.argv[1:])
