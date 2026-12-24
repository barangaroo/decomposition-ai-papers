"""Checker C: exact check of a periodic Voronoi colouring of the plane via Minkowski differences.

Usage: python3 check_minkowski.py [certificate.json] [claimed lower bound on d*^2, rational]
Defaults: k11_colouring.json and 1.73724^2 = 3.0180028176.

Input JSON: k (colours), B (two period vectors, rational strings, rows), F (sites in fractional
coordinates, rational strings), c (colour of each site).

The colouring: a point gets the colour of a (closed) Voronoi cell of the periodic site set that contains
it; points on a cell boundary are given the colour of any one cell containing them.

What is checked, in exact rational arithmetic only (no floating point enters any decision):
  1. every cell is computed by vertex enumeration (intersections of pairs of bisector or bounding-box lines that satisfy
     every inequality), with a proof that no omitted site and no box edge can cut the cell;
  2. the cells tile a period: their areas add up to |det B| and each site lies strictly inside its cell;
  3. D2 = the largest squared diameter of a cell;
  4. delta2 = the smallest squared distance between two distinct cells of the same colour, computed as
     the squared distance from the origin to the Minkowski difference (Q + t) - P, over all pairs and
     translates t that could matter, with an exact completeness bound;
  5. the ratio delta2 / D2 is printed as an exact fraction; the script asserts a claimed lower bound.

Consequence (see the paper): for every d with d^2 < delta2 / D2, scaling the colouring by any lambda with
d/sqrt(delta2) < lambda < 1/sqrt(D2) gives a k-colouring of the plane with no two points of one colour at
a distance in [1, d].
"""
import json
import sys
from fractions import Fraction as Fr
from math import isqrt

if not __debug__:
    sys.exit("Verification requires assertions: do not run with python -O")

DEFAULT_CERT = "k11_colouring.json"
DEFAULT_CLAIM = "3.0180028176"          # 1.73724^2


def sq(v):
    return v[0] * v[0] + v[1] * v[1]


def sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def sqrt_up(x):
    """A rational number >= sqrt(x) for a rational x >= 0 (within 1e-12 relative)."""
    x = Fr(x)
    if x == 0:
        return Fr(0)
    s = 10 ** 12
    return Fr(isqrt(x.numerator * s * s // x.denominator) + 1, s)


def sqrt_down(x):
    x = Fr(x)
    s = 10 ** 12
    return Fr(isqrt(x.numerator * s * s // x.denominator), s)


def hull(points):
    pts = sorted(set(points))
    if len(pts) < 3:
        return pts
    lo, up = [], []
    for p in pts:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0:
            lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up) >= 2 and cross(up[-2], up[-1], p) <= 0:
            up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]


def area2(P):
    return sum(P[t][0] * P[(t + 1) % len(P)][1] - P[(t + 1) % len(P)][0] * P[t][1] for t in range(len(P)))


def point_seg2(x, a, b):
    d = sub(b, a)
    dd = sq(d)
    t = ((x[0] - a[0]) * d[0] + (x[1] - a[1]) * d[1]) / dd
    t = min(max(t, Fr(0)), Fr(1))
    return sq((a[0] + t * d[0] - x[0], a[1] + t * d[1] - x[1]))


def origin_to_polygon2(P):
    """Squared distance from the origin to the convex polygon P (counter-clockwise)."""
    O = (Fr(0), Fr(0))
    if all(cross(P[t], P[(t + 1) % len(P)], O) >= 0 for t in range(len(P))):
        return Fr(0)
    return min(point_seg2(O, P[t], P[(t + 1) % len(P)]) for t in range(len(P)))


def lattice_ball(B, r2):
    """All integer (a, b) and v = a B0 + b B1 with |v|^2 <= r2 (exact box from the inverse Gram matrix)."""
    g00, g01, g11 = sq(B[0]), B[0][0] * B[1][0] + B[0][1] * B[1][1], sq(B[1])
    det = g00 * g11 - g01 * g01
    assert det > 0
    amax = int(sqrt_up(r2 * g11 / det)) + 1
    bmax = int(sqrt_up(r2 * g00 / det)) + 1
    out = []
    for a in range(-amax, amax + 1):
        for b in range(-bmax, bmax + 1):
            v = (a * B[0][0] + b * B[1][0], a * B[0][1] + b * B[1][1])
            if sq(v) <= r2:
                out.append(((a, b), v))
    return out


def voronoi_cell(i, S, B, R2):
    """Cell of site i using every translate of every site within squared distance R2 of S[i]."""
    s = S[i]
    halfplanes = []
    for j in range(len(S)):
        for ab, v in lattice_ball(B, 4 * R2 + 8 * (sq(B[0]) + sq(B[1]))):
            if j == i and ab == (0, 0):
                continue
            p = (S[j][0] + v[0], S[j][1] + v[1])
            if sq(sub(p, s)) > R2:
                continue
            n = sub(p, s)                      # n . x <= (|p|^2 - |s|^2)/2
            halfplanes.append((n, (sq(p) - sq(s)) / 2, p))
    # a bounding box keeps the region bounded, so it is the hull of its vertices; a box edge on the
    # final polygon puts a vertex at distance >= big > sqrt(R2)/2 from s and fails the check below
    big = sqrt_up(R2) + 1
    for n in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        halfplanes.append(((Fr(n[0]), Fr(n[1])), n[0] * s[0] + n[1] * s[1] + big, None))
    verts = []
    H = len(halfplanes)
    for x in range(H):
        n1, b1, _ = halfplanes[x]
        for y in range(x + 1, H):
            n2, b2, _ = halfplanes[y]
            det = n1[0] * n2[1] - n1[1] * n2[0]
            if det == 0:
                continue
            q = ((b1 * n2[1] - b2 * n1[1]) / det, (n1[0] * b2 - n2[0] * b1) / det)
            if all(n[0] * q[0] + n[1] * q[1] <= b for n, b, _ in halfplanes):
                verts.append(q)
    P = hull(verts)
    assert len(P) >= 3
    r2 = max(sq(sub(q, s)) for q in P)
    # a site p with |p - s| > 2 r cannot cut the cell: every vertex q has |q-s| <= r < |q-p|.
    assert 4 * r2 < R2, "neighbourhood too small for cell %d" % i
    # strict interior of the site
    assert all(cross(P[t], P[(t + 1) % len(P)], s) > 0 for t in range(len(P))), "site not interior"
    return P, r2


def main(fn=DEFAULT_CERT, claimed_lower=DEFAULT_CLAIM):
    J = json.load(open(fn))
    k = J["k"]
    B = [tuple(Fr(x) for x in row) for row in J["B"]]
    F = [tuple(Fr(x) for x in row) for row in J["F"]]
    col = J["c"]
    N = len(F)
    assert len(col) == N and set(col) == set(range(k)), "colours must be exactly 0..k-1"
    assert all(0 <= f[0] < 1 and 0 <= f[1] < 1 for f in F), "fractional coordinates must lie in [0,1)"
    assert len(set(F)) == N, "repeated site"
    S = [(f[0] * B[0][0] + f[1] * B[1][0], f[0] * B[0][1] + f[1] * B[1][1]) for f in F]
    detB = abs(B[0][0] * B[1][1] - B[0][1] * B[1][0])
    assert detB > 0
    R2 = 16 * detB / N          # doubled below until the neighbourhood is proved sufficient
    cells = []
    for i in range(N):
        while True:
            try:
                cells.append(voronoi_cell(i, S, B, R2))
                break
            except AssertionError as e:
                if "neighbourhood" not in str(e):
                    raise
                R2 *= 2
    total = sum(area2(P) for P, _ in cells) / 2
    assert total == detB, "cells do not tile a period"
    D2 = max(sq(sub(p, q)) for P, _ in cells for p in P for q in P)
    rad = [sqrt_up(r2) for _, r2 in cells]
    # same-colour pairs; first pass with a small ball to get an upper bound U on delta2
    best = None
    arg = None
    Rb = max(rad)
    for radius2 in (16 * D2, None):
        if radius2 is None:
            # completeness: dist(P_i, P_j + t) >= |s_j + t - s_i| - rad_i - rad_j, so only centre
            # distances <= sqrt(best) + 2 Rb matter; |t| <= that + |s_j - s_i|.
            cen = sqrt_up(best) + 2 * Rb
            span = sqrt_up(sq(B[0])) + sqrt_up(sq(B[1]))      # >= |s_j - s_i|
            tb = (cen + span) ** 2
        else:
            tb = radius2
        Lt = lattice_ball(B, tb)
        for i in range(N):
            for j in range(N):
                if col[i] != col[j]:
                    continue
                for ab, t in Lt:
                    if i == j and ab == (0, 0):
                        continue
                    dv = (S[j][0] + t[0] - S[i][0], S[j][1] + t[1] - S[i][1])
                    if best is not None and radius2 is None:
                        lb = sqrt_down(sq(dv)) - rad[i] - rad[j]
                        if lb > 0 and lb * lb > best:
                            continue
                    Pi = cells[i][0]
                    Qj = [(q[0] + t[0], q[1] + t[1]) for q in cells[j][0]]
                    Mk = hull([sub(q, p) for q in Qj for p in Pi])
                    dd = origin_to_polygon2(Mk)
                    if best is None or dd < best:
                        best, arg = dd, (i, j, ab)
        assert best is not None and best > 0
    ratio = best / D2
    print("checker C: N=%d k=%d" % (N, k))
    print("  cell vertex counts by colour 1..k:", [len(cells[col.index(c)][0]) for c in range(k)] if N == k else [len(P) for P, _ in cells])
    print("  colour of the cell attaining D2:", [col[i] + 1 for i, (P, _) in enumerate(cells)
                                                if max(sq(sub(p, q)) for p in P for q in P) == D2])
    print("  D2 (max squared cell diameter) =", D2, "~", float(D2))
    print("  delta2 (min squared same-colour cell distance) =", best, "~", float(best))
    print("  attained by the cell of colour %d and its translate by %d B0 + %d B1" % (col[arg[0]] + 1, arg[2][0], arg[2][1]))
    print("  d*^2 = delta2/D2 =", ratio)
    print("  d*^2 ~ %.15f, d* ~ %.12f" % (float(ratio), float(ratio) ** 0.5))
    assert ratio > Fr(claimed_lower), "claimed lower bound on d*^2 not reached"
    print("check_minkowski: d*^2 ~ %.12f > %s; d* ~ %.9f; PASS" % (float(ratio), claimed_lower, float(ratio) ** 0.5))
    return ratio


if __name__ == "__main__":
    main(*sys.argv[1:])
