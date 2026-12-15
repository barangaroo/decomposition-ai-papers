"""Exact rational verifier for off-diagonal 6-colourings of R^2 (colours 1-5 avoid distance 1,
colour 6 avoids every d in [d_a, d_b]). Independent of the campaign's mpmath certify_probes.py.

1. Read vertices as exact rationals; snap vertices that agree mod the lattice to within 1e-30
   onto one exact representative (repairs the 1e-45 export slits).
2. Tiling of the torus R^2 / L: every directed edge has an exact reverse partner (mod L) in the
   tile set, each polygon is simple and counter-clockwise, and sum of areas == |det L| exactly.
3. Colours 1-5: tile diameter < 1 and distance to every other same-coloured copy > 1 (strict).
   Colour 6: every colour-6 tile has diameter < d_a, and distance between distinct colour-6 copies > d_b.
All comparisons in Fraction arithmetic; squared distances only.
Usage: python3 -I verify_x6_exact.py cert.json [snapped_out.json]
"""
import json, sys, itertools
from fractions import Fraction as F

def load(path):
    d = json.load(open(path))
    A = [[F(x) for x in row] for row in d['A']]
    tiles = [(s['color'], [(F(x), F(y)) for x, y in s['vertices']]) for s in d['shapes']]
    da, db = (F(str(x)) for x in d['forbidden_intervals'][5])
    return d, A, tiles, da, db

def lattice_vectors(A):
    # try both conventions (rows / columns) and return the one under which edges pair up
    rows = [(A[0][0], A[0][1]), (A[1][0], A[1][1])]
    cols = [(A[0][0], A[1][0]), (A[0][1], A[1][1])]
    return rows, cols

def reduce_mod(p, B, Binv):
    # fractional coordinates c = Binv p ; return (p - floor(c) B), integer shift
    c0 = Binv[0][0]*p[0] + Binv[0][1]*p[1]; c1 = Binv[1][0]*p[0] + Binv[1][1]*p[1]
    import math
    n0, n1 = math.floor(c0), math.floor(c1)
    return (p[0]-n0*B[0][0]-n1*B[1][0], p[1]-n0*B[0][1]-n1*B[1][1])

def inv2(B):  # B rows are basis vectors b0,b1 ; p = c0 b0 + c1 b1  => [c0,c1] = p M^{-1}, M=[b0;b1]
    a, b, c, d = B[0][0], B[0][1], B[1][0], B[1][1]
    det = a*d - b*c
    # p = (c0 a + c1 c, c0 b + c1 d) -> solve
    return [[d/det, -c/det], [-b/det, a/det]], det

def snap(tiles, B, tol=F(1, 10**30)):
    Binv, det = inv2(B)
    reps = []  # list of (reduced point, exact rep)
    out = []
    import math
    def fr(p):
        c0 = Binv[0][0]*p[0] + Binv[0][1]*p[1]; c1 = Binv[1][0]*p[0] + Binv[1][1]*p[1]
        return c0, c1
    moved = 0
    for col, vs in tiles:
        nv = []
        for p in vs:
            c0, c1 = fr(p)
            hit = None
            for (r0, r1, rp) in reps:
                e0, e1 = c0 - r0, c1 - r1
                k0, k1 = round(e0), round(e1)
                if abs(e0 - k0) < tol and abs(e1 - k1) < tol:
                    hit = (rp, k0, k1); break
            if hit is None:
                reps.append((c0, c1, p)); nv.append(p)
            else:
                rp, k0, k1 = hit
                q = (rp[0] + k0*B[0][0] + k1*B[1][0], rp[1] + k0*B[0][1] + k1*B[1][1])
                if q != p: moved += 1
                nv.append(q)
        out.append((col, nv))
    return out, moved, det

def area2(vs):
    s = 0
    for i in range(len(vs)):
        x0, y0 = vs[i]; x1, y1 = vs[(i+1) % len(vs)]
        s += x0*y1 - x1*y0
    return s

def orient(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])

def seg_intersect(p, q, r, s):
    o1, o2, o3, o4 = orient(p, q, r), orient(p, q, s), orient(r, s, p), orient(r, s, q)
    if ((o1 > 0 and o2 < 0) or (o1 < 0 and o2 > 0)) and ((o3 > 0 and o4 < 0) or (o3 < 0 and o4 > 0)):
        return True
    def on(a, b, c):
        return orient(a, b, c) == 0 and min(a[0], b[0]) <= c[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= c[1] <= max(a[1], b[1])
    return on(p, q, r) or on(p, q, s) or on(r, s, p) or on(r, s, q)

def simple(vs):
    n = len(vs)
    for i in range(n):
        for j in range(i+1, n):
            if j == i+1 or (i == 0 and j == n-1): continue
            if seg_intersect(vs[i], vs[(i+1) % n], vs[j], vs[(j+1) % n]): return False
    return len(set(vs)) == n

def d2_point_seg(p, a, b):
    vx, vy = b[0]-a[0], b[1]-a[1]; wx, wy = p[0]-a[0], p[1]-a[1]
    L = vx*vx + vy*vy; t = (wx*vx + wy*vy) / L
    if t <= 0: return wx*wx + wy*wy
    if t >= 1: return (p[0]-b[0])**2 + (p[1]-b[1])**2
    cx, cy = a[0] + t*vx - p[0], a[1] + t*vy - p[1]
    return cx*cx + cy*cy

def point_in(p, vs):  # strict interior test via crossing number (p not on boundary assumed)
    c = False; n = len(vs)
    for i in range(n):
        a, b = vs[i], vs[(i+1) % n]
        if (a[1] > p[1]) != (b[1] > p[1]):
            x = a[0] + (p[1]-a[1]) * (b[0]-a[0]) / (b[1]-a[1])
            if x > p[0]: c = not c
    return c

def poly_d2(P, Q, bound):
    """exact squared distance between two simple polygons, or 0 if they meet; early exit below bound"""
    bxP = (min(x for x, _ in P), max(x for x, _ in P), min(y for _, y in P), max(y for _, y in P))
    bxQ = (min(x for x, _ in Q), max(x for x, _ in Q), min(y for _, y in Q), max(y for _, y in Q))
    gx = max(0, bxQ[0]-bxP[1], bxP[0]-bxQ[1]); gy = max(0, bxQ[2]-bxP[3], bxP[2]-bxQ[3])
    if gx*gx + gy*gy > bound: return gx*gx + gy*gy  # certainly far
    m = None
    for i in range(len(P)):
        a, b = P[i], P[(i+1) % len(P)]
        for j in range(len(Q)):
            c, e = Q[j], Q[(j+1) % len(Q)]
            if seg_intersect(a, b, c, e): return F(0)
    if point_in(P[0], Q) or point_in(Q[0], P): return F(0)
    for X, Y in ((P, Q), (Q, P)):
        for p in X:
            for j in range(len(Y)):
                v = d2_point_seg(p, Y[j], Y[(j+1) % len(Y)])
                if m is None or v < m: m = v
    return m

def diam2(vs):
    return max((a[0]-b[0])**2 + (a[1]-b[1])**2 for a, b in itertools.combinations(vs, 2))

def main(path, outpath=None):
    d, A, tiles0, da, db = load(path)
    rows, cols = lattice_vectors(A)
    best = None
    for name, B in (('rows', rows), ('cols', cols)):
        tiles, moved, det = snap(tiles0, B)
        E = {}
        Binv, _ = inv2(B)
        def key(p, q):
            # translate so p reduces into fundamental domain; key on exact (p', q')
            import math
            c0 = Binv[0][0]*p[0] + Binv[0][1]*p[1]; c1 = Binv[1][0]*p[0] + Binv[1][1]*p[1]
            n0, n1 = math.floor(c0), math.floor(c1)
            sx, sy = n0*B[0][0] + n1*B[1][0], n0*B[0][1] + n1*B[1][1]
            return ((p[0]-sx, p[1]-sy), (q[0]-sx, q[1]-sy))
        fwd = {}
        for ti, (_, vs) in enumerate(tiles):
            for i in range(len(vs)):
                k = key(vs[i], vs[(i+1) % len(vs)]); fwd[k] = fwd.get(k, 0) + 1
        unpaired = sum(1 for (p, q), c in fwd.items() if fwd.get(key(q, p), 0) != c) + sum(c-1 for c in fwd.values())
        if best is None or unpaired < best[2]: best = (name, B, unpaired, tiles, moved, det)
    name, B, unpaired, tiles, moved, det = best
    ok = True
    print(f"{path}\n  lattice convention: {name}; snapped vertices: {moved}; unpaired directed edges: {unpaired}")
    ok &= unpaired == 0
    areas = [area2(vs) for _, vs in tiles]
    ccw = all(a > 0 for a in areas); simp = all(simple(vs) for _, vs in tiles)
    tot = sum(areas) / 2
    print(f"  all tiles CCW: {ccw}; all simple: {simp}; sum area == |det|: {tot == abs(det)}")
    ok &= ccw and simp and tot == abs(det)
    # distances
    R = max(max((x*x + y*y) for x, y in vs) for _, vs in tiles)
    import math
    Rf = math.sqrt(float(R)) + 0.01
    reach = 2*Rf + 1.01
    # enumerate lattice shifts with |n0 b0 + n1 b1| <= reach (conservative box)
    b0, b1 = [float(x) for x in B[0]], [float(x) for x in B[1]]
    detf = abs(b0[0]*b1[1]-b0[1]*b1[0])
    N0 = int(reach * math.hypot(*b1) / detf) + 2; N1 = int(reach * math.hypot(*b0) / detf) + 2
    shifts = [(i, j) for i in range(-N0, N0+1) for j in range(-N1, N1+1)]
    one = F(1)
    worst15_in, worst15_out, d6_in, d6_out = F(0), None, F(0), None
    for ti, (col, vs) in enumerate(tiles):
        dm = diam2(vs)
        if col <= 5: worst15_in = max(worst15_in, dm)
        else: d6_in = max(d6_in, dm)
    for (ti, (ci, P)), (tj, (cj, Q)) in itertools.product(enumerate(tiles), repeat=2):
        if ci != cj: continue
        if ci <= 5 and ti != tj: print("  colour", ci, "has two tiles: handled"); 
        for (i, j) in shifts:
            if ti == tj and i == 0 and j == 0: continue
            if (ti, i, j) > (tj, 0, 0) and ti == tj and (-i, -j) < (i, j): pass
            sx, sy = i*B[0][0] + j*B[1][0], i*B[0][1] + j*B[1][1]
            Qs = [(x+sx, y+sy) for x, y in Q]
            bound = one if ci <= 5 else db*db
            v = poly_d2(P, Qs, 4*bound)
            if ci <= 5:
                worst15_out = v if worst15_out is None or v < worst15_out else worst15_out
            else:
                d6_out = v if d6_out is None or v < d6_out else d6_out
    c15 = worst15_in < 1 and worst15_out > 1
    c6 = d6_in < da*da and d6_out > db*db
    print(f"  colours 1-5: max diam^2 = {float(worst15_in):.9f} < 1 < min sep^2 = {float(worst15_out):.9f}: {c15}")
    print(f"  colour 6: max diam^2 = {float(d6_in):.9f} < d_a^2 = {float(da*da):.9f}; min sep^2 = {float(d6_out):.9f} > d_b^2 = {float(db*db):.9f}: {c6}")
    print(f"  shifts checked: {len(shifts)} (reach {reach:.3f})")
    ok &= c15 and c6
    print("  VERDICT:", "PASS" if ok else "FAIL", f"for d in [{da}, {db}]")
    if outpath and ok:
        json.dump({"source": path, "lattice": [[str(x) for x in v] for v in B], "d_interval": [str(da), str(db)],
                   "tiles": [{"color": c, "vertices": [[str(x), str(y)] for x, y in vs]} for c, vs in tiles]},
                  open(outpath, "w"))
    return ok

if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else None)
