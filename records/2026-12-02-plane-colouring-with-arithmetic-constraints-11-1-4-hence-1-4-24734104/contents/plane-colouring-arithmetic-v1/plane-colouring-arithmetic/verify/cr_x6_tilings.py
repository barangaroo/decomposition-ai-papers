#!/usr/bin/env python3
"""Clean-room exact verifier for the X-114 off-diagonal six-colour tilings.
Written for the gate without reading verify_x6_exact.py.  Input: snapped_NN.json
(keys: lattice [2x2 rational strings], d_interval [d_a, d_b], tiles [{color, vertices}]).

Claim checked: the doubly periodic tiling colours the plane with 6 colours such that
colours 1..5 contain no two points at distance 1 and colour 6 contains no two points at
any distance d in [d_a, d_b].

Proof obligations, all with Fractions (exact):
 (T1) every tile is a simple polygon (no repeated vertex, non-adjacent edges disjoint,
      adjacent edges meet only at their common vertex) with positive signed area (CCW);
 (T2) the boundary 1-chain of all tiles is zero on the torus R^2/L: after splitting every
      edge at every tile vertex (mod L) lying in its relative interior, each directed edge
      class (start mod L, vector) is cancelled by the reversed class;
 (T3) sum of tile areas == |det L|.
 (T1-T3) => winding-number sum is constant (=1) off the edges, so closed tiles cover the
      plane and interiors are disjoint mod L.
 (C1) colour c<=5: max vertex-pair distance^2 < 1; colour 6: < d_a^2.
 (C2) for every ordered pair of same-colour tiles (A, B+lam), (A,lam) != (B,0), the
      minimum distance^2 between the closed polygons is > 1 (colours 1-5) or > d_b^2
      (colour 6).  Distances are exact segment-segment distances; translates lam are
      enumerated over a provably sufficient box; exact bbox pruning only.
"""
import json, sys, math, itertools
from fractions import Fraction as F


def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def sgn(x):
    return (x > 0) - (x < 0)


def on_seg(p, a, b):
    return min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])


def seg_intersect(a, b, c, d):
    d1, d2 = sgn(cross(c, d, a)), sgn(cross(c, d, b))
    d3, d4 = sgn(cross(a, b, c)), sgn(cross(a, b, d))
    if d1 * d2 < 0 and d3 * d4 < 0:
        return True
    if d1 == 0 and on_seg(a, c, d): return True
    if d2 == 0 and on_seg(b, c, d): return True
    if d3 == 0 and on_seg(c, a, b): return True
    if d4 == 0 and on_seg(d, a, b): return True
    return False


def pt_seg_d2(p, a, b):
    vx, vy = b[0] - a[0], b[1] - a[1]
    wx, wy = p[0] - a[0], p[1] - a[1]
    L2 = vx * vx + vy * vy
    t = (wx * vx + wy * vy) / L2
    if t < 0: t = F(0)
    elif t > 1: t = F(1)
    dx, dy = wx - t * vx, wy - t * vy
    return dx * dx + dy * dy


def seg_seg_d2(a, b, c, d):
    if seg_intersect(a, b, c, d):
        return F(0)
    return min(pt_seg_d2(a, c, d), pt_seg_d2(b, c, d), pt_seg_d2(c, a, b), pt_seg_d2(d, a, b))


def area2(P):
    return sum(P[i][0] * P[(i + 1) % len(P)][1] - P[(i + 1) % len(P)][0] * P[i][1] for i in range(len(P)))


def check_simple(P):
    n = len(P)
    if len(set(P)) != n:
        return False
    E = [(P[i], P[(i + 1) % n]) for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if j == i + 1 or (i == 0 and j == n - 1):
                # adjacent: share exactly one vertex; must not overlap collinearly backwards
                a, b = E[i]; c, d = E[j]
                shared = b if j == i + 1 else a
                other_i = a if j == i + 1 else b
                other_j = d if j == i + 1 else c
                if cross(shared, other_i, other_j) == 0:
                    # collinear: must point in opposite directions from shared vertex
                    dot = (other_i[0] - shared[0]) * (other_j[0] - shared[0]) + (other_i[1] - shared[1]) * (other_j[1] - shared[1])
                    if dot > 0:
                        return False
                continue
            if seg_intersect(*E[i], *E[j]):
                return False
    return True


def main(path):
    D = json.load(open(path))
    Lr = [[F(x) for x in row] for row in D['lattice']]
    da, db = [F(x) for x in D['d_interval']]
    tiles = [(t['color'], [(F(v[0]), F(v[1])) for v in t['vertices']]) for t in D['tiles']]
    assert all(c in range(1, 7) for c, _ in tiles)
    # try both conventions for the lattice basis
    convs = {'rows': (tuple(Lr[0]), tuple(Lr[1])), 'cols': ((Lr[0][0], Lr[1][0]), (Lr[0][1], Lr[1][1]))}
    tot_area = sum(area2(P) for _, P in tiles) / 2
    out = {'file': path, 'tiles': len(tiles), 'd_a': str(da), 'd_b': str(db)}
    # (T1)
    out['T1_simple_ccw'] = all(check_simple(P) and area2(P) > 0 for _, P in tiles)
    chosen = None
    for name, (v1, v2) in convs.items():
        det = v1[0] * v2[1] - v1[1] * v2[0]
        if abs(det) != tot_area:
            continue

        def red(p):
            # lattice coords then fractional part
            s = (p[0] * v2[1] - p[1] * v2[0]) / det
            t = (v1[0] * p[1] - v1[1] * p[0]) / det
            s -= math.floor(s); t -= math.floor(t)
            return (s, t)

        def coords(p):
            return ((p[0] * v2[1] - p[1] * v2[0]) / det, (v1[0] * p[1] - v1[1] * p[0]) / det)

        # all vertices mod L
        vclasses = {}
        for _, P in tiles:
            for p in P:
                vclasses.setdefault(red(p), p)
        # split edges at vertex classes lying in their relative interior
        chain = {}
        for _, P in tiles:
            n = len(P)
            for i in range(n):
                a, b = P[i], P[(i + 1) % n]
                vec = (b[0] - a[0], b[1] - a[1])
                cuts = [F(0), F(1)]
                # candidate interior points: translates of vertex classes onto segment
                ca, cb = coords(a), coords(b)
                for q in vclasses.values():
                    cq = coords(q)
                    # q + m v1 + n v2 on segment: brute force integer shifts in a box
                    lo_s = math.floor(min(ca[0], cb[0]) - cq[0]) - 1; hi_s = math.ceil(max(ca[0], cb[0]) - cq[0]) + 1
                    lo_t = math.floor(min(ca[1], cb[1]) - cq[1]) - 1; hi_t = math.ceil(max(ca[1], cb[1]) - cq[1]) + 1
                    for m in range(lo_s, hi_s + 1):
                        for k in range(lo_t, hi_t + 1):
                            r = (q[0] + m * v1[0] + k * v2[0], q[1] + m * v1[1] + k * v2[1])
                            if cross(a, b, r) == 0 and on_seg(r, a, b) and r != a and r != b:
                                tt = ((r[0] - a[0]) * vec[0] + (r[1] - a[1]) * vec[1]) / (vec[0] ** 2 + vec[1] ** 2)
                                cuts.append(tt)
                cuts = sorted(set(cuts))
                for u, w in zip(cuts, cuts[1:]):
                    s = (a[0] + u * vec[0], a[1] + u * vec[1])
                    e = (a[0] + w * vec[0], a[1] + w * vec[1])
                    key = (red(s), (e[0] - s[0], e[1] - s[1]))
                    chain[key] = chain.get(key, 0) + 1
                    rkey = (red(e), (s[0] - e[0], s[1] - e[1]))
                    chain[rkey] = chain.get(rkey, 0) - 1
        # each directed segment contributes +1 to its own key and -1 to its reverse key;
        # the chain is zero iff every key total is zero  (key and reverse are both recorded)
        nonzero = sum(1 for v in chain.values() if v != 0)
        if nonzero == 0:
            chosen = (name, v1, v2, det)
            out['T2_chain_zero'] = True
            out['lattice_convention'] = name
            out['split_segments'] = len(chain) // 2
            break
        else:
            out[f'T2_{name}_nonzero'] = nonzero
    out['T3_area_equals_det'] = chosen is not None
    if chosen is None:
        out['PASS'] = False
        print(json.dumps(out, indent=1)); return out
    name, v1, v2, det = chosen
    # (C1) diameters
    diam = {}
    for c, P in tiles:
        m = max((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 for p in P for q in P)
        diam[c] = max(diam.get(c, F(0)), m)
    c1_ok = all(diam[c] < 1 for c in diam if c <= 5) and (6 not in diam or diam[6] < da * da)
    out['C1_max_diam2_c1to5'] = float(max(diam[c] for c in diam if c <= 5))
    out['C1_max_diam2_c6'] = float(diam.get(6, 0)); out['d_a2'] = float(da * da)
    out['C1_ok'] = c1_ok
    # (C2) separations
    def bbox(P):
        xs = [p[0] for p in P]; ys = [p[1] for p in P]
        return min(xs), max(xs), min(ys), max(ys)
    BB = [bbox(P) for _, P in tiles]
    gx0 = min(b[0] for b in BB); gx1 = max(b[1] for b in BB)
    gy0 = min(b[2] for b in BB); gy1 = max(b[3] for b in BB)
    # need |lam| <= R := (global bbox diagonal) + 1 ; bound lattice coords via inverse
    R = math.sqrt(float((gx1 - gx0) ** 2 + (gy1 - gy0) ** 2)) + 1.0 + 1e-6
    # lam = m v1 + k v2 ; m = (lam x v2)/det, |m| <= |lam||v2|/|det|
    mmax = math.ceil(R * math.sqrt(float(v2[0] ** 2 + v2[1] ** 2)) / abs(float(det))) + 1
    kmax = math.ceil(R * math.sqrt(float(v1[0] ** 2 + v1[1] ** 2)) / abs(float(det))) + 1
    out['shift_box'] = [mmax, kmax]
    minsep = {}
    checked = 0
    for i, (ci, Pi) in enumerate(tiles):
        Ei = [(Pi[a], Pi[(a + 1) % len(Pi)]) for a in range(len(Pi))]
        for j, (cj, Pj) in enumerate(tiles):
            if ci != cj:
                continue
            bound = F(1) if ci <= 5 else db * db
            for m in range(-mmax, mmax + 1):
                for k in range(-kmax, kmax + 1):
                    if i == j and m == 0 and k == 0:
                        continue
                    lx = m * v1[0] + k * v2[0]; ly = m * v1[1] + k * v2[1]
                    b2 = BB[j]
                    bx0, bx1, by0, by1 = b2[0] + lx, b2[1] + lx, b2[2] + ly, b2[3] + ly
                    a0, a1, a2, a3 = BB[i]
                    gapx = max(F(0), bx0 - a1, a0 - bx1); gapy = max(F(0), by0 - a3, a2 - by1)
                    if gapx * gapx + gapy * gapy > bound:
                        continue
                    Q = [(p[0] + lx, p[1] + ly) for p in Pj]
                    Ej = [(Q[a], Q[(a + 1) % len(Q)]) for a in range(len(Q))]
                    best = None
                    for (p, q) in Ei:
                        # cheap exact per-edge bbox prune
                        ex0, ex1 = min(p[0], q[0]), max(p[0], q[0]); ey0, ey1 = min(p[1], q[1]), max(p[1], q[1])
                        for (r, s) in Ej:
                            fx0, fx1 = min(r[0], s[0]), max(r[0], s[0]); fy0, fy1 = min(r[1], s[1]), max(r[1], s[1])
                            gx = max(F(0), fx0 - ex1, ex0 - fx1); gy = max(F(0), fy0 - ey1, ey0 - fy1)
                            g2 = gx * gx + gy * gy
                            if g2 > bound or (best is not None and g2 >= best):
                                continue
                            d2 = seg_seg_d2(p, q, r, s)
                            if best is None or d2 < best:
                                best = d2
                    checked += 1
                    if best is not None:
                        key = ci if ci == 6 else 0
                        if key not in minsep or best < minsep[key]:
                            minsep[key] = best
    c2_ok = all((minsep[k] > 1) if k == 0 else (minsep[k] > db * db) for k in minsep)
    out['C2_pairs_examined'] = checked
    out['C2_min_sep2_c1to5_within_bound'] = float(minsep[0]) if 0 in minsep else '>1 (no pair within 1)'
    out['C2_min_sep2_c6_within_bound'] = float(minsep[6]) if 6 in minsep else '>d_b^2 (no pair within)'
    out['d_b2'] = float(db * db)
    out['C2_ok'] = c2_ok
    out['PASS'] = out['T1_simple_ccw'] and out['T3_area_equals_det'] and c1_ok and c2_ok
    print(json.dumps(out, indent=1))
    return out


if __name__ == '__main__':
    res = [main(p) for p in sys.argv[1:]]
    print('SUMMARY', [(r['file'].split('/')[-1], r['d_a'], r['d_b'], r['PASS']) for r in res])
