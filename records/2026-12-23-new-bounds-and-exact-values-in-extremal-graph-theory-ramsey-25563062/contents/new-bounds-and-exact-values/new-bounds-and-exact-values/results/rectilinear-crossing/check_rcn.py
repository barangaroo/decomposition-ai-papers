#!/usr/bin/env python3
"""Standalone exact checker for rectilinear crossing number upper bounds.

A set P of n points in general position (no two equal, no three collinear)
gives a straight-line drawing of K_n whose number of edge crossings equals the
number of 4-subsets of P in convex position.  So if P has c convex 4-subsets,
cr-bar(K_n) <= c.

Usage:  python3 check_rcn.py FILE [FILE ...]

FILE is either a points file (one "x y" or "x,y" integer pair per line) or a
certificate .yml in the repo format (keys constant / bound / value /
witness.data).  For a .yml file the claimed value and n are compared with the
recount and the exit status is non-zero on any mismatch.

Python stdlib only; all arithmetic uses exact Python integers.

Method (O(n^4) main count):
  For 4 points a,b,c,d let A=det(b,c,d), B=det(a,c,d), C=det(a,b,d),
  D=det(a,b,c) (det = signed doubled triangle area).  Then
  A*a - B*b + C*c - D*d = 0 and A - B + C - D = 0, so (A,-B,C,-D) is the
  affine dependence of the four points.  Its sign pattern is the Radon
  partition: two positive and two negative entries <=> the points are in
  convex position (2+2 partition: the diagonals cross); a 1+3 pattern means
  one point lies inside the triangle of the other three.  With all four
  nonzero this is equivalent to A*B*C*D > 0.

Independent cross-check (O(n^3)):
  A 4-set is NOT in convex position iff exactly one of its points lies in the
  triangle of the other three.  So
      convex = C(n,4) - sum_p #{triangles of P \\ {p} containing p}.
  For a point p, a triangle qrs (not containing p) contains p iff it is not
  contained in an open half-plane through p.  Count triangles in some open
  half-plane through p by sorting the other points by angle around p (exact
  comparator, no floating point) and, for each q, counting the points m
  strictly within the next half-turn: those triangles number sum_q C(m_q, 2).
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import sys
from functools import cmp_to_key
from math import comb


def det(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def sgn(v):
    return (v > 0) - (v < 0)


def read_points(path):
    with open(path) as f:
        text = f.read()
    meta = {}
    lines = text.splitlines()
    if path.endswith(('.yml', '.yaml')):
        data, in_data = [], False
        for ln in lines:
            s = ln.strip()
            if in_data:
                if ln.startswith('    ') and s:
                    data.append(s)
                    continue
                in_data = False
            if s.startswith('data:'):
                in_data = True
                continue
            if ':' in s and not ln.startswith(' '):
                k, v = s.split(':', 1)
                meta[k.strip()] = v.strip()
        lines = data
    pts = []
    for ln in lines:
        s = ln.strip()
        if not s or s.startswith('#'):
            continue
        a, b = s.replace(',', ' ').split()
        pts.append((int(a), int(b)))
    return pts, meta


def general_position(pts):
    n = len(pts)
    if len(set(pts)) != n:
        return False, 'duplicate points'
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                if det(pts[i], pts[j], pts[k]) == 0:
                    return False, 'collinear triple %d %d %d' % (i, j, k)
    return True, 'ok'


def convex_quads_n4(pts):
    n = len(pts)
    # sign table for i<j<k
    S = {}
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                S[(i, j, k)] = sgn(det(pts[i], pts[j], pts[k]))
    cnt = 0
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                D = S[(a, b, c)]
                for d in range(c + 1, n):
                    if D * S[(a, b, d)] * S[(a, c, d)] * S[(b, c, d)] > 0:
                        cnt += 1
    return cnt


def convex_quads_n3(pts):
    n = len(pts)
    inside = 0  # number of (point, triangle containing it) pairs
    for pi, p in enumerate(pts):
        vs = [(q[0] - p[0], q[1] - p[1]) for qi, q in enumerate(pts) if qi != pi]

        def half(v):
            return 0 if (v[1] > 0 or (v[1] == 0 and v[0] > 0)) else 1

        def cmp(u, v):
            hu, hv = half(u), half(v)
            if hu != hv:
                return hu - hv
            c = u[0] * v[1] - u[1] * v[0]
            return -1 if c > 0 else (1 if c < 0 else 0)

        vs.sort(key=cmp_to_key(cmp))
        m = len(vs)
        in_half = 0
        j = 1  # vs[i+1 .. j-1] (indices mod m) are strictly ccw of vs[i] within a half-turn
        for i in range(m):
            if j < i + 1:
                j = i + 1
            while j < i + m:
                u, v = vs[i], vs[j % m]
                if u[0] * v[1] - u[1] * v[0] > 0:
                    j += 1
                else:
                    break
            in_half += comb(j - i - 1, 2)
        inside += comb(m, 3) - in_half
    return comb(n, 4) - inside


def main(argv):
    ok_all = True
    for path in argv:
        pts, meta = read_points(path)
        n = len(pts)
        gp, why = general_position(pts)
        if not gp:
            print('%s: n=%d INVALID (%s)' % (path, n, why))
            ok_all = False
            continue
        c4 = convex_quads_n4(pts)
        c3 = convex_quads_n3(pts)
        maxabs = max(max(abs(x), abs(y)) for x, y in pts)
        line = '%s: n=%d max|coord|=%d general_position=yes convex_4sets(O(n^4))=%d cross_check(O(n^3))=%d' % (
            path, n, maxabs, c4, c3)
        ok = c4 == c3
        if meta:
            cn = meta.get('constant', '')
            claimed = int(meta.get('value', '-1'))
            ok = ok and meta.get('bound') == 'upper' and cn == 'rectilinear-crossing-%d' % n and claimed == c4
            line += ' claimed=%d constant=%s' % (claimed, cn)
        line += ' -> ' + ('OK: cr-bar(K_%d) <= %d' % (n, c4) if ok else 'MISMATCH')
        print(line, flush=True)
        ok_all = ok_all and ok
    return 0 if ok_all else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
