#!/usr/bin/env python3
"""Second, independent exact check of Proposition 9 (tangent-cone depth of P13 is 4).

Written separately from verify_p13_facets.py and sharing no code with it.  It never
computes facets.  The tangent cone of P13 at a vertex p is cone{q - p : q a generator}.
For a set W of vertices, a nonzero u lies in every tangent cone at p in W iff the
linear system

    u = sum_q lambda_{p,q} (q - p)  for every p in W,   lambda >= 0,   u_j = sigma

is feasible for some coordinate j and sign sigma (rescale u).  Feasibility is decided by
an exact two-phase simplex (Phase I only) over fractions.Fraction with Bland's rule.

Since P13 lies in the cube [0,1]^4, a vertex p with p_j = 1 (resp. 0) admits no step with
u_j > 0 (resp. u_j < 0); such vertices are skipped for (j, sigma), which only shrinks the
candidate list by a valid necessary condition.  The script asserts:
  (a) no 5 vertices share a nonzero common weak-step direction (depth <= 4);
  (b) some 4 vertices do (depth 4 is attained);
  (c) every two generators have a coordinate where one is 0 and the other is 1.

Usage: python3 verify_p13_lp.py [--mutate]
  --mutate uses the full unit cube instead of P13; assertion (a) must then fail.
"""
import sys
from fractions import Fraction as F
from itertools import combinations


def build_points(mutate):
    def bits(v):
        return tuple(F((v >> j) & 1) for j in range(4))
    if mutate:
        return [bits(v) for v in range(16)]
    gone = {0, 1, 2, 6, 13, 15}
    pts = [bits(v) for v in range(16) if v not in gone]
    for a, b in ((0, 1), (2, 6), (13, 15)):
        pts.append(tuple((x + y) / 2 for x, y in zip(bits(a), bits(b))))
    return pts


def feasible(A, b):
    """Exact Phase I: is {x >= 0 : A x = b} nonempty?"""
    m, n = len(A), len(A[0])
    rows = []
    for i in range(m):
        r, rhs = list(A[i]), b[i]
        if rhs < 0:
            r, rhs = [-x for x in r], -rhs
        rows.append(r + [F(1) if k == i else F(0) for k in range(m)] + [rhs])
    basis = [n + i for i in range(m)]
    width = n + m
    # objective: minimise sum of artificials; reduced costs c_j - c_B B^-1 a_j
    while True:
        cost = [F(0)] * width
        for k in range(n, width):
            cost[k] = F(1)
        red = []
        for k in range(width):
            val = cost[k] - sum(cost[basis[i]] * rows[i][k] for i in range(m))
            red.append(val)
        enter = next((k for k in range(width) if red[k] < 0), None)
        if enter is None:
            break
        best, leave = None, None
        for i in range(m):
            if rows[i][enter] > 0:
                ratio = rows[i][-1] / rows[i][enter]
                if best is None or ratio < best or (ratio == best and basis[i] < basis[leave]):
                    best, leave = ratio, i
        assert leave is not None, "Phase I objective unbounded (impossible)"
        piv = rows[leave][enter]
        rows[leave] = [x / piv for x in rows[leave]]
        for i in range(m):
            if i != leave and rows[i][enter] != 0:
                f = rows[i][enter]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[leave])]
        basis[leave] = enter
    value = sum(rows[i][-1] for i in range(m) if basis[i] >= n)
    return value == 0


def common_step(W, pts, j, sigma):
    """Is there u with u_j = sigma in the tangent cone of every p in W?"""
    blocks = [[tuple(q[k] - p[k] for k in range(4)) for q in pts if q != p] for p in W]
    sizes = [len(bl) for bl in blocks]
    n = sum(sizes)
    offs = [sum(sizes[:i]) for i in range(len(blocks))]
    A, b = [], []
    for i in range(1, len(blocks)):          # rep_i(u) - rep_0(u) = 0
        for k in range(4):
            row = [F(0)] * n
            for t, g in enumerate(blocks[i]):
                row[offs[i] + t] = g[k]
            for t, g in enumerate(blocks[0]):
                row[offs[0] + t] -= g[k]
            A.append(row)
            b.append(F(0))
    row = [F(0)] * n                          # u_j = sigma
    for t, g in enumerate(blocks[0]):
        row[offs[0] + t] = g[j]
    A.append(row)
    b.append(F(sigma))
    return feasible(A, b)


def max_depth_at_least(pts, size):
    for j in range(4):
        for sigma in (1, -1):
            blocked = 1 if sigma == 1 else 0
            cand = [p for p in pts if p[j] != blocked]
            for W in combinations(cand, size):
                if common_step(W, pts, j, sigma):
                    return (j, sigma, W)
    return None


def main():
    mutate = "--mutate" in sys.argv[1:]
    pts = build_points(mutate)
    print("generators:", len(pts), "(mutated: full cube)" if mutate else "")
    for p, q in combinations(pts, 2):
        assert any({p[k], q[k]} == {F(0), F(1)} for k in range(4)), (p, q)
    print("(c) every pair separated by opposite cube facets -> OK")
    w5 = max_depth_at_least(pts, 5)
    assert w5 is None, f"5 vertices share a weak-step direction: {w5}"
    print("(a) no 5 vertices share a nonzero weak-step direction -> OK")
    w4 = max_depth_at_least(pts, 4)
    assert w4 is not None
    j, sigma, W = w4
    print("(b) depth 4 attained, e.g. u_%d = %+d with vertices" % (j, sigma),
          [tuple(str(x) for x in p) for p in W], "-> OK")
    print("ALL CHECKS PASSED (exact rational LP): maximum tangent-cone depth of P13 is 4")


if __name__ == "__main__":
    main()
