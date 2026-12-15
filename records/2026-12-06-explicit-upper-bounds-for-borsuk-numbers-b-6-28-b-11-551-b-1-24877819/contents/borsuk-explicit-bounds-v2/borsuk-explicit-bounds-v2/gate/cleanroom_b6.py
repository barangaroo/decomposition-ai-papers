#!/usr/bin/env python3
"""Gate clean-room verifier for K(5, 1569/20000) <= 27 and hence b(6) <= 28.

Written only from the statement in six.tex and the JSON data layout; the lab
checkers (check_b6_sites27.py, replay_b6_sites27.py) were NOT read.

Method (all exact integer arithmetic):
  * C_i = {x in R^5 : <x, v_i - v_j> >= 0 for all j}.  The C_i cover R^5.
  * Extreme rays of each C_i by brute force over all 4-subsets of the 26
    constraint rows (kernel via signed 4x4 minors), keeping feasible ones.
    Pointedness is checked (constraint matrix of rank 5).
  * Tree node [j, u, T+, T-]: factor j (0 or 1) is intersected with
    u.z >= 0 (T+) and u.z <= 0 (T-).  Rays of a cut cone are recomputed as
    {old rays on the kept side} U {crossing-pair combinations on u.z=0},
    then reduced to extreme rays by the tight-constraint rank test (rank 4).
    Keeping all crossing pairs before filtering guarantees completeness.
  * Leaf None: r.s >= 0 for all ray pairs.  Leaf a: with H = 2aa^T/|a|^2 - I,
      q*|a|^2 (r.s) + p*(2(a.r)(a.s) - |a|^2 (r.s)) >= 0,  mu = p/q.
    Then x.y >= -mu x^T H y >= -mu |x||y| on the whole cone product.
  * Finally Tolmachev Prop. 3.3: (1+(n+1)mu)^2 < 2n/(n-1) with n=6.
"""
import json
import sys
from itertools import combinations
from math import gcd

PATH = sys.argv[1] if len(sys.argv) > 1 else \
    __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'certificates', 'b6-sites27.json')


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def det(M):
    """Exact integer determinant (Bareiss)."""
    M = [list(r) for r in M]
    n = len(M)
    sign, prev = 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    M[k], M[i] = M[i], M[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def rank(rows):
    """Exact rank by fraction-free elimination."""
    M = [list(r) for r in rows]
    if not M:
        return 0
    m, n = len(M), len(M[0])
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f, g = M[i][c], M[r][c]
                M[i] = [g * x - f * y for x, y in zip(M[i], M[r])]
        r += 1
        if r == m:
            break
    return r


def prim(v):
    g = 0
    for x in v:
        g = gcd(g, x)
    return tuple(x // g for x in v) if g else tuple(v)


def kernel4(rows):
    """Kernel vector of a 4x5 integer matrix via signed maximal minors."""
    v = []
    for c in range(5):
        sub = [[r[k] for k in range(5) if k != c] for r in rows]
        v.append((-1) ** c * det(sub))
    return v


def rays_bruteforce(A):
    out = set()
    for S in combinations(range(len(A)), 4):
        k = kernel4([A[i] for i in S])
        if not any(k):
            continue
        for s in (1, -1):
            r = [s * x for x in k]
            if all(dot(a, r) >= 0 for a in A):
                out.add(prim(r))
    return out


def extreme(A, R):
    """Keep rays whose tight constraints have rank 4 (extreme rays of a pointed cone in R^5)."""
    keep = []
    for r in R:
        tight = [a for a in A if dot(a, r) == 0]
        if rank(tight) >= 4:
            keep.append(r)
    return keep


def cut(A, R, u):
    """Cone {A x >= 0} with rays R, intersected with u.x >= 0."""
    pos = [r for r in R if dot(u, r) > 0]
    neg = [r for r in R if dot(u, r) < 0]
    zer = [r for r in R if dot(u, r) == 0]
    new = set(pos) | set(zer)
    for a in pos:
        ua = dot(u, a)
        for b in neg:
            ub = dot(u, b)
            new.add(prim([ua * y - ub * x for x, y in zip(a, b)]))
    A2 = A + [list(u)]
    return A2, extreme(A2, new)


STATS = dict(leaves=0, pairs=0, nulls=0, refl=0, minmargin=None)


def walk(node, F0, F1, p, q):
    (A0, R0), (A1, R1) = F0, F1
    if node is None or (isinstance(node, list) and len(node) == 5 and all(isinstance(x, int) for x in node)):
        STATS['leaves'] += 1
        if not R0 or not R1:
            return
        for r in R0:
            for s in R1:
                rs = dot(r, s)
                if node is None:
                    val = rs
                else:
                    a = node
                    aa = dot(a, a)
                    val = q * aa * rs + p * (2 * dot(a, r) * dot(a, s) - aa * rs)
                STATS['pairs'] += 1
                if val < 0:
                    raise SystemExit(f"FAIL: negative leaf value {val} at rays {r} {s}")
        STATS['nulls' if node is None else 'refl'] += 1
        return
    j, u, tp, tm = node
    assert j in (0, 1) and len(u) == 5
    um = [-x for x in u]
    if j == 0:
        walk(tp, cut(A0, R0, u), F1, p, q)
        walk(tm, cut(A0, R0, um), F1, p, q)
    else:
        walk(tp, F0, cut(A1, R1, u), p, q)
        walk(tm, F0, cut(A1, R1, um), p, q)


def main():
    d = json.load(open(PATH))
    V = d['sites']
    p, q = d['mu']
    assert (p, q) == (1569, 20000)
    assert len(V) == 27 and all(len(v) == 5 for v in V)
    assert len(set(map(tuple, V))) == 27
    trees = d['trees']
    assert len(trees) == 27
    total_rays = 0
    for i, v in enumerate(V):
        A = [[a - b for a, b in zip(v, w)] for k, w in enumerate(V) if k != i]
        assert rank(A) == 5, "cone not pointed"
        R = sorted(rays_bruteforce(A))
        assert len(R) >= 5, f"cone {i} not full-dimensional"
        total_rays += len(R)
        walk(trees[i], (A, R), (A, R), p, q)
        print(f"site {i:2d}: {len(R)} rays; cumulative leaves {STATS['leaves']}, pair tests {STATS['pairs']}", flush=True)
    n = 6
    margin = 2 * n * q * q - (n - 1) * (q + (n + 1) * p) ** 2
    assert margin > 0
    print(f"total initial rays {total_rays}; leaves {STATS['leaves']} "
          f"(null {STATS['nulls']}, reflection {STATS['refl']}); ray-pair tests {STATS['pairs']}; "
          f"reduction margin 2nq^2-(n-1)(q+(n+1)p)^2 = {margin}")
    print("PASS: K(5,1569/20000) <= 27, hence b(6) <= 28 via Tolmachev Prop. 3.3")


if __name__ == '__main__':
    main()
