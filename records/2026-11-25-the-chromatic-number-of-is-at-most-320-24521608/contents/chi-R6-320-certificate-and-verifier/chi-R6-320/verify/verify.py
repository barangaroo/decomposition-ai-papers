#!/usr/bin/env python3
"""Exact verification of chi(R^6) <= 320.

Uses only the Python standard library. Every decision is an exact comparison of
integers or fractions.Fraction values: no floating point enters any decision.
Run:

    python3 verify/verify.py [data/certificate.json]

The coloring. Lambda = L Z^6 (columns of L are a basis). Every point of R^6
lies in at least one closed Voronoi cell V + Lz, V = {x : |x| <= |x - v| for all
v in Lambda}; give it the color of z mod S Z^6 for one such cell. There are
[Z^6 : S Z^6] = |det S| = 320 colors.

Why no two points at distance 1 share a color. Let p, q have the same color.
  * Same cell: |p - q| <= diam V = D < 1.                                  (step 5)
  * Cells V + a, V + b with s = b - a in S Lambda \\ 0:
      p - q lies in s + (V - V) = s + 2V (V is convex and centrally symmetric),
      so |p - q| >= dist(s, 2V).
      If |s|^2 > 4 then dist(s, 2V) >= |s| - D > 2 - 1 = 1.
      If |s|^2 <= 4 the certificate gives g with
          s.g - max_{w in vert(2V)} w.g > 0  and  (that gap)^2 > |g|^2,
      i.e. the hyperplane {y : y.g = s.g - gap} separates s from 2V at
      distance gap/|g| > 1.                                                (step 6)
  In both cases |p - q| > 1.

Steps 1-4 prove that the listed vertices are exactly the vertices of V.
Step 5 uses V = -V: for x, y in V, |x - y| <= |x| + |y| <= 2R with
R = max |vertex|, and x, -x are both in V, so diam V = 2R exactly.

Speed. Vertex and lattice coordinates are brought to common denominators so
that the inner loops compare Python integers; this is exact and only changes
how fast the same inequalities are decided.
"""
import json
import sys
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path
import itertools
import time

DIM = 6
K = 320


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def matvec(M, z):
    return [sum(M[i][j] * z[j] for j in range(len(z))) for i in range(len(M))]


def lcm(a, b):
    return a * b // gcd(a, b)


def solve(A, b):
    """Exact Gaussian elimination; None if singular."""
    n = len(A)
    M = [[F(x) for x in A[i]] + [F(b[i])] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


def det(A):
    A = [[F(x) for x in r] for r in A]
    n, s = len(A), F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            s = -s
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            A[r] = [x - f * y for x, y in zip(A[r], A[c])]
        s *= A[c][c]
    return s


def inverse(A):
    """Exact Gauss-Jordan inverse (A assumed nonsingular; checked by the callers)."""
    n = len(A)
    M = [[F(x) for x in A[i]] + [F(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        piv = M[c][c]
        M[c] = [x / piv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]


def lattice_points(Li, q, r2):
    """All nonzero z with |L z|^2 <= r2, L = Li/q upper triangular (exact, complete).

    Enumerates z_d, z_{d-1}, ..., z_1 in turn: coordinate i of Li z depends only on
    z_i..z_d, so each partial sum of squares is a lower bound for the full one.
    """
    B = r2 * q * q                        # |Li z|^2 <= B
    out = []

    def rec(i, z, rem, partial):
        # partial[r] = sum_{j>i} Li[r][j] z_j for r <= i
        a = Li[i][i]
        c = partial[i]
        # need (a z_i + c)^2 <= rem; widen the integer range by one and test exactly
        lim = isqrt(int(rem.numerator // rem.denominator)) + 1 if rem >= 0 else -1
        if lim < 0:
            return
        lo = (-lim - c) // a - 1
        hi = (lim - c) // a + 1
        for zi in range(lo, hi + 1):
            t = a * zi + c
            r = rem - t * t
            if r < 0:
                continue
            z[i] = zi
            if i == 0:
                if any(z):
                    out.append(list(z))
            else:
                newp = [partial[rr] + Li[rr][i] * zi for rr in range(i)]
                rec(i - 1, z, r, newp)
        z[i] = 0

    rec(DIM - 1, [0] * DIM, F(B), [0] * DIM)
    return out


def check(cond, msg):
    print(("  PASS  " if cond else "  FAIL  ") + msg, flush=True)
    if not cond:
        sys.exit(1)


def main(path):
    t0 = time.time()
    C = json.loads(Path(path).read_text())
    L = [[F(x) for x in r] for r in C["L"]]
    S = [[int(x) for x in r] for r in C["S"]]
    print(f"certificate: {path}")
    check(len(L) == DIM and all(len(r) == DIM for r in L), f"L is {DIM} x {DIM}")
    check(all(L[i][j] == 0 for i in range(DIM) for j in range(i)) and all(L[i][i] > 0 for i in range(DIM)),
          "L is upper triangular with positive diagonal")
    q = 1
    for r in L:
        for x in r:
            q = lcm(q, x.denominator)
    Li = [[int(x * q) for x in r] for r in L]            # L = Li / q, Li integer
    G = [[sum(L[k][i] * L[k][j] for k in range(DIM)) for j in range(DIM)] for i in range(DIM)]

    # step 0: the color count and the coloring map
    k = abs(det(S))
    check(k == K, f"[Z^{DIM} : S Z^{DIM}] = |det S| = {k}")
    minors = [det([r[:m] for r in G[:m]]) for m in range(1, DIM + 1)]
    check(all(m > 0 for m in minors), "L is a basis (Gram matrix positive definite)")
    cm = C["coloring_map"]
    mods, rows = cm["moduli"], cm["rows"]
    prod = 1
    for m in mods:
        prod *= m
    phi = lambda z: tuple(dot(r, z) % m for r, m in zip(rows, mods))
    kills = all(phi([S[i][j] for i in range(DIM)]) == (0,) * len(mods) for j in range(DIM))
    seen, frontier = {(0,) * len(mods)}, [(0,) * len(mods)]
    gens = [phi([int(i == j) for i in range(DIM)]) for j in range(DIM)]
    while frontier:
        a = frontier.pop()
        for g in gens:
            b = tuple((x + y) % m for x, y, m in zip(a, g, mods))
            if b not in seen:
                seen.add(b)
                frontier.append(b)
    check(kills and prod == K and len(seen) == K,
          "phi(z) = (rows.z mod " + "x".join(map(str, mods)) + f") kills S Z^{DIM} and is onto a group "
          f"of order {K}, so ker phi = S Z^{DIM} (informational: the proof uses S directly)")

    facets_z = C["facet_vectors_z"]
    Vq = [matvec(Li, z) for z in facets_z]               # facet vectors times q (integers)
    Nq = [dot(v, v) for v in Vq]                         # |v|^2 q^2
    verts = [[F(a) for a in x] for x in C["vertices"]]
    m = 1
    for x in verts:
        for a in x:
            m = lcm(m, a.denominator)
    Xm = [[int(a * m) for a in x] for x in verts]       # vertex times m (integers)
    vset = {tuple(x) for x in Xm}
    check(len(vset) == len(Xm), f"{len(Xm)} distinct vertices, {len(Vq)} facet vectors")
    # facet i: x.v_i <= |v_i|^2/2  <=>  2 q (X.Vq_i) <= m |Vq_i|^2  with X = m x, Vq_i = q v_i
    Hm = [m * n for n in Nq]

    # step 1: each listed point is a simple vertex of P = {x : x.v_i <= |v_i|^2/2 for all i}
    tight = []
    for X in Xm:
        t = []
        for i, (v, h) in enumerate(zip(Vq, Hm)):
            a = 2 * q * dot(X, v)
            if a > h:
                check(False, "a listed vertex violates a facet inequality")
            if a == h:
                t.append(i)
        if len(t) != DIM or det([Vq[i] for i in t]) == 0:
            check(False, f"a listed vertex is not a simple vertex (needs exactly {DIM} independent tight facets)")
        tight.append(t)
    check(True, "every listed point is a simple vertex of the facet polytope P")

    # step 2: the vertex list is closed under walking along edges => it is ALL vertices of P
    # In units of 1/m the edge is X + s E (E an integer direction with Vq_i.E = 0 on the
    # other tight facets and < 0 on the dropped one); facet j stays satisfied while
    # 2q (X + s E).Vq_j <= Hm_j, i.e. s <= (Hm_j - 2q X.Vq_j) / (2q E.Vq_j) when E.Vq_j > 0.
    for X, t in zip(Xm, tight):
        A = [Vq[i] for i in t]
        Ainv = inverse(A)                                # columns: A e = unit vectors
        tset = set(t)
        for col in range(DIM):
            e = [-Ainv[r][col] for r in range(DIM)]      # leaves facet t[col], stays on the others
            den = 1
            for a in e:
                den = lcm(den, a.denominator)
            E = [int(a * den) for a in e]
            best = None
            for j, (v, h) in enumerate(zip(Vq, Hm)):
                if j in tset:
                    continue
                ev = dot(E, v)
                if ev > 0:
                    step = F(h - 2 * q * dot(X, v), 2 * q * ev)
                    if best is None or step < best:
                        best = step
            if best is None:
                check(False, "P is unbounded along an edge")
            Y = [a + best * b for a, b in zip(X, E)]     # the next vertex, in units of 1/m
            if any(y.denominator != 1 for y in Y) or tuple(int(y) for y in Y) not in vset:
                check(False, "edge walk reached a vertex missing from the list")
    check(True, "edge walks from all vertices stay in the list (P bounded, vertex list complete)")

    # step 3: P is exactly the Voronoi cell: no lattice vector cuts any vertex.
    # Only v with |v| <= 2|x| can satisfy x.v > |v|^2/2.
    R2m2 = max(dot(X, X) for X in Xm)                    # R^2 m^2
    R2 = F(R2m2, m * m)
    n3 = 0
    for z in lattice_points(Li, q, 4 * R2):
        v = matvec(Li, z)
        h = m * dot(v, v)
        n3 += 1
        if any(2 * q * dot(X, v) > h for X in Xm):
            check(False, f"lattice vector z={z} cuts the polytope: facet list incomplete")
    check(True, f"P = Voronoi cell V (checked against all {n3} lattice vectors with |v|^2 <= 4 R^2)")

    # step 4: central symmetry of the vertex list (V = -V; also implied by steps 1-3)
    check(all(tuple(-a for a in X) in vset for X in Xm), "vertex list is centrally symmetric")

    # step 5: diameter = 2R
    D2 = 4 * R2
    check(D2 < 1, f"diam(V)^2 = 4 R^2 = {D2.numerator}/{D2.denominator} ~ {float(D2):.12f} < 1")

    # step 6: every same-color s != 0 with |s|^2 <= 4 is separated from 2V by more than 1
    Sinv = inverse(S)
    certs = {}
    for c in C["separations"]:
        certs[tuple(c["z"])] = [F(a) for a in c["g"]]
    n_same, worst = 0, None
    for z in lattice_points(Li, q, F(4)):
        c = matvec(Sinv, z)
        if any(x.denominator != 1 for x in c):
            continue                                     # different color
        n_same += 1
        g = certs.get(tuple(z))
        if g is None:
            check(False, f"no separation certificate for same-color z={z}")
        gd = 1
        for a in g:
            gd = lcm(gd, a.denominator)
        Gi = [int(a * gd) for a in g]                    # g = Gi/gd
        sq = matvec(Li, z)                               # s = sq/q
        # gap = s.g - max_w (2 x_w).g = [m s_q.Gi - 2 q max X.Gi] / (q m gd)
        num = m * dot(sq, Gi) - 2 * q * max(dot(X, Gi) for X in Xm)
        gap = F(num, q * m * gd)
        if not (gap > 0 and gap * gap > dot(g, g)):
            check(False, f"certificate for z={z} does not prove distance > 1")
        b = gap * gap / dot(g, g)
        if worst is None or b < worst:
            worst = b
    check(n_same > 0 and worst > F(10053, 10000), f"all {n_same} same-color vectors with |s|^2 <= 4 are > 1 away, indeed dist^2 > 1.0053 "
                      f"(smallest certified dist^2 = {worst.numerator}/{worst.denominator} ~ {float(worst):.12f})")
    print(f"VERIFIED: chi(R^{DIM}) <= {K}   [{time.time() - t0:.1f}s, exact rational arithmetic only]")


if __name__ == "__main__":
    here = Path(__file__).resolve().parent.parent
    main(sys.argv[1] if len(sys.argv) > 1 else here / "data" / "certificate.json")
