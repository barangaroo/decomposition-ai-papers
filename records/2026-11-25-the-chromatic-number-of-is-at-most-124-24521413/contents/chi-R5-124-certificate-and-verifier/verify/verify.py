#!/usr/bin/env python3
"""Exact verification of chi(R^5) <= 124.

Uses only the Python standard library (fractions.Fraction): no floating point
enters any decision. Run:

    python3 verify/verify.py [data/certificate.json]

The coloring. Lambda = L Z^5 (columns of L are a basis). Every point of R^5
lies in at least one closed Voronoi cell V + Lz, V = {x : |x| <= |x - v| for all
v in Lambda}; give it the color of z mod S Z^5 for one such cell. There are
[Z^5 : S Z^5] = |det S| = 124 colors.

Why no two points at distance 1 share a color. Let p, q have the same color.
  * Same cell: |p - q| <= diam V = D < 1.                                  (step 5)
  * Cells V + a, V + b with s = b - a in S Lambda \ 0:
      p - q lies in s + (V - V) = s + 2V (V is convex and centrally symmetric),
      so |p - q| >= dist(s, 2V).
      If |s|^2 > 4 then dist(s, 2V) >= |s| - D > 2 - 1 = 1.
      If |s|^2 <= 4 the certificate gives g with
          s.g - max_{w in vert(2V)} w.g > 0  and  (that gap)^2 > |g|^2,
      i.e. the hyperplane {y : y.g = s.g - gap} separates s from 2V at
      distance gap/|g| > 1.                                                (step 6)
  In both cases |p - q| > 1.

Steps 1-4 prove that the listed vertices are exactly the vertices of V.
"""
import json
import sys
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import itertools
import time

D5 = 5


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def matvec(M, z):
    return [sum(M[i][j] * z[j] for j in range(len(z))) for i in range(len(M))]


def solve(A, b):
    """Exact Gaussian elimination; None if singular."""
    n = len(A)
    M = [list(A[i]) + [b[i]] for i in range(n)]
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
    A = [list(r) for r in A]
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
    n = len(A)
    cols = [solve(A, [F(int(i == j)) for i in range(n)]) for j in range(n)]
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def lattice_points(L, G, r2):
    """All nonzero z with |Lz|^2 <= r2 (exact). Complete: z_i^2 <= r2 * (G^-1)_ii."""
    Gi = inverse(G)
    bounds = []
    for i in range(D5):
        t = r2 * Gi[i][i]
        bounds.append(isqrt(t.numerator // t.denominator) + 1)
    out = []
    for z in itertools.product(*[range(-b, b + 1) for b in bounds]):
        if any(z):
            q = sum(z[i] * G[i][j] * z[j] for i in range(D5) for j in range(D5))
            if q <= r2:
                out.append(list(z))
    return out


def check(cond, msg):
    print(("  PASS  " if cond else "  FAIL  ") + msg)
    if not cond:
        sys.exit(1)


def main(path):
    t0 = time.time()
    C = json.loads(Path(path).read_text())
    L = [[F(x) for x in r] for r in C["L"]]
    S = [[int(x) for x in r] for r in C["S"]]
    G = [[sum(L[k][i] * L[k][j] for k in range(D5)) for j in range(D5)] for i in range(D5)]
    print(f"certificate: {path}")

    # step 0: the color count
    k = abs(det([[F(x) for x in r] for r in S]))
    check(k == 124, f"[Z^5 : S Z^5] = |det S| = {k}")
    minors = [det([r[:m] for r in G[:m]]) for m in range(1, D5 + 1)]
    check(all(m > 0 for m in minors), "L is a basis (Gram matrix positive definite)")

    facets_z = C["facet_vectors_z"]
    V = [matvec(L, z) for z in facets_z]
    H = [dot(v, v) / 2 for v in V]                     # facet i: x.V[i] <= H[i]
    verts = [[F(a) for a in x] for x in C["vertices"]]
    vset = {tuple(x) for x in verts}
    check(len(vset) == len(verts), f"{len(verts)} distinct vertices, {len(V)} facet vectors")

    # step 1: each listed point is a simple vertex of P = {x : x.V[i] <= H[i] for all i}
    tight = []
    for x in verts:
        vals = [dot(x, v) for v in V]
        if any(a > h for a, h in zip(vals, H)):
            check(False, "a listed vertex violates a facet inequality")
        t = [i for i, (a, h) in enumerate(zip(vals, H)) if a == h]
        if len(t) != D5 or det([V[i] for i in t]) == 0:
            check(False, "a listed vertex is not a simple vertex (needs exactly 5 independent tight facets)")
        tight.append(t)
    check(True, "every listed point is a simple vertex of the facet polytope P")

    # step 2: the vertex list is closed under walking along edges => it is ALL vertices of P
    for x, t in zip(verts, tight):
        for drop in t:
            rows = [V[i] for i in t]
            rhs = [F(0) if i != drop else F(-1) for i in t]
            e = solve(rows, rhs)                         # edge direction leaving facet `drop`
            steps = [((H[j] - dot(x, V[j])) / dot(e, V[j])) for j in range(len(V))
                     if j not in t and dot(e, V[j]) > 0]
            if not steps:
                check(False, "P is unbounded along an edge")
            y = tuple(a + min(steps) * b for a, b in zip(x, e))
            if y not in vset:
                check(False, "edge walk reached a vertex missing from the list")
    check(True, "edge walks from all vertices stay in the list (P bounded, vertex list complete)")

    # step 3: P is exactly the Voronoi cell: no lattice vector cuts any vertex.
    # Only v with |v| <= 2|x| can satisfy x.v > |v|^2/2.
    R2 = max(dot(x, x) for x in verts)
    for z in lattice_points(L, G, 4 * R2):
        v = matvec(L, z)
        h = dot(v, v) / 2
        if any(dot(x, v) > h for x in verts):
            check(False, f"lattice vector z={z} cuts the polytope: facet list incomplete")
    check(True, "P = Voronoi cell V (checked against every lattice vector with |v|^2 <= 4 R^2)")

    # step 4 (informational): volume of V = det L, via the cone decomposition is
    # implied by steps 1-3; not needed for the proof.

    # step 5: diameter
    D2 = F(0)
    for i in range(len(verts)):
        xi = verts[i]
        for j in range(i + 1, len(verts)):
            q = sum((a - b) ** 2 for a, b in zip(xi, verts[j]))
            if q > D2:
                D2 = q
    check(D2 < 1, f"diam(V)^2 = {D2.numerator}/{D2.denominator} ~ {float(D2):.12f} < 1")

    # step 6: every same-color s != 0 with |s|^2 <= 4 is separated from 2V by more than 1
    Sinv = inverse([[F(x) for x in r] for r in S])
    certs = {}
    for c in C["separations"]:
        certs[tuple(c["z"])] = [F(a) for a in c["g"]]
    W2 = [[2 * a for a in x] for x in verts]
    n_same, worst = 0, None
    for z in lattice_points(L, G, F(4)):
        c = matvec(Sinv, z)
        if any(x.denominator != 1 for x in c):
            continue                                     # different color
        n_same += 1
        g = certs.get(tuple(z))
        if g is None:
            check(False, f"no separation certificate for same-color z={z}")
        s = matvec(L, z)
        gap = dot(s, g) - max(dot(w, g) for w in W2)
        if not (gap > 0 and gap * gap > dot(g, g)):
            check(False, f"certificate for z={z} does not prove distance > 1")
        b = gap * gap / dot(g, g)
        if worst is None or b < worst:
            worst = b
    check(True, f"all {n_same} same-color vectors with |s|^2 <= 4 are > 1 away "
                f"(smallest certified dist^2 = {float(worst):.12f})")
    print(f"VERIFIED: chi(R^5) <= 124   [{time.time() - t0:.1f}s, exact rational arithmetic only]")


if __name__ == "__main__":
    here = Path(__file__).resolve().parent.parent
    main(sys.argv[1] if len(sys.argv) > 1 else here / "data" / "certificate.json")
