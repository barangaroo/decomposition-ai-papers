#!/usr/bin/env python3
"""Exact check of the forbidden-interval corollary  chi(R^d, [1, l]) <= k.

Usage:  python3 verify_interval.py CERTIFICATE.json L_NUM/L_DEN

Run the certificate's own verify.py first. That proves the listed vertices are
exactly the vertices of the Voronoi cell V and that the coloring is proper at
distance 1. This script trusts that vertex list and checks the stronger interval
statement, using only exact rational arithmetic (fractions.Fraction and ints).

Claim. Let D = diam V = 2R (R = max |vertex|; V = -V). Suppose every nonzero
same-color lattice vector s satisfies dist(s, 2V) > l*D, with a minimum m > l*D
over all such s. Scale by t with t*D < 1 and t*m > l (any t slightly below 1/D
works). Then same-colored
points are at distance <= t*D < 1 (same cell) or > l (different cells), so no
same-colored pair has distance in [1, l].

What is checked.
  * Window: if |s| > (1 + l) D then dist(s, 2V) >= |s| - D > l D, because
    2V lies in the ball of radius D. So only |s|^2 <= W = (1 + l)^2 D^2 needs a
    certificate. W is rational, and the window is enumerated exactly.
  * In the window, each same-color s uses the certificate's separating vector g:
    gap = s.g - max_{w in vert(2V)} w.g. It requires gap > 0 and
    gap^2 > l^2 D^2 |g|^2, so dist(s, 2V) >= gap/|g| > l D.
"""
import json
import sys
import time
from fractions import Fraction as F
from math import isqrt


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def matvec(M, z):
    return [sum(M[i][j] * z[j] for j in range(len(z))) for i in range(len(M))]


def inverse(A):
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


def fail(msg):
    print("  FAIL  " + msg)
    sys.exit(1)


def main(path, ell):
    t0 = time.time()
    C = json.loads(open(path).read())
    L = [[F(x) for x in r] for r in C["L"]]
    S = [[int(x) for x in r] for r in C["S"]]
    d = len(L)
    Sinv = inverse(S)
    # |det S| by exact elimination
    A = [[F(x) for x in r] for r in S]
    det = F(1)
    for c in range(d):
        p = next((r for r in range(c, d) if A[r][c] != 0), None)
        if p is None:
            fail("S is singular")
        if p != c:
            A[c], A[p] = A[p], A[c]
            det = -det
        for r in range(c + 1, d):
            f = A[r][c] / A[c][c]
            A[r] = [x - f * y for x, y in zip(A[r], A[c])]
        det *= A[c][c]
    k = abs(det)
    G = [[sum(L[r][i] * L[r][j] for r in range(d)) for j in range(d)] for i in range(d)]
    Ginv = inverse(G)

    verts = [[F(a) for a in x] for x in C["vertices"]]
    R2 = max(dot(x, x) for x in verts)
    D2 = 4 * R2
    if not D2 < 1:
        fail("diam^2 >= 1")
    W = (1 + ell) ** 2 * D2
    print(f"certificate: {path}\n  d = {d}, k = {k}, l = {ell} ~ {float(ell):.6f}")
    print(f"  diam^2 = {float(D2):.12f};  window |s|^2 <= (1+l)^2 diam^2 = {float(W):.6f}")

    # exact, complete window enumeration: z_i^2 <= |Lz|^2 * (G^-1)_ii  (Cauchy-Schwarz)
    bounds = []
    for i in range(d):
        b2 = W * Ginv[i][i]
        bounds.append(isqrt(b2.numerator // b2.denominator) + 1)
    certs = {tuple(c["z"]): [F(a) for a in c["g"]] for c in C["separations"]}
    two_verts = [[2 * a for a in x] for x in verts]
    lD2 = ell * ell * D2

    n_box = n_win = n_same = 0
    worst = None

    def rec(i, z):
        nonlocal n_box, n_win, n_same, worst
        if i == d:
            n_box += 1
            if not any(z):
                return
            q = sum(G[a][b] * z[a] * z[b] for a in range(d) for b in range(d))
            if q > W:
                return
            n_win += 1
            if any(x.denominator != 1 for x in matvec(Sinv, z)):
                return                                   # different color
            n_same += 1
            g = certs.get(tuple(z))
            if g is None:
                fail(f"same-color z={z} in the window has no separation certificate")
            s = matvec(L, z)
            gap = dot(s, g) - max(dot(w, g) for w in two_verts)
            gg = dot(g, g)
            if not (gap > 0 and gap * gap > lD2 * gg):
                fail(f"z={z}: certified dist^2 {float(gap*gap/gg) if gap > 0 else 0:.9f} "
                     f"is not > l^2 diam^2 = {float(lD2):.9f}")
            r = gap * gap / (gg * D2)                    # (certified dist / diam)^2
            if worst is None or r < worst:
                worst = r
            return
        for v in range(-bounds[i], bounds[i] + 1):
            z.append(v)
            rec(i + 1, z)
            z.pop()

    # prune: enumerate with partial quadratic-form test is not needed for d <= 6;
    # the box is small enough (bounds printed below).
    print(f"  enumeration box |z_i| <= {bounds}")
    rec(0, [])
    print(f"  PASS  all {n_same} same-color vectors in the window (of {n_win} lattice vectors there) "
          f"are separated from 2V by more than l * diam")
    print(f"  smallest (certified dist / diam)^2 = {float(worst):.12f}  ->  certified width >= {float(worst)**0.5:.9f}")
    print(f"VERIFIED: chi(R^{d}, [1, l]) <= {k} for l = {ell}   [{time.time()-t0:.1f}s, exact arithmetic]")


if __name__ == "__main__":
    main(sys.argv[1], F(sys.argv[2]))
