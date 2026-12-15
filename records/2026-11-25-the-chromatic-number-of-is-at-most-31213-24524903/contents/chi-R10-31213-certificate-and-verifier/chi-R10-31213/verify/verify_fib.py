#!/usr/bin/env python3
"""Exact verification of chi(R^10) <= k for an E8-fibration lattice coloring.

Standard library only (fractions.Fraction, integers); no floating point decides anything.
Written independently of highd_exact_verify.py (shares no code).

    python3 verify_fib.py CERTIFICATE.json [L_NUM/L_DEN]

Coloring. Lambda = L Z^10 (columns of L are a basis). Each point of R^10 lies in a closed
Voronoi cell V + Lz; give it the color z mod S Z^10. There are |det S| = k colors.

Proof that no two points at distance 1 share a color:
  (a) Same cell: |p - q| <= diam V = D. V = -V, so D = 2 R where R = max_{x in V} |x| is the
      covering radius of Lambda. We show D < 1.
  (b) Cells V+a, V+b with s = b - a in L S Z^10 \\ 0: p - q lies in s + (V - V) = s + 2V, so
      |p - q| >= dist(s, 2V). If |s| > 2 then dist(s, 2V) >= |s| - D > 1 (2V lies in the ball
      of radius D). For every same-color s with |s|^2 <= 4 the certificate lists lattice
      vectors v_i and rationals lam_i >= 0. With g = sum lam_i v_i, every x in V satisfies
      x . v_i <= |v_i|^2 / 2 (definition of V), so max_{y in 2V} y . g <= H = sum lam_i |v_i|^2.
      If gap = s . g - H > 0 and gap^2 > |g|^2, the hyperplane y . g = s . g - gap separates s
      from 2V at distance gap/|g| > 1.

Bounding D (step 3). L is block upper triangular: L = [[B1, G], [0, B2]] with B1 8x8, B2 2x2.
  Lemma. R(Lambda)^2 <= R(B1 Z^8)^2 + R(B2 Z^2)^2.
  Proof. Given (x, y) in R^8 x R^2 pick u in Z^2 with |y - B2 u| <= R(B2), then w in Z^8 with
  |x - G u - B1 w| <= R(B1). The lattice point L (w, u) = (B1 w + G u, B2 u) is within
  sqrt(R(B1)^2 + R(B2)^2) of (x, y).
  R(B1): B1^T B1 = t M with M integral, det M = 1, even diagonal, positive definite. Such M is
  the Gram matrix of E8 (the unique even unimodular lattice of rank 8), whose covering radius
  at minimal norm 2 is 1 (Conway-Sloane, SPLAG ch. 4 sec. 8.1). So R(B1)^2 = t.
  R(B2): for an obtuse superbase b1, b2, b3 = -b1-b2 of a planar lattice (all b_i . b_j <= 0)
  the Delaunay triangle 0, b1, b1+b2 is non-obtuse, so the covering radius is its circumradius:
  R^2 = |b1|^2 |b2|^2 |b1+b2|^2 / (4 (|b1|^2 |b2|^2 - (b1.b2)^2)).
"""
import json
import sys
import time
from fractions import Fraction as F
from math import isqrt

D10, D8 = 10, 8


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def matvec(M, z):
    return [sum(M[i][j] * z[j] for j in range(len(z))) for i in range(len(M))]


def gram(B):  # columns of B are the basis
    n = len(B[0])
    return [[sum(B[r][i] * B[r][j] for r in range(len(B))) for j in range(n)] for i in range(n)]


def det(A):
    A = [list(map(F, r)) for r in A]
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


def int_root(n, k):
    """exact integer k-th root of n >= 0, or None."""
    lo, hi = 0, 1
    while hi ** k <= n:
        hi *= 2
    while lo < hi:
        m = (lo + hi + 1) // 2
        if m ** k <= n:
            lo = m
        else:
            hi = m - 1
    return lo if lo ** k == n else None


def short_vectors(Gm, bound):
    """All nonzero integer z with z^T Gm z <= bound (Gm positive definite, exact, complete).

    Uses Gm = U^T diag(q) U, U unit upper triangular, so z^T Gm z = sum_i q_i (z_i + c_i)^2 with
    c_i = sum_{j>i} U_ij z_j, enumerating z_{n-1}, ..., z_0.
    """
    n = len(Gm)
    A = [list(map(F, r)) for r in Gm]
    q = [F(0)] * n
    U = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    for i in range(n):
        q[i] = A[i][i] - sum(U[k][i] ** 2 * q[k] for k in range(i))
        if q[i] <= 0:
            raise ValueError("Gram matrix not positive definite")
        for j in range(i + 1, n):
            U[i][j] = (A[i][j] - sum(U[k][i] * U[k][j] * q[k] for k in range(i))) / q[i]
    out = []
    z = [0] * n

    def rec(i, rem):
        c = sum(U[i][j] * z[j] for j in range(i + 1, n))
        t = rem / q[i]
        r = isqrt(t.numerator // t.denominator) + 1          # r >= sqrt(t)
        lo = -c - r
        hi = -c + r
        lo_i = lo.numerator // lo.denominator - 1
        hi_i = -((-hi.numerator) // hi.denominator) + 1
        for v in range(lo_i, hi_i + 1):
            e = q[i] * (v + c) ** 2
            if e > rem:
                continue
            z[i] = v
            if i == 0:
                if any(z):
                    out.append(list(z))
            else:
                rec(i - 1, rem - e)
        z[i] = 0

    rec(n - 1, F(bound))
    return out


def check(cond, msg):
    print(("  PASS  " if cond else "  FAIL  ") + msg, flush=True)
    if not cond:
        sys.exit(1)


def main(path, ell=None):
    t0 = time.time()
    C = json.loads(open(path).read())
    L = [[F(x) for x in r] for r in C["L"]]
    S = [[int(x) for x in r] for r in C["S"]]
    K = int(C["k"])
    print(f"certificate: {path}")
    check(len(L) == D10 and all(len(r) == D10 for r in L), "L is 10 x 10")
    k = abs(det(S))
    check(k == K, f"[Z^10 : S Z^10] = |det S| = {k}")
    check(det(gram(L)) > 0, "L is a basis")

    # step 3a: block structure
    check(all(L[i][j] == 0 for i in range(D8, D10) for j in range(D8)),
          "L is block upper triangular [[B1, G], [0, B2]] (rows 9-10, columns 1-8 vanish)")
    B1 = [[L[i][j] for j in range(D8)] for i in range(D8)]
    B2 = [[L[i][j] for j in range(D8, D10)] for i in range(D8, D10)]

    # step 3b: B1 is a scaled E8
    G1 = gram(B1)
    d1 = det(G1)
    rn, rd = int_root(d1.numerator, 8), int_root(d1.denominator, 8)
    check(rn is not None and rd is not None, "det(B1^T B1) is an exact 8th power t^8")
    t = F(rn, rd)
    M = [[x / t for x in r] for r in G1]
    integral = all(x.denominator == 1 for r in M for x in r)
    check(integral and det(M) == 1 and all(M[i][i] % 2 == 0 for i in range(D8)),
          f"B1^T B1 = t M, M integral, det M = 1, even diagonal  =>  B1 Z^8 = sqrt(t) E8,  "
          f"R(B1)^2 = t = {t} ~ {float(t):.12f}")
    R1sq = t

    # step 3c: covering radius of the planar lattice B2 Z^2 via an obtuse superbase
    G2 = gram(B2)
    cands = short_vectors(G2, 4 * max(G2[0][0], G2[1][1]))
    best = None
    for a in cands:
        for b in cands:
            if a[0] * b[1] - a[1] * b[0] not in (1, -1):
                continue
            aa = a[0] ** 2 * G2[0][0] + 2 * a[0] * a[1] * G2[0][1] + a[1] ** 2 * G2[1][1]
            bb = b[0] ** 2 * G2[0][0] + 2 * b[0] * b[1] * G2[0][1] + b[1] ** 2 * G2[1][1]
            ab = a[0] * b[0] * G2[0][0] + (a[0] * b[1] + a[1] * b[0]) * G2[0][1] + a[1] * b[1] * G2[1][1]
            if ab <= 0 and aa + ab >= 0 and bb + ab >= 0:
                best = (aa, bb, ab)
                break
        if best:
            break
    check(best is not None, "planar lattice B2 Z^2 has an obtuse superbase")
    aa, bb, ab = best
    R2sq = aa * bb * (aa + bb + 2 * ab) / (4 * (aa * bb - ab * ab))
    print(f"        R(B2)^2 = {R2sq} ~ {float(R2sq):.12f}")
    D2 = 4 * (R1sq + R2sq)
    check(D2 < 1, f"diam(V)^2 <= 4 (R(B1)^2 + R(B2)^2) = {D2.numerator}/{D2.denominator} "
                  f"~ {float(D2):.12f} < 1")

    # step 4: every same-color s with |s|^2 <= 4 is separated from 2V by more than 1
    LS = [[sum(L[i][m] * S[m][j] for m in range(D10)) for j in range(D10)] for i in range(D10)]
    certs = {}
    for c in C["separations"]:
        certs[tuple(c["z"])] = [(list(map(int, e["v"])), F(e["lam"])) for e in c["terms"]]
    ys = short_vectors(gram(LS), 4)
    n_same, worst = 0, None
    for y in ys:
        z = matvec(S, y)                                  # lattice coordinates of s
        s = matvec(L, z)
        n_same += 1
        terms = certs.get(tuple(z))
        if terms is None:
            check(False, f"no separation certificate for same-color z={z}")
        if any(lam < 0 for _, lam in terms):
            check(False, f"negative multiplier in certificate for z={z}")
        vs = [(matvec(L, v), lam) for v, lam in terms]
        g = [sum(lam * v[i] for v, lam in vs) for i in range(D10)]
        H = sum(lam * dot(v, v) for v, lam in vs)
        gap = dot(s, g) - H
        gg = dot(g, g)
        if not (gap > 0 and gap * gap > gg):
            check(False, f"certificate for z={z} does not prove distance > 1")
        r = gap * gap / gg
        if worst is None or r < worst:
            worst = r
    check(n_same > 0, f"all {n_same} same-color vectors with |s|^2 <= 4 are > 1 from 2V "
                      f"(smallest certified dist^2 = {float(worst):.12f}, dist >= {float(worst) ** 0.5:.10f})")
    print(f"VERIFIED: chi(R^10) <= {K}   [{time.time() - t0:.1f}s, exact rational arithmetic only]")

    # optional interval corollary chi(R^10, [1, ell]) <= K: rescale by slightly less than 1/D.
    # Needs dist(s, 2V) > ell * D for all same-color s. For |s|^2 > (1+ell)^2 D^2 this holds
    # since dist >= |s| - D; we check (1+ell)^2 D2 <= 4 so every other s has a certificate,
    # and that each certificate gives gap^2 > ell^2 D2 |g|^2 (D2 the bound on diam^2 above).
    if ell is not None:
        check((1 + ell) ** 2 * D2 <= 4, f"interval window (1+l)^2 diam^2 <= 4 for l = {ell}")
        check(worst > ell * ell * D2,
              f"every same-color s has dist(s, 2V)^2 >= {float(worst):.12f} > l^2 diam^2 = {float(ell * ell * D2):.12f}")
        print(f"VERIFIED: chi(R^10, [1, l]) <= {K} for l = {ell}   [exact arithmetic]")


if __name__ == "__main__":
    main(sys.argv[1], F(sys.argv[2]) if len(sys.argv) > 2 else None)
