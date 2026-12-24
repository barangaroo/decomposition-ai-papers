#!/usr/bin/env python3
"""Exact controls for the section on four regular polars.

Check 1 (Remark: isotropic eigen-covector pencil).  For the cubic
    F = 6(x2 x0^2 + x3 x0 x1 + x4 x1^2) + x5^3 + (x3 + x5)^3
with polarization T_{ijk} (F(x) = sum T_{ijk} x_i x_j x_k), base point
e = e0 + e1 + e5 and slices L_i = B^{-1} T(e_i,.,.), B = T(e,.,.), we verify:
  det B = 16; B[L0,L1] = +-(g^x3); B[L0,L3] = +-(g^(x1-x3-x5));
  B[L1,L3] = -B[L0,L3]; g B^{-1} g^T = 0; g(L0+L1) = g; g L3 = 0,
where g = x0 - x1 and (a^b) = a b^T - b a^T.

Check 2 (marked planar algebra).  For R_s = Q[x,y]/(x^2 - s x, y^3 - 3 s y^2 + 2 s^2 y),
s = 0, 1, 4, marked point (0,0), H = maximal ideal of the marked point
(basis x, y, xy, y^2, x y^2), the symmetric bilinear forms on H balanced for
multiplication by x and y form a space of dimension 5 (10 independent balance
equations on 15 coefficients), and for e = x + y the vectors e, xe, ye are
independent.

Pure Python standard library, exact rational arithmetic.  Every check is an
assertion; the script exits with a non-zero status on failure.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import sys
import time
from fractions import Fraction as Fr
from itertools import permutations

T0 = time.time()


def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_inv(A):
    n = len(A)
    M = [[Fr(A[i][j]) for j in range(n)] + [Fr(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [v / pv for v in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return [row[n:] for row in M]


def det(A):
    n = len(A)
    M = [[Fr(v) for v in row] for row in A]
    d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d


def rank(rows):
    M = [[Fr(v) for v in r] for r in rows]
    rk, col = 0, 0
    ncols = len(M[0]) if M else 0
    while rk < len(M) and col < ncols:
        p = next((r for r in range(rk, len(M)) if M[r][col] != 0), None)
        if p is None:
            col += 1
            continue
        M[rk], M[p] = M[p], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][col] != 0:
                f = M[r][col] / M[rk][col]
                M[r] = [a - f * b for a, b in zip(M[r], M[rk])]
        rk += 1
        col += 1
    return rk


def check(cond, msg):
    assert cond, msg
    print("ok:", msg)


# ---------------- Check 1 ----------------
n = 6
T = [[[Fr(0)] * n for _ in range(n)] for _ in range(n)]


def add_monomial(coef, idx):
    """add coef * prod x_idx (idx a triple) to F, symmetrized."""
    perms = set(permutations(idx))
    for p in perms:
        T[p[0]][p[1]][p[2]] += Fr(coef) / len(perms)


add_monomial(6, (2, 0, 0))
add_monomial(6, (3, 0, 1))
add_monomial(6, (4, 1, 1))
add_monomial(1, (5, 5, 5))
# (x3 + x5)^3 = x3^3 + 3 x3^2 x5 + 3 x3 x5^2 + x5^3
add_monomial(1, (3, 3, 3))
add_monomial(3, (3, 3, 5))
add_monomial(3, (3, 5, 5))
add_monomial(1, (5, 5, 5))


def polar(v):
    return [[sum(v[i] * T[i][j][k] for i in range(n)) for k in range(n)] for j in range(n)]


def unit(i):
    return [Fr(int(j == i)) for j in range(n)]


e = [Fr(1), Fr(1), Fr(0), Fr(0), Fr(0), Fr(1)]
B = polar(e)
check(det(B) == 16, "det of the regular polar at e = e0+e1+e5 equals 16")
Binv = mat_inv(B)
L = {i: mat_mul(Binv, polar(unit(i))) for i in (0, 1, 3)}


def comm(X, Y):
    return mat_sub(mat_mul(X, Y), mat_mul(Y, X))


def wedge(a, b):
    return [[a[i] * b[j] - b[i] * a[j] for j in range(n)] for i in range(n)]


def form(X):
    # matrix of (u,v) -> B(Xu, v) is X^T B
    Xt = [list(r) for r in zip(*X)]
    return mat_mul(Xt, B)


g = [Fr(1), Fr(-1), 0, 0, 0, 0]
x3 = unit(3)
m = [Fr(0), Fr(1), Fr(0), Fr(-1), Fr(0), Fr(-1)]
F01 = form(comm(L[0], L[1]))
F03 = form(comm(L[0], L[3]))
F13 = form(comm(L[1], L[3]))
neg = lambda M: [[-v for v in r] for r in M]
check(F01 in (wedge(g, x3), neg(wedge(g, x3))), "B([L0,L1].,.) = +-(g ^ x3)")
check(F03 in (wedge(g, m), neg(wedge(g, m))), "B([L0,L3].,.) = +-(g ^ (x1-x3-x5))")
check(F13 == neg(F03), "B([L1,L3].,.) = -B([L0,L3].,.)")
gBg = sum(g[i] * Binv[i][j] * g[j] for i in range(n) for j in range(n))
check(gBg == 0, "g is isotropic for the dual metric: g B^{-1} g^T = 0")
A = [[L[0][i][j] + L[1][i][j] for j in range(n)] for i in range(n)]
gA = [sum(g[i] * A[i][j] for i in range(n)) for j in range(n)]
gL3 = [sum(g[i] * L[3][i][j] for i in range(n)) for j in range(n)]
check(gA == g, "g o (L0+L1) = g")
check(all(v == 0 for v in gL3), "g o L3 = 0")
check(all(v == 0 for r in comm(A, L[3]) for v in r), "L0+L1 commutes with L3")
check(any(v != 0 for r in F01 for v in r), "the commutator [L0,L1] is nonzero")

# ---------------- Check 2 ----------------
# monomial basis of R_s: 1, x, y, xy, y^2, xy^2 (indices 0..5)
BASIS = [(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (1, 2)]


def reduce_monomial(a, b, s):
    """return vector of x^a y^b in the basis, using x^2 = s x, y^3 = 3 s y^2 - 2 s^2 y."""
    # x part: x^a = s^(a-1) x for a >= 1
    xs = {0: Fr(1)} if a == 0 else {1: Fr(s) ** (a - 1)}
    # y part: reduce y^b
    ypoly = {b: Fr(1)}
    changed = True
    while changed:
        changed = False
        for k in sorted(ypoly):
            if k >= 3 and ypoly[k] != 0:
                c = ypoly.pop(k)
                ypoly[k - 1] = ypoly.get(k - 1, 0) + 3 * s * c
                ypoly[k - 2] = ypoly.get(k - 2, 0) - 2 * s * s * c
                changed = True
                break
    vec = [Fr(0)] * 6
    for xa, xc in xs.items():
        for yb, yc in ypoly.items():
            vec[BASIS.index((xa, yb))] += xc * yc
    return vec


def mult_matrix(gen, s):
    """matrix of multiplication by x (gen=(1,0)) or y (gen=(0,1))."""
    cols = [reduce_monomial(a + gen[0], b + gen[1], s) for (a, b) in BASIS]
    return [[cols[j][i] for j in range(6)] for i in range(6)]


for s in (0, 1, 4):
    X = mult_matrix((1, 0), s)
    Y = mult_matrix((0, 1), s)
    # marked point (0,0): character chi(x)=chi(y)=0; H = span of basis 1..5 (x,y,xy,y^2,xy^2)
    # check H is an ideal: X, Y map H into H (no component on 1)
    for Mx in (X, Y):
        for j in range(1, 6):
            assert Mx[0][j] == 0
    # unknown symmetric form S on H: 15 coefficients S[i][j], i<=j in 1..5
    idx = [(i, j) for i in range(1, 6) for j in range(i, 6)]
    pos = {p: k for k, p in enumerate(idx)}

    def coord(i, j):
        return pos[(min(i, j), max(i, j))]

    eqs = []
    for Mx in (X, Y):
        for u in range(1, 6):
            for w in range(1, 6):
                # S(M u, w) - S(u, M w) = 0
                row = [Fr(0)] * len(idx)
                for k in range(1, 6):
                    if Mx[k][u] != 0:
                        row[coord(k, w)] += Mx[k][u]
                    if Mx[k][w] != 0:
                        row[coord(u, k)] -= Mx[k][w]
                eqs.append(row)
    rk = rank(eqs)
    check(rk == 10 and len(idx) - rk == 5,
          "s=%d: balanced symmetric forms on H have dimension 5 (rank 10 of 15)" % s)
    evec = [Fr(0)] * 6
    evec[1] = Fr(1)
    evec[2] = Fr(1)
    xe = [sum(X[i][j] * evec[j] for j in range(6)) for i in range(6)]
    ye = [sum(Y[i][j] * evec[j] for j in range(6)) for i in range(6)]
    check(rank([evec, xe, ye]) == 3, "s=%d: e = x+y, xe, ye are independent" % s)

print("ALL ASSERTIONS HOLD (%.2f s)" % (time.time() - T0))
sys.exit(0)
