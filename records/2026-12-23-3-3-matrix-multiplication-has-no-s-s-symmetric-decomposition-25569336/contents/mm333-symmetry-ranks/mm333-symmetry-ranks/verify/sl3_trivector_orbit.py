#!/usr/bin/env python3
"""Exact check behind the remark in Section 1: the trivector Phi(X,Y,Z) = tr(X[Y,Z]) restricted to sl_3
(dimension 8) has a stabilizer of dimension 8 in gl(sl_3) = gl_8, so its GL_8-orbit has dimension 56 =
dim Lambda^3 C^8 (the open orbit). Computes the rank of the linear equations
Phi(AX,Y,Z) + Phi(X,AY,Z) + Phi(X,Y,AZ) = 0 in the 64 entries of A over Q.
It does not check the classification of orbits it is compared with (arXiv:1811.12725v2, Theorem 29).
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")
from fractions import Fraction as F
import itertools


def E(i, j):
    return [[F(int((r, c) == (i, j))) for c in range(3)] for r in range(3)]


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(3)] for i in range(3)]


def tr(A):
    return A[0][0] + A[1][1] + A[2][2]


def phi_of(basis):
    n = len(basis)
    return [[[tr(mm(basis[a], sub(mm(basis[b], basis[c]), mm(basis[c], basis[b])))) for c in range(n)]
             for b in range(n)] for a in range(n)]


def stabilizer_dim(phi):
    n = len(phi)
    rows = []
    for a, b, c in itertools.combinations(range(n), 3):
        row = [F(0)] * (n * n)
        for e in range(n):  # A e_d = sum_e A[e][d] e_e
            row[e * n + a] += phi[e][b][c]
            row[e * n + b] += phi[a][e][c]
            row[e * n + c] += phi[a][b][e]
        rows.append(row)
    M, rk = [r[:] for r in rows], 0
    for col in range(n * n):
        piv = next((i for i in range(rk, len(M)) if M[i][col] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        p = M[rk][col]
        M[rk] = [x / p for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][col] != 0:
                f = M[i][col]
                M[i] = [x - f * y for x, y in zip(M[i], M[rk])]
        rk += 1
    return n * n - rk


def main():
    sl3 = [E(0, 1), E(0, 2), E(1, 0), E(1, 2), E(2, 0), E(2, 1), sub(E(0, 0), E(1, 1)), sub(E(1, 1), E(2, 2))]
    phi = phi_of(sl3)
    assert phi[0][2][6] != 0 or any(phi[a][b][c] for a in range(8) for b in range(8) for c in range(8))
    d = stabilizer_dim(phi)
    assert d == 8, d
    assert 64 - d == 56  # = dim Lambda^3 C^8: open orbit
    # control: the decomposable trivector e1^e2^e3 in Lambda^3 C^8 has orbit of dimension
    # dim Gr(3,8) + 1 = 16, so its stabilizer has dimension 48
    dec = [[[F(0)] * 8 for _ in range(8)] for _ in range(8)]
    for (a, b, c), s in {(0, 1, 2): 1, (1, 2, 0): 1, (2, 0, 1): 1, (1, 0, 2): -1, (0, 2, 1): -1, (2, 1, 0): -1}.items():
        dec[a][b][c] = F(s)
    assert stabilizer_dim(dec) == 48
    print("SL3_TRIVECTOR_ORBIT_OK: stabilizer of tr(X[Y,Z]) on sl_3 in gl_8 has dimension 8; orbit dimension 56 = dim Lambda^3 C^8")


if __name__ == "__main__":
    main()
