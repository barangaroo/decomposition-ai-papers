#!/usr/bin/env python3
"""Stress tests for Theorem 1: recompute by other routes, boundary cases, mutations.

Independent of the computations in small_n567.py, blocks_67.py and certs_char35.py (only the input
data - witness matrices, certificate matrices and lines - are shared; all arithmetic is redone here
with separate code: Ryser permanents, Bareiss determinants, full Hessians, Gaussian elimination
mod p, polynomial arithmetic over F_p written here, and Macaulay2 for the Groebner bases).

S1. Every witness of Table 2 and both minors of Lemma 12 from the Hessian entries of the minor (Ryser
    permanent, integer Bareiss determinant); |det| a power of 2; det G equals Table 2; the 24 witness
    matrices are distinct; each of the nine X patterns contains P_5 or its transpose.
S2. Lemma 22: for z_0 in {Z_{3,4} (n = 5, 6), P_Z, the two 4x5 matrices of Lemma 26, the two 5x6
    matrices of Lemma 27}, the full Hessian at z_0 has nonzero rows only in rows r_1, r_2 and rank 4
    mod p for p in {3, 5, 7, 11, 13} where the lemma uses the matrix; Lemma 25: the four equations,
    H y = 0, rank 4 mod p.
S3. Cubic terms: perm(z_0 + lam y) at lam = 0..d by Ryser (d = 5 for Lemmas 23, 25; d = 3 for Lemma 24), interpolated: Lemma 23 (-2 lam^3 D_3(x)),
    Lemma 24 (2 sum u_i v^T M_i w), Lemma 25 (-4 lam^3), at random integer data.
S4. Lemma 19, condition (ii): evaluation ranks >= T(m,k) for k = 3, 4 at fresh random points and
    fresh random minors (Gaussian elimination mod p written here).
S5. Lemma 19, condition (iii): unit ideals on every chart recomputed in Macaulay2.
S6. Lemma 19, condition (iv), for the four certificates: det M(u + t v) by
    Leibniz expansion over F_p[t], degree, and gcd(g, g') = 1 by a Euclid written here.
S7. Case statements by sampling with a separate containment search: n = 7, five rows missing five
    cells, no empty column, contain P_7; n = 8, six rows missing t <= 5 cells contain P_8.
S8. Boundary cases: the blocks of ones fail exactly at the excluded characteristics (M_w = 0 for
    w = (1,...,1) when p | m - 2; b_I = (m-3)! = 0 when p <= m - 3).
S10. The remark after Theorem 1: the Hessian of perm_n at the identity matrix is J - I on diagonal cells plus exchange
    blocks, of rank n^2 or n^2 - 1 (when p | n - 1), for n = 5..8 and p in {3, 5, 7, 11, 13}.
S9. Mutations: each component script with --mutate must fail (14 mutations), plus mutations here
    (witness entries, lines, certificate entries, the case table of check.py).
Run: python3 stress.py   (needs SymPy, Singular and Macaulay2; do not pass -O)
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import itertools
import os
import random
import shutil
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import certs_char35 as C35  # noqa: E402  (data only: matrices, V_k, lines)
import check as CHK  # noqa: E402  (data only: the case table)

M2 = os.environ.get("M2") or shutil.which("M2") or "M2"
MUT = 0


# ---------------------------------------------------------------- exact helpers (written here)
def ryser(A):
    n = len(A)
    if n == 0:
        return 1
    tot = 0
    for mask in range(1, 1 << n):
        cols = [j for j in range(n) if mask >> j & 1]
        prod = 1
        for i in range(n):
            s = 0
            for j in cols:
                s += A[i][j]
            prod *= s
            if prod == 0:
                break
        tot += (-1) ** (n - len(cols)) * prod
    return tot


def bareiss(M):
    M = [list(r) for r in M]
    n = len(M)
    if n == 0:
        return 1
    sign, prev = 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if sw is None:
                return 0
            M[k], M[sw] = M[sw], M[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def rank_mod(rows, p):
    A = [[x % p for x in r] for r in rows]
    rk, ncol = 0, len(A[0]) if A else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(A)) if A[i][c]), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = pow(A[rk][c], p - 2, p)
        A[rk] = [x * inv % p for x in A[rk]]
        for i in range(len(A)):
            if i != rk and A[i][c]:
                f = A[i][c]
                A[i] = [(x - f * y) % p for x, y in zip(A[i], A[rk])]
        rk += 1
    return rk


def det_mod(M, p):
    A = [[x % p for x in r] for r in M]
    n, d = len(A), 1
    for c in range(n):
        piv = next((i for i in range(c, n) if A[i][c]), None)
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d = d * A[c][c] % p
        inv = pow(A[c][c], p - 2, p)
        for i in range(c + 1, n):
            if A[i][c]:
                f = A[i][c] * inv % p
                A[i] = [(x - f * y) % p for x, y in zip(A[i], A[c])]
    return d % p


def pow2(d):
    d = abs(d)
    return d > 0 and d & (d - 1) == 0


def hess_entry(z, a, b):
    n = len(z)
    if a[0] == b[0] or a[1] == b[1]:
        return 0
    return ryser([[z[i][j] for j in range(n) if j not in (a[1], b[1])] for i in range(n) if i not in (a[0], b[0])])


def full_hessian(z):
    n = len(z)
    cells = [(i, j) for i in range(n) for j in range(n)]
    return cells, [[hess_entry(z, a, b) for b in cells] for a in cells]


def mat(rows, n):
    z = [[0] * n for _ in range(n)]
    for i, r in enumerate(rows):
        for j, ch in enumerate(r):
            z[i][j] = int(ch)
    return z


# ---------------------------------------------------------------- S1 witnesses
def witnesses():
    def Pn(n):
        z = [[0] * n for _ in range(n)]
        for j in range(n - 2):
            z[j][j] = 1
        z[0][n - 2] = z[0][n - 1] = 1
        return z

    def bits(cols):
        return [[(c >> i) & 1 for c in cols] for i in range(3)]

    R5 = ["10111", "11011", "11000"]
    R7 = ["1011011", "1101011", "1110011", "0000111", "1110011"]
    W = [  # name, n, matrix, (i, i') 1-based, J 1-based
        ("Q_1", 5, mat(["10110", "01110", "00111"], 5), (4, 5), (1, 2, 3, 4, 5)),
        ("Q_2", 5, mat(["10000", "01110", "00111"], 5), (4, 5), (2, 3, 4, 5)),
        ("Q_3", 5, mat(["01011", "00111", "10000"], 5), (4, 5), (2, 3, 4, 5)),
        ("Q_5", 6, mat(["100000", "010000", "001110", "000111"], 6), (5, 6), (3, 6, 4, 5)),
        ("R_5", 5, mat(R5, 5), (4, 5), (1, 3, 4, 5)),
        ("R_5+I_1", 6, mat([r + "0" for r in R5] + ["000001"], 6), (5, 6), (1, 3, 4, 5)),
        ("W_6^a", 6, mat(["101100", "110011", "001010", "000001"], 6), (5, 6), (1, 2, 3, 4)),
        ("W_6^b", 6, mat(["011010", "011110", "100011", "100110"], 6), (5, 6), (1, 2, 4, 5)),
        ("W_6^c", 6, mat(["111001", "110010", "001101", "000001"], 6), (5, 6), (1, 2, 3, 5)),
        ("R_7", 7, mat(R7, 7), (6, 7), (1, 5, 6, 7)),
        ("W_7", 7, mat(["0100100", "1100101", "1001100", "0011010", "1011011"], 7), (6, 7), (1, 2, 4, 7)),
        ("R_7+I_1", 8, mat([r + "0" for r in R7] + ["00000001"], 8), (7, 8), (1, 5, 6, 7)),
        ("X_a", 5, mat(["11101", "11110", "10000", "10000"], 5), (3, 5), (2, 3, 4)),
        ("X_b", 5, mat(["01111", "11110", "10000", "10000"], 5), (3, 5), (2, 3, 4)),
        ("X_c", 5, mat(["01111", "01111", "10000", "10000"], 5), (3, 5), (2, 3, 4)),
        ("X_d", 5, mat(["01111", "11100", "10000", "10000", "10000"], 5), (3, 4), (2, 4, 5)),
        ("X_f", 5, mat(["01111", "01110", "10000", "10000", "10000"], 5), (3, 4), (2, 3, 4)),
        ("X_g", 5, mat(["01011", "10111", "10000", "10000", "10000"], 5), (3, 4), (2, 3, 4)),
        ("X_h", 5, [r for r in bits((3, 3, 3, 5, 6))] + [[0] * 5, [0] * 5], (4, 5), (1, 2, 3)),
        ("X_i", 5, [r for r in bits((3, 3, 5, 5, 6))] + [[0] * 5, [0] * 5], (4, 5), (1, 2, 3)),
    ]
    for n in (5, 6, 7, 8):
        W.append((f"P_{n}", n, Pn(n), (n - 1, n), (1, n - 1, n)))
    return W


def witness_minor(z, ii, J):
    i1, i2 = ii[0] - 1, ii[1] - 1
    rows = [(i1, j - 1) for j in J] + [(i2, j - 1) for j in J]
    cols = [(i2, j - 1) for j in J] + [(i1, j - 1) for j in J]
    return bareiss([[hess_entry(z, a, b) for b in cols] for a in rows])


# Lemma 12: the two minors computed directly (matrix rows, row cells, column cells; 0-based)
DIRECT_MINORS = [
    (["11110", "11110", "10000", "10000", "10000"], [(2, 4), (3, 4), (4, 4), (2, 1), (3, 1), (4, 1)],
     [(2, 1), (3, 1), (4, 1), (2, 4), (3, 4), (4, 4)], 256),
    (["11110", "01110", "10000", "10000", "10000"], [(2, 1), (2, 4), (3, 1), (3, 4), (4, 1), (4, 4)],
     [(2, 1), (2, 4), (3, 1), (3, 4), (4, 1), (4, 4)], -256),
]


def data_fingerprint():
    """sha256 of the input data used here and in blocks_67.py's evaluation certificates, and of the source of the
    stress routines that hold their own data (S2, S3, S6, S7, S8, S10, witnesses): a tamper check."""
    import hashlib
    import json
    import blocks_67 as B67
    import inspect
    src = "".join(inspect.getsource(f) for f in (S2, S3, S6, S7, S8, S10, witnesses))
    d = json.dumps([[(a, b, c, list(e), list(f)) for a, b, c, e, f in witnesses()], [list(map(str, c)) for c in CERTS],
                    B67.C2_CERTS, B67.C3_CERTS, B67.C2_F3, B67.C3_F3, DIRECT_MINORS, src], sort_keys=True, default=str)
    return hashlib.sha256(d.encode()).hexdigest()


def S1():
    assert data_fingerprint() == "c35f1f75d1f4f52cb32fb1da2ce2eaa1a8eb2b61b1b503797c2e82a72cc837ba"
    table = {"Q_1": 8, "Q_2": -4, "Q_3": -4, "Q_5": -4, "R_5": -32, "R_5+I_1": -32, "W_6^a": -4, "W_6^b": -32,
             "W_6^c": -4, "R_7": -16384, "W_7": -128, "R_7+I_1": -16384, "X_a": 2, "X_b": 2, "X_c": 16, "X_d": 4,
             "X_f": 2, "X_g": 4, "X_h": 16, "X_i": 16, "P_5": 2, "P_6": 2, "P_7": 2, "P_8": 2}
    dets = {}
    for name, n, z, ii, J in witnesses():
        assert len(z) == n and all(len(r) == n for r in z), name
        if name.startswith("P_"):
            assert name == f"P_{n}" and sum(map(sum, z)) == n, name
        d = witness_minor(z, ii, J)
        i1, i2 = ii[0] - 1, ii[1] - 1
        G = [[0 if a == b else ryser([[z[i][j] for j in range(n) if j not in (a - 1, b - 1)]
                                       for i in range(n) if i not in (i1, i2)]) for b in J] for a in J]
        dG = bareiss(G)
        assert dG == table[name] and d == dG * dG and pow2(d), (name, d, dG)
        dets[name] = d
    for rows_s, rcells, ccells, want in DIRECT_MINORS:
        zz = mat(rows_s, 5)
        d = bareiss([[hess_entry(zz, a, b) for b in ccells] for a in rcells])
        assert d == want, (d, want)
    Xe = mat(DIRECT_MINORS[1][0], 5)
    # Table 2 as printed (rows of P as bit strings), compared entry by entry with the matrices used here
    T2 = {"Q_1": ["10110", "01110", "00111"], "Q_2": ["10000", "01110", "00111"], "Q_3": ["01011", "00111", "10000"],
          "Q_5": ["100000", "010000", "001110", "000111"], "R_5": ["10111", "11011", "11000"],
          "W_6^a": ["101100", "110011", "001010", "000001"], "W_6^b": ["011010", "011110", "100011", "100110"],
          "W_6^c": ["111001", "110010", "001101", "000001"],
          "R_7": ["1011011", "1101011", "1110011", "0000111", "1110011"],
          "W_7": ["0100100", "1100101", "1001100", "0011010", "1011011"],
          "X_a": ["11101", "11110", "10000", "10000"], "X_b": ["01111", "11110", "10000", "10000"],
          "X_c": ["01111", "01111", "10000", "10000"], "X_d": ["01111", "11100", "10000", "10000", "10000"],
          "X_f": ["01111", "01110", "10000", "10000", "10000"], "X_g": ["01011", "10111", "10000", "10000", "10000"],
          "X_h": ["11110", "11101", "00011"], "X_i": ["11110", "11001", "00111"]}
    R5r, R7r = ["10111", "11011", "11000"], ["1011011", "1101011", "1110011", "0000111", "1110011"]
    T2["R_5+I_1"] = [r + "0" for r in R5r] + ["000001"]
    T2["R_7+I_1"] = [r + "0" for r in R7r] + ["00000001"]
    for n in (5, 6, 7, 8):
        T2[f"P_{n}"] = ["1" + "0" * (n - 3) + "11"] + ["0" * j + "1" + "0" * (n - j - 1) for j in range(1, n - 2)]
    JT = {"Q_1": (4, 5, (1, 2, 3, 4, 5)), "Q_2": (4, 5, (2, 3, 4, 5)), "Q_3": (4, 5, (2, 3, 4, 5)), "Q_5": (5, 6, (3, 6, 4, 5)),
          "R_5": (4, 5, (1, 3, 4, 5)), "R_5+I_1": (5, 6, (1, 3, 4, 5)), "W_6^a": (5, 6, (1, 2, 3, 4)),
          "W_6^b": (5, 6, (1, 2, 4, 5)), "W_6^c": (5, 6, (1, 2, 3, 5)), "R_7": (6, 7, (1, 5, 6, 7)), "W_7": (6, 7, (1, 2, 4, 7)),
          "R_7+I_1": (7, 8, (1, 5, 6, 7)), "X_a": (3, 5, (2, 3, 4)), "X_b": (3, 5, (2, 3, 4)), "X_c": (3, 5, (2, 3, 4)),
          "X_d": (3, 4, (2, 4, 5)), "X_f": (3, 4, (2, 3, 4)), "X_g": (3, 4, (2, 3, 4)), "X_h": (4, 5, (1, 2, 3)),
          "X_i": (4, 5, (1, 2, 3))}
    for n in (5, 6, 7, 8):
        JT[f"P_{n}"] = (n - 1, n, (1, n - 1, n))
    assert set(T2) == set(JT) and len(T2) == 24
    for name, n, z, ii, J in witnesses():
        assert (ii[0], ii[1], tuple(J)) == JT[name], name
        if True:
            rows = ["".join(str(x) for x in r) for r in z]
            want = T2[name] + ["0" * n] * (n - len(T2[name]))
            assert rows == want, (name, rows, want)
    mats = [str(z) for _, _, z, _, _ in witnesses()]
    assert len(set(mats)) == len(mats) == 24
    xs = [(nm, z) for nm, n, z, _, _ in witnesses() if nm.startswith("X_")] + [("X_e", Xe)]
    assert len(xs) == 9
    for nm, z in xs:
        Sx = {(i, j) for i in range(5) for j in range(5) if z[i][j]}
        assert contains_Pn(Sx, 5) or contains_Pn({(j, i) for i, j in Sx}, 5), nm
    print(f"S1 witnesses from the Hessian entries of each minor: {len(dets) + 2} minors, all |det| powers of 2; "
          f"24 distinct witness matrices; the nine X patterns contain P_5 or its transpose")
    return dets


# ---------------------------------------------------------------- S2 Hessian kernels
def circ(first):
    m = len(first)
    return [[first[(j - i) % m] for j in range(m)] for i in range(m)]


def S2():
    cases = []
    Z34 = [[1, 1, 0, 1], [0, 1, 1, 1], [1, 0, 1, 1]]
    z5 = [r + [0] for r in Z34] + [[0] * 5, [0] * 5]
    z6 = [r + [0, 0] for r in Z34] + [[0, 0, 0, 0, 1, 0], [0] * 6, [0] * 6]
    PZ = [[1 if (i < 3 and (j == i or j == 3)) else 0 for j in range(5)] for i in range(5)]
    Za = [[1, 1, 0, 0, 1], [0, 1, 1, 0, 1], [0, 0, 1, 1, 1], [1, 0, 0, 1, 1]]
    Zb = [[1, 2, 0, 1, 0], [0, 1, 2, 0, 1], [1, 0, 1, 2, 0], [0, 1, 0, 1, 2]]
    Zc = [r + [1] for r in circ([1, 1, 0, 0, 0])]
    Zd = [r + [1] for r in circ([1, 1, 1, 0, 0])]
    pad = lambda Z, n: [r + [0] * (n - len(r)) for r in Z] + [[0] * n for _ in range(n - len(Z))]
    cases = [("Z_{3,4}, n=5", z5, (3, 5, 7, 11, 13)), ("Z_{3,4}+I_1, n=6", z6, (3, 5, 7, 11, 13)),
             ("P_Z", PZ, (3, 5, 7, 11, 13)), ("Lemma 26 char!=2,5", pad(Za, 6), (3, 7, 11, 13)),
             ("Lemma 26 char 5", pad(Zb, 6), (5,)), ("Lemma 27 char!=2,3", pad(Zc, 7), (5, 7, 11, 13)),
             ("Lemma 27 char 3", pad(Zd, 7), (3,))]
    for name, z, primes in cases:
        n = len(z)
        cells, H = full_hessian(z)
        for a, row in zip(cells, H):
            if any(row):
                assert a[0] in (n - 2, n - 1), (name, a)
        for p in primes:
            assert rank_mod(H, p) == 4, (name, p)
    # Lemma 25
    S = {(0, j) for j in range(4)} | {(1, j) for j in range(4)} | {(2, 0), (3, 0)}
    z = [[1 if (i, j) in S else 0 for j in range(5)] for i in range(5)]
    cells, H = full_hessian(z)
    assert {x for r in H for x in r} == {0, 2}
    idx = {c: k for k, c in enumerate(cells)}
    eqs = [[(4, 4)], [(4, 1), (4, 2), (4, 3)], [(2, 4), (3, 4)], [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)]]
    E = [[1 if c in e else 0 for c in cells] for e in eqs]
    for p in (3, 5, 7, 11, 13):
        assert rank_mod(H, p) == 4 and rank_mod(E + [[x // 2 for x in r] for r in H], p) == 4
    y = [[0] * 5, [0] * 5, [0, -1, 0, 0, 1], [0, 1, 0, 0, -1], [0, 1, -1, 0, 0]]
    yv = [y[i][j] for i, j in cells]
    assert all(sum(h * v for h, v in zip(r, yv)) == 0 for r in H)
    print(f"S2 Hessian kernels: {len(cases)} matrices, rank 4 at every listed prime; Lemma 25 equations confirmed")


# ---------------------------------------------------------------- S3 cubic terms
def lam_coeffs(z, y, deg):
    vals = [ryser([[z[i][j] + l * y[i][j] for j in range(len(z))] for i in range(len(z))]) for l in range(deg + 1)]
    # Newton/Lagrange interpolation with Fractions
    n = deg + 1
    coeffs = [Fraction(0)] * n
    for i in range(n):
        num = [Fraction(1)]
        den = Fraction(1)
        for j in range(n):
            if j != i:
                num = [Fraction(0)] + num
                for k in range(len(num) - 1):
                    num[k] -= j * num[k + 1]
                den *= (i - j)
        for k in range(n):
            coeffs[k] += vals[i] * num[k] / den
    return coeffs


def S3():
    rnd = random.Random(20261221)
    tests = 0
    PZ = [[1 if (i < 3 and (j == i or j == 3)) else 0 for j in range(5)] for i in range(5)]
    for _ in range(6):
        x = [rnd.randint(-3, 3) for _ in range(9)]
        y = [[0] * 5 for _ in range(5)]
        y[0][4], y[1][4], y[2][4] = x[2], x[5], x[8]
        y[3][:4] = [x[0], x[3], x[6], -(x[0] + x[3] + x[6])]
        y[4][:4] = [x[1], x[4], x[7], -(x[1] + x[4] + x[7])]
        c = lam_coeffs(PZ, y, 5)
        D3 = x[0] * x[1] * x[2] + x[3] * x[4] * x[5] + x[6] * x[7] * x[8]
        assert c == [0, 0, 0, -2 * D3, 0, 0], c
        tests += 1
    Mt = [[[-6, -2, -4], [-2, -6, -4], [-4, -4, -6]], [[-6, -4, -4], [-4, -6, -2], [-4, -2, -6]],
          [[-6, -4, -2], [-4, -6, -4], [-2, -4, -6]]]
    B = [[2, 0, 0, -3], [0, 2, 0, -3], [0, 0, 2, -3]]
    Z34 = [[1, 1, 0, 1], [0, 1, 1, 1], [1, 0, 1, 1]]
    for n in (5, 6):
        for _ in range(4):
            u, v, w = ([rnd.randint(-2, 2) for _ in range(3)] for _ in range(3))
            z = [[0] * n for _ in range(n)]
            for i in range(3):
                z[i][:4] = Z34[i]
            if n == 6:
                z[3][4] = 1
            y = [[0] * n for _ in range(n)]
            for i in range(3):
                y[i][n - 1] = u[i]
            for j in range(4):
                y[n - 2][j] = sum(B[a][j] * v[a] for a in range(3))
                y[n - 1][j] = sum(B[a][j] * w[a] for a in range(3))
            c = lam_coeffs(z, y, 3)
            exp = 2 * sum(u[i] * sum(v[a] * Mt[i][a][b] * w[b] for a in range(3) for b in range(3)) for i in range(3))
            assert c[0] == c[1] == c[2] == 0 and c[3] == exp, (n, c, exp)
            tests += 1
    S = {(0, j) for j in range(4)} | {(1, j) for j in range(4)} | {(2, 0), (3, 0)}
    z = [[1 if (i, j) in S else 0 for j in range(5)] for i in range(5)]
    y = [[0] * 5, [0] * 5, [0, -1, 0, 0, 1], [0, 1, 0, 0, -1], [0, 1, -1, 0, 0]]
    assert lam_coeffs(z, y, 5) == [0, 0, 0, -4, 0, 0]
    tests += 1
    print(f"S3 cubic terms by interpolation of Ryser permanents: {tests} cases (Lemmas 23, 24, 25)")


# ---------------------------------------------------------------- S4-S6 certificates of Lemma 19
def b_coeffs(Z, p):
    m = len(Z[0])
    b = {}
    for I in itertools.combinations(range(m), 3):
        keep = [j for j in range(m) if j not in I]
        b[I] = ryser([[r[j] for j in keep] for r in Z]) % p
    return b


def Mw_num(b, m, w, p):
    M = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(i + 1, m):
            v = sum(b[tuple(sorted((i, j, l)))] * w[l] for l in range(m) if l not in (i, j)) % p
            M[i][j] = M[j][i] = v
    return M


def T(m, k):
    from math import comb
    return comb(m + k - 1, k) - comb(2 * k - 1, k) + 1


def eval_rank(b, m, k, p, seed, nmin, npts):
    rnd = random.Random(seed)
    subs = list(itertools.combinations(range(m), k))
    minors = [(rnd.choice(subs), rnd.choice(subs)) for _ in range(nmin)]
    pts = [[rnd.randrange(p) for _ in range(m)] for _ in range(npts)]
    rows = []
    for w in pts:
        M = Mw_num(b, m, w, p)
        rows.append([det_mod([[M[r][c] for c in C] for r in R], p) for R, C in minors])
    return rank_mod(rows, p)


CERTS = [
    ("Z_{4,7}", 3, C35.Z47_F3, {5: C35.V47_F3_K5}, C35.UV47_F3),
    ("Z_{4,7}", 5, C35.Z47_F5, {5: C35.V47_F5_K5}, C35.UV47_F5),
    ("Z_{5,8}", 3, C35.Z58_F3, {6: C35.V58_F3_K6, 5: C35.V58_F3_K5}, C35.UV58_F3),
    ("Z_{5,8}", 5, C35.Z58_F5, {6: C35.V58_F5_K6, 5: C35.V58_F5_K5}, C35.UV58_F5),
]


assert [(c[0], c[1]) for c in CERTS] == [("Z_{4,7}", 3), ("Z_{4,7}", 5), ("Z_{5,8}", 3), ("Z_{5,8}", 5)]


def S4():
    out = []
    for name, p, Z, _V, _uv in CERTS:
        m = len(Z[0])
        b = b_coeffs(Z, p)
        for k in (3, 4):
            need = T(m, k)
            r = eval_rank(b, m, k, p, seed=1000 * m + 10 * p + k, nmin=need + 120, npts=need + 120)
            assert r >= need, (name, p, k, r, need)
            out.append(f"{name}/F{p} k={k}: {r}>={need}")
    print("S4 evaluation ranks at fresh points and minors: " + "; ".join(out))


def m2_unit(b, m, p, k, V):
    dW = len(V[0])
    assert len(V) == m and dW == m + 1 - k and all(len(r) == dW for r in V), (m, k, dW)
    for lead in range(dW - 1):
        rem = [f"v{a}" for a in range(lead + 1, dW)]
        coord = {lead: "1"}
        coord.update({a: f"v{a}" for a in range(lead + 1, dW)})

        def wl(l):
            terms = [f"({V[l][a]})*{coord[a]}" for a in coord if V[l][a] % p]
            return "(" + ("+".join(terms) if terms else "0") + ")"
        ent = []
        for i in range(m):
            for j in range(m):
                if i == j:
                    ent.append("0")
                else:
                    ent.append("+".join(f"{b[tuple(sorted((i, j, l)))]}*{wl(l)}" for l in range(m) if l not in (i, j)) or "0")
        rows = ",".join("{" + ",".join(ent[i * m:(i + 1) * m]) + "}" for i in range(m))
        ring = f"R=ZZ/{p}[{','.join(rem)}]" if rem else f"R=ZZ/{p}[x]"
        script = f"{ring}; M=matrix(R,{{{rows}}}); I=minors({k},M); print(if 1_R % (gb I) == 0 then \"UNIT\" else \"NOT\"); exit 0\n"
        out = subprocess.run([M2, "--script", "/dev/stdin"], input=script, capture_output=True, text=True, timeout=300)
        assert out.returncode == 0 and out.stdout.strip().splitlines()[-1] == "UNIT", (m, p, k, lead, out.stdout[-300:], out.stderr[-300:])
    w = [V[l][dW - 1] for l in range(m)]
    assert rank_mod(Mw_num(b, m, w, p), p) >= k


def S5():
    n = 0
    for name, p, Z, Vs, _uv in CERTS:
        m = len(Z[0])
        b = b_coeffs(Z, p)
        for k, V in Vs.items():
            m2_unit(b, m, p, k, V)
            n += len(V[0]) - 1
    assert n == 14 and [sorted(c[3]) for c in CERTS] == [[5], [5], [5, 6], [5, 6]], n
    print(f"S5 unit ideals recomputed in Macaulay2 on {n} charts (Lemma 19 (iii))")


def pmul(a, b, p):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return r


def ptrim(a):
    while len(a) > 1 and a[-1] == 0:
        a = a[:-1]
    return a


def pmod(a, b, p):
    a = ptrim(a[:])
    b = ptrim(b)
    inv = pow(b[-1], p - 2, p)
    while len(a) >= len(b) and any(a):
        f = a[-1] * inv % p
        s = len(a) - len(b)
        for i, y in enumerate(b):
            a[s + i] = (a[s + i] - f * y) % p
        a = ptrim(a)
        if len(a) < len(b):
            break
    return a


def pgcd_deg(a, b, p):
    a, b = ptrim(a), ptrim(b)
    while any(b):
        a, b = b, pmod(a, b, p)
    return len(ptrim(a)) - 1


def det_line(Mlin, p):
    m = len(Mlin)
    g = [0]
    for perm in itertools.permutations(range(m)):
        if any(perm[i] == i for i in range(m)):
            continue  # zero diagonal
        sgn = 1
        seen = [False] * m
        for i in range(m):
            if not seen[i]:
                L, j = 0, i
                while not seen[j]:
                    seen[j] = True
                    j = perm[j]
                    L += 1
                if L % 2 == 0:
                    sgn = -sgn
        prod = [1]
        for i in range(m):
            prod = pmul(prod, Mlin[i][perm[i]], p)
        g = [(x + sgn * y) % p for x, y in itertools.zip_longest(g, prod, fillvalue=0)]
    return ptrim(g)


def line_ok(b, m, p, u, v):
    Mu, Mv = Mw_num(b, m, u, p), Mw_num(b, m, v, p)
    Ml = [[[Mu[i][j], Mv[i][j]] for j in range(m)] for i in range(m)]
    g = det_line(Ml, p)
    dg = ptrim([(i * c) % p for i, c in enumerate(g)][1:] or [0])
    return len(g) - 1 == m and pgcd_deg(g, dg, p) == 0


def S6():
    for name, p, Z, _V, (u, v) in CERTS:
        m = len(Z[0])
        assert line_ok(b_coeffs(Z, p), m, p, u, v), (name, p)
    print(f"S6 lines det M(u+tv) by Leibniz over F_p[t]: degree m and squarefree for all {len(CERTS)} certificates")


# ---------------------------------------------------------------- S7 sampled case statements
def has_matching(rows, cols, S, size):
    match = {}

    def aug(r, seen):
        for c in cols:
            if (r, c) in S and c not in seen:
                seen.add(c)
                if c not in match or aug(match[c], seen):
                    match[c] = r
                    return True
        return False
    return sum(1 for r in rows if aug(r, set())) >= size


def contains_Pn(S, n):
    rows = sorted({r for r, _ in S})
    for r0 in rows:
        cells = [c for (r, c) in S if r == r0]
        for Tt in itertools.combinations(cells, 3):
            others = [r for r in rows if r != r0]
            cols = [c for c in range(n) if c not in Tt]
            if has_matching(others, cols, S, n - 3):
                return True
    return False


def S7():
    rnd = random.Random(7)
    full7 = [(r, c) for r in range(5) for c in range(7)]
    k7 = 0
    while k7 < 1500:
        miss = set(rnd.sample(full7, 5))
        S = set(full7) - miss
        if any(all((r, c) not in S for r in range(5)) for c in range(7)):
            continue
        assert contains_Pn(S, 7), sorted(miss)
        k7 += 1
    full8 = [(r, c) for r in range(6) for c in range(8)]
    k8 = 0
    for t in range(0, 6):
        for _ in range(250):
            S = set(full8) - set(rnd.sample(full8, t))
            assert contains_Pn(S, 8)
            k8 += 1
    print(f"S7 sampled case statements: {k7} sets (n=7, s=30, no empty column) contain P_7; {k8} sets (n=8, 43<=s<=48) contain P_8")


# ---------------------------------------------------------------- S8 boundary cases
def S8():
    for m, p in ((5, 3), (6, 2), (7, 5), (8, 3), (8, 2)):
        if (m - 2) % p == 0:
            w = [1] * m
            Mw = [[0 if i == j else (sum(w) - w[i] - w[j]) % p for j in range(m)] for i in range(m)]
            assert all(x == 0 for r in Mw for x in r), (m, p)
    from math import factorial
    for m, p in ((6, 3), (7, 3), (8, 3), (8, 5)):
        assert factorial(m - 3) % p == 0
    for m, p in ((4, 3), (5, 5), (6, 5), (7, 7), (8, 7)):
        assert factorial(m - 3) % p and (m - 2) % p
    # characteristic 2: perm = det, so no lower bound beyond det is possible (sanity)
    rnd = random.Random(2)
    for _ in range(20):
        A = [[rnd.randrange(2) for _ in range(5)] for _ in range(5)]
        assert ryser(A) % 2 == bareiss(A) % 2
    print("S8 boundary cases: blocks of ones degenerate exactly at the excluded characteristics; perm = det mod 2")


# ---------------------------------------------------------------- S9 mutations
def S9():
    global MUT
    py = sys.executable
    for name, expect in (("small_n567.py", "failed power-of-2 check"), ("blocks_67.py", "MUTANTS KILLED: 4/4"),
                         ("certs_char35.py", "MUTANTS KILLED: 9/9")):
        r = subprocess.run([py, "-B", name, "--mutate"], cwd=HERE, capture_output=True, text=True)
        assert r.returncode != 0 and expect in (r.stdout + r.stderr), (name, r.returncode, (r.stdout + r.stderr)[-500:])
        MUT += {"small_n567.py": 1, "blocks_67.py": 4, "certs_char35.py": 9}[name]
    # witnesses: for each witness, the first entry (in row-major order) whose change to
    # 3 makes |det| not a power of 2 (or zero), searching the rows other than i, i'; every witness must
    # have such an entry
    rejected = 0
    tried = 0
    for name, n, z, ii, J in witnesses():
        hit = False
        for i in [r for r in range(n) if r not in (ii[0] - 1, ii[1] - 1)]:
            for j in range(n):
                z2 = [r[:] for r in z]
                z2[i][j] = 3
                tried += 1
                d = witness_minor(z2, ii, J)
                if not (d != 0 and pow2(d)):
                    hit = True
                    break
            if hit:
                break
        assert hit, name
        rejected += 1
    print(f"S9 witness entry changes tried: {tried}, rejected changes kept: {rejected}")
    MUT += rejected
    # lines: v = u gives degree < m
    for name, p, Z, _V, (u, v) in CERTS:
        assert not line_ok(b_coeffs(Z, p), len(Z[0]), p, u, u)
        MUT += 1
    # certificate entry flip: Z_{4,7} over F_3 with Z[1][0] increased by 1 loses the k = 3 evaluation rank or the line
    Zm = [r[:] for r in C35.Z47_F3]
    Zm[1][0] = (Zm[1][0] + 1) % 3
    bm = b_coeffs(Zm, 3)
    bad = (not line_ok(bm, 7, 3, *C35.UV47_F3)) or eval_rank(bm, 7, 3, 3, 1, 200, 200) < T(7, 3) or \
          rank_mod([[bm[tuple(sorted((i, j, l)))] if l not in (i, j) else 0 for l in range(7)]
                    for i in range(7) for j in range(i + 1, 7)], 3) < 7
    assert bad
    MUT += 1
    # case table: lower every witness size k by 2 or every c0 by 1; some inequality must fail
    for delta_k, delta_c in ((2, 0), (0, 1)):
        saved = {n: {s: list(a) for s, a in t.items()} for n, t in CHK.CASES.items()}
        for t in CHK.CASES.values():
            for s in t:
                t[s] = [(kd, (v - delta_k if kd == "H" else v - delta_c), nm) for kd, v, nm in t[s]]
        try:
            CHK.check_cases()
            failed = False
        except AssertionError:
            failed = True
        CHK.CASES.clear()
        CHK.CASES.update(saved)
        assert failed, (delta_k, delta_c)
        MUT += 1
    # case table: empty argument list at (8, 40) must be rejected
    saved = CHK.CASES[8][40]
    CHK.CASES[8][40] = []
    try:
        CHK.check_cases()
        failed = False
    except AssertionError:
        failed = True
    CHK.CASES[8][40] = saved
    assert failed
    MUT += 1
    CHK.check_cases()
    # Lemma 27: a one-point evaluation "certificate" must be rejected by blocks_67.eval_cert_det
    import blocks_67 as B67
    mins, pts = B67.C2_CERTS[0]
    try:
        B67.eval_cert_det([[[0] * 5 for _ in range(5)] for _ in range(5)], mins, pts[:1], k=2)
        failed = False
    except AssertionError:
        failed = True
    assert failed
    MUT += 1
    # swapping two labels of equal value (W_6 and Q_5 at n = 6) must fail check.py's tamper check
    saved = (CHK.CASES[6][22], CHK.CASES[6][23])
    CHK.CASES[6][22], CHK.CASES[6][23] = [("H", 8, "Q_5")], [("H", 8, "W_6")]
    import hashlib
    import json
    h = hashlib.sha256(json.dumps(CHK.CASES, sort_keys=True).encode()).hexdigest()
    CHK.CASES[6][22], CHK.CASES[6][23] = saved
    assert h != "ff01c3e94909dd948994e441d7c98082402fbc7d6444cf685d5faa2f54f73f25"
    MUT += 1
    assert MUT == 14 + len(witnesses()) + len(CERTS) + 1 + 2 + 2 + 1, MUT
    print(f"S9 mutations rejected: {MUT}")


# ---------------------------------------------------------------- S10 Hessian at the identity (remark after Theorem 1)
def S10():
    out = []
    for n in (5, 6, 7, 8):
        I = [[int(i == j) for j in range(n)] for i in range(n)]
        cells, H = full_hessian(I)
        for a, row in zip(cells, H):
            for b, v in zip(cells, row):
                exp = 1 if (a != b and ((a[0] == a[1] and b[0] == b[1]) or (a == (b[1], b[0])))) else 0
                assert v == exp, (n, a, b, v)
        bounds = []
        for p in (3, 5, 7, 11, 13):
            rk = rank_mod(H, p)
            assert rk == (n * n - 1 if (n - 1) % p == 0 else n * n), (n, p, rk)
            bounds.append(1 + -(-rk // 2))
        out.append(f"n={n}: min bound {min(bounds)}")
    print("S10 Hessian of perm_n at the identity: J-I plus exchange blocks, rank n^2 or n^2-1; " + "; ".join(out))


def main():
    import hashlib
    import json
    hc = hashlib.sha256(json.dumps(CHK.CASES, sort_keys=True).encode()).hexdigest()
    assert hc == "ff01c3e94909dd948994e441d7c98082402fbc7d6444cf685d5faa2f54f73f25", hc
    S1()
    S2()
    S3()
    S4()
    S5()
    S6()
    S7()
    S8()
    S9()
    S10()
    print(f"stress.py: all assertions held: witnesses, kernels, cubic terms, certificates (eval, Macaulay2, lines), samples, boundary cases, {MUT} mutations rejected")


if __name__ == "__main__":
    main()
