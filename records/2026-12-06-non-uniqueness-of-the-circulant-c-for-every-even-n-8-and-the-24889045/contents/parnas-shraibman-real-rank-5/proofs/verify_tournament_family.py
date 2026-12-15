#!/usr/bin/env python3
"""Exact rational verification of the tournament family M(T) refuting C_{2k} uniqueness for all k >= 4."""
from fractions import Fraction
import sys

def exact_rank(M):
    n = len(M)
    m = len(M[0])
    A = [[Fraction(x) for x in row] for row in M]
    r = 0
    for c in range(m):
        piv = None
        for i in range(r, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(m)]
        r += 1
    return r

def build_M(T):
    k = len(T)
    n = 2 * k
    M = [[0] * n for _ in range(n)]
    for i in range(k):
        for j in range(k):
            a = 1 if (i == j or T[i][j] == 1) else 0
            b = T[j][i]
            M[i][j] = a
            M[i][j + k] = b
            M[i + k][j] = b
            M[i + k][j + k] = a
    return M

def check_diag_isolation(M):
    n = len(M)
    for i in range(n):
        assert M[i][i] == 1, f"Diagonal entry ({i},{i}) is not 1"
    for i in range(n):
        for j in range(i + 1, n):
            assert not (M[i][j] == 1 and M[j][i] == 1), f"2x2 all-ones on ({i},{j})"
    return True

def row_inner_product_hist(M):
    n = len(M)
    hist = {}
    for i in range(n):
        for j in range(i + 1, n):
            ip = sum(M[i][c] * M[j][c] for c in range(n))
            hist[ip] = hist.get(ip, 0) + 1
    return dict(sorted(hist.items()))

def col_inner_product_hist(M):
    n = len(M)
    Mt = [[M[r][c] for r in range(n)] for c in range(n)]
    return row_inner_product_hist(Mt)

def transitive_T(k):
    return [[1 if i < j else 0 for j in range(k)] for i in range(k)]

def flipped_T(k):
    T = transitive_T(k)
    # Flip arc (1, 3) in 0-indexed (which is (2, 4) in 1-indexed)
    T[1][3] = 0
    T[3][1] = 1
    return T

for k in range(3, 11):
    T0 = transitive_T(k)
    M0 = build_M(T0)
    r0 = exact_rank(M0)
    assert r0 == k + 1
    assert check_diag_isolation(M0)
    h0 = row_inner_product_hist(M0)
    hc0 = col_inner_product_hist(M0)
    assert h0 == hc0

    if k >= 4:
        T1 = flipped_T(k)
        M1 = build_M(T1)
        r1 = exact_rank(M1)
        assert r1 == k + 1
        assert check_diag_isolation(M1)
        h1 = row_inner_product_hist(M1)
        hc1 = col_inner_product_hist(M1)
        assert h1 == hc1
        expected_km1 = 0 if k == 4 else 2 * k - 8
        assert h0.get(k - 1, 0) == 2 * k, f"C_{2*k} k-1 count mismatch"
        assert h1.get(k - 1, 0) == expected_km1, f"M(T*_{k}) k-1 count mismatch: got {h1.get(k-1,0)} vs {expected_km1}"
        assert h1 != h0
        print(f"k={k} (n={2*k}): R_real={r1}, i=R_bool=R_bin={2*k} | C_{2*k} pairs(ip={k-1})={h0.get(k-1,0)} | M(T*_{k}) pairs(ip={k-1})={h1.get(k-1,0)} | row_hist={h1}")
    else:
        print(f"k={k} (n={2*k}): C_{2*k} R_real={r0}, row_hist={h0}")

print("\nALL ASSERTIONS PASSED.")
