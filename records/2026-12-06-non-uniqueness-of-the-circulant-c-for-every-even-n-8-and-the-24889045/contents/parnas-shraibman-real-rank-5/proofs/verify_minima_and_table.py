#!/usr/bin/env python3
"""Exact zero-float verification of Proposition 14 (min i and min R_bool) and Master Table bounds (d=1..12)."""

import math
from fractions import Fraction


def det_exact(M):
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    sign = 1
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            sign = -sign
        for r in range(i + 1, n):
            if A[r][i] != 0:
                f = A[r][i] / A[i][i]
                for c in range(i, n):
                    A[r][c] -= f * A[i][c]
    prod = Fraction(sign)
    for i in range(n):
        prod *= A[i][i]
    return prod


def max_iso(M):
    n, m = len(M), len(M[0])
    ones = [(i, j) for i in range(n) for j in range(m) if M[i][j] == 1]
    adj = [0] * len(ones)
    for a, (i1, j1) in enumerate(ones):
        for b in range(a + 1, len(ones)):
            i2, j2 = ones[b]
            if i1 != i2 and j1 != j2 and (M[i1][j2] == 0 or M[i2][j1] == 0):
                adj[a] |= (1 << b)
                adj[b] |= (1 << a)
    best = 0

    def dfs(cand, sz):
        nonlocal best
        if sz + bin(cand).count("1") <= best:
            return
        if cand == 0:
            if sz > best:
                best = sz
            return
        lsb = cand & -cand
        v = lsb.bit_length() - 1
        dfs(cand & adj[v], sz + 1)
        dfs(cand ^ lsb, sz)

    dfs((1 << len(ones)) - 1, 0)
    return best


def main():
    # 1. Verify k_max(d) upper bounds from (k+1)^2 <= k_d = d*2^d + 2d for d = 1..12
    expected_ubs = {
        1: 1, 2: 2, 3: 4, 4: 7, 5: 12, 6: 18,
        7: 29, 8: 44, 9: 67, 10: 100, 11: 149, 12: 220,
    }
    for d, ub in expected_ubs.items():
        kd = d * (1 << d) + 2 * d
        got = math.isqrt(kd) - 1
        assert got == ub, f"d={d}: got {got}, expected {ub}"
    print("[OK] Verified Kupavskii-Tsarev k_max(d) upper bounds for d=1..12 (including k_max(2)=2, k_max(12)<=220)")

    # 2. Verify O_{k,d} witnesses for min R_bool(M) = ceil(log_2(d+1)) for d = 1..15
    for d in range(1, 16):
        k = d.bit_length()  # exact ceil(log_2(d+1)) for integer d >= 1
        assert (1 << (k - 1)) <= d <= (1 << k) - 1
        O = [[1 if (s & t) else 0 for t in range(1, d + 1)] for s in range(1, d + 1)]
        # Verify down-set factorization D_tilde = Z * Lambda * Z^T on {0..d}
        N = d + 1
        Z = [[1 if (u & s) == u else 0 for u in range(N)] for s in range(N)]
        lam = [(-1) ** bin(u).count("1") for u in range(N)]
        for s in range(N):
            for t in range(N):
                lhs = 1 if (s & t) == 0 else 0
                rhs = sum(Z[s][u] * lam[u] * Z[t][u] for u in range(N))
                assert lhs == rhs
        # Verify exact determinant |det(O_{k,d})| == 1 (hence R_real == d and basic)
        det = det_exact(O)
        assert abs(det) == 1, f"d={d}: det={det}"
        # Verify exact Boolean factorization O = A v A^T of width k
        A = [[(s >> b) & 1 for b in range(k)] for s in range(1, d + 1)]
        for i in range(d):
            for j in range(d):
                val = 1 if any(A[i][b] and A[j][b] for b in range(k)) else 0
                assert val == O[i][j]
        # Basic check: no zero row/col, all rows/cols distinct
        assert all(any(row) for row in O)
        assert len({tuple(row) for row in O}) == d
        assert len({tuple(O[i][j] for i in range(d)) for j in range(d)}) == d
    print("[OK] Verified O_{k,d} (d=1..15): |det|=1, R_real=d, R_bool=ceil(log_2(d+1)), down-set Z*Lambda*Z^T")

    # 3. Verify J_d - I_d witnesses for min i(M) = 3 (d = 3..12)
    for d in range(3, 13):
        M = [[0 if i == j else 1 for j in range(d)] for i in range(d)]
        det = det_exact(M)
        expected_det = ((-1) ** (d - 1)) * (d - 1)
        assert det == expected_det and det != 0
        # Explicit 3-cycle isolation set {(0,1), (1,2), (2,0)}
        cyc = [(0, 1), (1, 2), (2, 0)]
        for r, c in cyc:
            assert M[r][c] == 1
        for a in range(3):
            for b in range(a + 1, 3):
                r1, c1 = cyc[a]
                r2, c2 = cyc[b]
                assert r1 != r2 and c1 != c2
                assert M[r1][c2] == 0 or M[r2][c1] == 0
        if d <= 8:
            assert max_iso(M) == 3
    print("[OK] Verified J_d - I_d (d=3..12): det=(-1)^(d-1)*(d-1) != 0, 3-cycle iso set, exact max_iso=3 for d<=8")
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
