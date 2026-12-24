#!/usr/bin/env python3
"""
Main exact verifier for the paper
  "Over every field, the 6 x 6 and 9 x 9 swap tensors have border crossing rank
   at most 12 and 24 (computer-assisted)".

Checks in exact integer (Z, F_2) and rational (Q, Z[1/2]) arithmetic:
  - Theorem 1: the degree-1 (6, 6) border splitting of SWAP_6 over Z[eps] and F_2[eps]
    (all 1,296 entries at orders 1 and eps; all factor entries in {-1, 0, 1}).
  - Theorem 2 and Corollaries 2.1-2.3:
      * 2(a): the exact-to-border direct sum on three instances: (p, q) = (2, 2) and (2, 3)
              with r_1 = r_2 = 1 (giving N = 4, 5), and the asymmetric non-commuting case
              (p, q, r_1, r_2) = (2, 3, 2, 3) over Q[eps] (giving N = 5);
      * 2.1:  the degree-1 (8, 16) border splitting of SWAP_9 over Z[eps] and F_2[eps];
      * 2.2:  the so(2m) family ((2m choose 2), 2m+1) for m = 1, 2, 3, 4 over Z[eps] and F_2[eps];
      * 2.3:  the degree-5 (3, 11) border splitting of SWAP_6 over Z[1/2][t].
  - Theorem 3:
      * 3(a): the integer recursion D(n, m; r) and all 40 cells of Table 3 (r = 1..4, N = 3..12);
      * 3(b): the elementary two-phase schedule and the bound ceil((N^2 - 2r^2 + r)/(2r + 1))
              for 1 <= r <= 25, 1 <= N <= 120; the rank-drop schedule for 2 <= r <= 50,
              1 <= N <= 80, and the constant comparisons (4r - 3)/(2(4r^2 - 2r - 1)) > 1/(2r + 1)
              (r >= 2) and > 4/(r+2)^2 (r >= 4, checked for r <= 50);
      * 3(c): the Euler coefficients c_{r, 3r-4}^{(r-1)} != 0 for all odd 3 <= r <= 31.
  - Theorem 4 and Lemmas 4.1-4.2:
      * the 21 Borel-fixed pairs at (n, r, s) = (5, 3, 5): exact dimensions of W_0 and W_0 + H,
        the four saturated pairs, and which of them satisfy the hypotheses of Theorem 4(a);
      * exact ranks of coordinate incidence spaces giving d = n(r + s) for (5, 3, 5) and for
        (n, n - 2, n), n = 5..9;
      * for the family x_{(2,1^{n-4}),(2,1^{n-2})} at n = 5, 7, 9 (odd n; the even case
        n = 6, 8 is checked by stress.py): saturation, the syzygy vanishing on Sigma_0 and on
        block 0, and all 3 x 3 minors of blocks 1..n-1 equal to zero, at a rational point.

It does not check the general arguments of Theorems 2, 3 and 4 (those are proved in the
paper). No floating-point arithmetic. Refuses to run under python -O.

  python3 check.py            main run
  python3 check.py --base     solved base cases (N = 2, 3; r = 1 values; an N = 4 Euler value)
  python3 check.py --mutate   five corrupted inputs; exits 0 only if every one is rejected
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import argparse
import math
import sys
from fractions import Fraction

F = Fraction


# =============================================================================
# Exact integer / rational linear algebra & polynomial helpers (strictly no float)
# =============================================================================

def mat_mul_int(A, B):
    m, k, n = len(A), len(A[0]), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def mat_transpose(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def kron_int(A, B):
    ma, na = len(A), len(A[0])
    mb, nb = len(B), len(B[0])
    out = [[0] * (na * nb) for _ in range(ma * mb)]
    for i in range(ma):
        for j in range(na):
            a = A[i][j]
            if a == 0:
                continue
            for p in range(mb):
                for q in range(nb):
                    b = B[p][q]
                    if b != 0:
                        out[i * mb + p][j * nb + q] = a * b
    return out


def check_entries_in(mat, allowed):
    for row in mat:
        for v in row:
            assert v in allowed, f"Entry {v} not in allowed set {allowed}"


def verify_deg1_border_identity_int(N, A0_list, A1_list, B0_list, B1_list, U0_list, U1_list, V0_list, V1_list,
                                    check_mod2=True, check_unit_entries=True):
    """
    Verify:
      sum_k (A0_k + eps A1_k) (x) (B0_k + eps B1_k)
      + sum_h (U0_h + eps U1_h)(V0_h + eps V1_h)^T
      == eps * SWAP_N  (mod eps^2)
    over Z[eps], and optionally over F_2[eps].
    """
    r = len(A0_list)
    c = len(U0_list)
    assert len(A1_list) == r and len(B0_list) == r and len(B1_list) == r
    assert len(U1_list) == c and len(V0_list) == c and len(V1_list) == c

    if check_unit_entries:
        unit = {-1, 0, 1}
        for k in range(r):
            check_entries_in(A0_list[k], unit)
            check_entries_in(A1_list[k], unit)
            check_entries_in(B0_list[k], unit)
            check_entries_in(B1_list[k], unit)
        for h in range(c):
            for v in (U0_list[h], U1_list[h], V0_list[h], V1_list[h]):
                for x in v:
                    assert x in unit, f"Vector entry {x} not in {{-1,0,1}}"

    N2 = N * N
    M0 = [[0] * N2 for _ in range(N2)]
    M1 = [[0] * N2 for _ in range(N2)]

    # Kronecker sum
    for k in range(r):
        A0, A1, B0, B1 = A0_list[k], A1_list[k], B0_list[k], B1_list[k]
        for i in range(N):
            for j in range(N):
                a0, a1 = A0[i][j], A1[i][j]
                if a0 == 0 and a1 == 0:
                    continue
                for p in range(N):
                    row = i * N + p
                    for q in range(N):
                        b0, b1 = B0[p][q], B1[p][q]
                        if b0 == 0 and b1 == 0:
                            continue
                        col = j * N + q
                        if a0 and b0:
                            M0[row][col] += a0 * b0
                        if a0 and b1:
                            M1[row][col] += a0 * b1
                        if a1 and b0:
                            M1[row][col] += a1 * b0

    # Ordinary rank-1 sum
    for h in range(c):
        u0, u1, v0, v1 = U0_list[h], U1_list[h], V0_list[h], V1_list[h]
        for row in range(N2):
            ur0, ur1 = u0[row], u1[row]
            if ur0 == 0 and ur1 == 0:
                continue
            for col in range(N2):
                vc0, vc1 = v0[col], v1[col]
                if ur0 and vc0:
                    M0[row][col] += ur0 * vc0
                if ur0 and vc1:
                    M1[row][col] += ur0 * vc1
                if ur1 and vc0:
                    M1[row][col] += ur1 * vc0

    # Check exact equality against 0 + eps * SWAP_N
    for i in range(N):
        for p in range(N):
            row = i * N + p
            for j in range(N):
                for q in range(N):
                    col = j * N + q
                    want0 = 0
                    want1 = 1 if (i == q and p == j) else 0
                    assert M0[row][col] == want0, f"eps^0 fail at ({i},{p}),({j},{q}): {M0[row][col]} != {want0}"
                    assert M1[row][col] == want1, f"eps^1 fail at ({i},{p}),({j},{q}): {M1[row][col]} != {want1}"
                    if check_mod2:
                        assert (M0[row][col] & 1) == (want0 & 1)
                        assert (M1[row][col] & 1) == (want1 & 1)


def block_diag_int(A, B):
    ma, na = len(A), len(A[0])
    mb, nb = len(B), len(B[0])
    out = [[0] * (na + nb) for _ in range(ma + mb)]
    for i in range(ma):
        for j in range(na):
            out[i][j] = A[i][j]
    for i in range(mb):
        for j in range(nb):
            out[ma + i][na + j] = B[i][j]
    return out


def zero_mat(m, n):
    return [[0] * n for _ in range(m)]


# =============================================================================
# THEOREM 1: Characteristic-free degree-1 (6, 6) border splitting of SWAP_6
# =============================================================================

def build_theorem_1_factors(mutate=False):
    J2 = [[0, 1], [-1, 0]]
    # Standard basis N_k of gl_2 and symplectic adjugate tilde(N_k) = J2 N_k^T J2
    Ns = [
        [[1, 0], [0, 0]],
        [[0, 1], [0, 0]],
        [[0, 0], [1, 0]],
        [[0, 0], [0, 1]],
    ]
    A0_list, A1_list, B0_list, B1_list = [], [], [], []

    # Four constant channels (k = 0.3), on U = indices 0.3 and W = indices 4.5:
    #   A_k(eps) = eps * diag(J2 (x) tilde(N_k), N_k),  B_k(eps) = diag((J2 (x) tilde(N_k))^T, N_k^T).
    for k in range(4):
        Nk = Ns[k]
        Nkt = mat_transpose(Nk)
        tilde_Nk = mat_mul_int(mat_mul_int(J2, Nkt), J2)
        T4 = kron_int(J2, tilde_Nk)
        T4t = mat_transpose(T4)
        # A_k(eps) = eps * diag(T4, Nk), B_k(eps) = diag(T4^T, Nk^T)
        A0_list.append(zero_mat(6, 6))
        A1_list.append(block_diag_int(T4, Nk))
        B0_list.append(block_diag_int(T4t, Nkt))
        B1_list.append(zero_mat(6, 6))

    # 2 diverging channels (a = 0, 1):
    # P_0 = [[1,0],[0,1],[0,0],[0,0]] (4x2), P_1 = [[0,0],[0,0],[1,0],[0,1]] (4x2)
    Ps = [
        [[1, 0], [0, 1], [0, 0], [0, 0]],
        [[0, 0], [0, 0], [1, 0], [0, 1]],
    ]
    for a in range(2):
        Pa = Ps[a]
        Pat = mat_transpose(Pa)
        # A_{4+a}(eps) = B_{4+a}(eps) = [[0, P_a], [eps P_a^T, 0]] (U x W block O(1), W x U block O(eps)).
        # Their Kronecker product is P_a (x) P_a on (U x U, W x W) at order 1, eps P_a (x) P_a^T and
        # eps P_a^T (x) P_a on the mixed blocks, and O(eps^2) on (W x W, U x U).
        A0 = zero_mat(6, 6)
        A1 = zero_mat(6, 6)
        B0 = zero_mat(6, 6)
        B1 = zero_mat(6, 6)
        for i in range(4):
            for j in range(2):
                A0[i][4 + j] = Pa[i][j]
                B0[i][4 + j] = Pa[i][j]
                A1[4 + j][i] = Pat[j][i]
                B1[4 + j][i] = Pat[j][i]
        A0_list.append(A0)
        A1_list.append(A1)
        B0_list.append(B0)
        B1_list.append(B1)

    # Ordinary rank-6 remainder U(eps) V(eps)^T = Sector 1 (rank 4) + Sector 2 (rank 2):
    U0_list, U1_list, V0_list, V1_list = [], [], [], []

    # Sector 1 (four terms, indexed by (r, s) in {0,1}^2), Section 3.1 step 2 of the paper:
    #   order 1:   cancels -(P_0 (x) P_0 + P_1 (x) P_1) on (U x U, W x W);
    #   order eps: supplies omega_2 omega_2^T (x) SWAP_2 = SWAP_4 - (J2 (x) J2^T) (x) SWAP_2 on (U x U, U x U).
    for r in range(2):
        for s in range(2):
            u0 = [0] * 36
            u1 = [0] * 36
            v0 = [0] * 36
            v1 = [0] * 36
            # U x U rows: (0+r, 0+s) and (2+r, 2+s)
            u0[r * 6 + s] = 1
            u0[(2 + r) * 6 + (2 + s)] = 1
            # W x W col: (4+r, 4+s) with -1
            v0[(4 + r) * 6 + (4 + s)] = -1
            # U x U cols: (0+s, 0+r) and (2+s, 2+r) with +1
            v1[s * 6 + r] = 1
            v1[(2 + s) * 6 + (2 + r)] = 1
            U0_list.append(u0)
            U1_list.append(u1)
            V0_list.append(v0)
            V1_list.append(v1)

    # Sector 2 (two terms, indexed by t in {0, 1}), Section 3.1 step 3 of the paper. At order eps the
    # remainder on (U x W) + (W x U) is [[I_2, J_2], [-J_2, I_2]] (x) psi phi^T with psi(r, w) = J2[r, w],
    # phi(s, w') = J2[s, w']; it factors as [[I_2], [-J_2]] [[I_2, J_2]] (x) psi phi^T since J_2^2 = -I_2.
    # Rows: +J2[r, w] at (2t+r, 4+w) and -J2[b, t] J2[r, w] at (4+w, 2b+r).
    # Columns: J2[s, w'] at (4+w', 2t+s) and J2[t, d] J2[s, w'] at (2d+s, 4+w').
    for t in range(2):
        u0 = [0] * 36
        u1 = [0] * 36
        v0 = [0] * 36
        v1 = [0] * 36
        for r in range(2):
            for w in range(2):
                jrw = J2[r][w]
                if jrw == 0:
                    continue
                # row1: (U x W) row (2t+r, 4+w) -> +jrw
                u1[(2 * t + r) * 6 + (4 + w)] = jrw
                # row2: (W x U) row (4+w, 2b+r) -> -J2[b][t] * jrw
                for b in range(2):
                    if J2[b][t] != 0:
                        u1[(4 + w) * 6 + (2 * b + r)] = -J2[b][t] * jrw
        for s in range(2):
            for wp in range(2):
                jwps = J2[wp][s]
                if jwps == 0:
                    continue
                # col1: (W x U) col (4+wp, 2t+s) -> -jwps
                v0[(4 + wp) * 6 + (2 * t + s)] = -jwps
                # col2: (U x W) col (2d+s, 4+wp) -> +J2[t][d] * J2[s][wp] = -J2[t][d] * jwps
                for d in range(2):
                    if J2[t][d] != 0:
                        v0[(2 * d + s) * 6 + (4 + wp)] = -J2[t][d] * jwps
        U0_list.append(u0)
        U1_list.append(u1)
        V0_list.append(v0)
        V1_list.append(v1)

    if mutate:
        # Negative control: drop the last ordinary term (attempting (6, 5) = 11)
        U0_list.pop()
        U1_list.pop()
        V0_list.pop()
        V1_list.pop()

    return A0_list, A1_list, B0_list, B1_list, U0_list, U1_list, V0_list, V1_list


def verify_theorem_1(mutate=False):
    factors = build_theorem_1_factors(mutate=mutate)
    verify_deg1_border_identity_int(6, *factors, check_mod2=True, check_unit_entries=True)


# =============================================================================
# THEOREM 2: Universal Border Direct-Sum & Lifting + Corollaries 2.1, 2.2, 2.3
# =============================================================================

def exact_q1_border_lift(p, A_list, B_list, E_u_list, E_v_list, S_signs, k0, K_inv):
    """
    Theorem 2(b): Given exact splitting SWAP_p = sum_{k} A_k (x) B_k + sum_h u_h v_h^T over Z,
    and K = sum_{k in S} sigma_k A_k in GL_p(Z) with K_inv in Z^{p x p},
    constructs the degree-1 border splitting of SWAP_{p+1} of type (r, c + p) over Z[eps].
    """
    r = len(A_list)
    c = len(E_u_list)
    N = p + 1

    # First verify K * K_inv == I_p
    K = zero_mat(p, p)
    for k, sig in S_signs.items():
        for i in range(p):
            for j in range(p):
                K[i][j] += sig * A_list[k][i][j]
    prod = mat_mul_int(K, K_inv)
    for i in range(p):
        for j in range(p):
            assert prod[i][j] == (1 if i == j else 0), "K * K_inv != I_p"

    A0_list, A1_list, B0_list, B1_list = [], [], [], []
    for k in range(r):
        A0 = zero_mat(N, N)
        A1 = zero_mat(N, N)
        B0 = zero_mat(N, N)
        B1 = zero_mat(N, N)
        if k in S_signs:
            sig = S_signs[k]
            # a_k(eps) = diag(A_k, sig*eps if k==k0 else 0)
            # b_k(eps) = diag(eps*B_k, sig)
            for i in range(p):
                for j in range(p):
                    A0[i][j] = A_list[k][i][j]
                    B1[i][j] = B_list[k][i][j]
            B0[p][p] = sig
            if k == k0:
                A1[p][p] = sig
        else:
            # a_k(eps) = diag(eps*A_k, 0), b_k(eps) = diag(B_k, 0)
            for i in range(p):
                for j in range(p):
                    A1[i][j] = A_list[k][i][j]
                    B0[i][j] = B_list[k][i][j]
        A0_list.append(A0)
        A1_list.append(A1)
        B0_list.append(B0)
        B1_list.append(B1)

    U0_list, U1_list, V0_list, V1_list = [], [], [], []
    # Lifted exact error eps * E_p on U x U (rank c)
    for h in range(c):
        u0, u1 = [0] * (N * N), [0] * (N * N)
        v0, v1 = [0] * (N * N), [0] * (N * N)
        for i in range(p):
            for j in range(p):
                u1[i * N + j] = E_u_list[h][i * p + j]
                v0[i * N + j] = E_v_list[h][i * p + j]
        U0_list.append(u0)
        U1_list.append(u1)
        V0_list.append(v0)
        V1_list.append(v1)

    # Cross block factorization:
    # [[ -K ], [ eps I_p ]] * [[ I_p, -eps K_inv ]] (rank p)
    # Rows: U x W is (i, p), W x U is (p, i). Cols: U x W is (j, p), W x U is (p, j).
    for m in range(p):
        u0, u1 = [0] * (N * N), [0] * (N * N)
        v0, v1 = [0] * (N * N), [0] * (N * N)
        # Left column m: -K[:, m] on U x W, +eps e_m on W x U
        for i in range(p):
            u0[i * N + p] = -K[i][m]
        u1[p * N + m] = 1
        # Right row m: e_m^T on U x W, -eps K_inv[m, :] on W x U
        v0[m * N + p] = 1
        for j in range(p):
            v1[p * N + j] = -K_inv[m][j]
        U0_list.append(u0)
        U1_list.append(u1)
        V0_list.append(v0)
        V1_list.append(v1)

    return A0_list, A1_list, B0_list, B1_list, U0_list, U1_list, V0_list, V1_list


def verify_corollary_2A():
    """
    Corollary 2.1: Lift Green's regular (8, 8) clique design ([G2], Appendix B)
    via Theorem 2(b) to a degree-1 (8, 16) border splitting of SWAP_9 over Z[eps] and F_2[eps].
    """
    # [G2], Appendix B: 8 signed half-permutations at N = 8, b_k = a_k^T
    specs = [
        [(0, 7, 1), (1, 2, -1), (4, 5, -1), (6, 4, 1)],
        [(2, 1, -1), (3, 0, 1), (5, 3, -1), (7, 6, 1)],
        [(0, 0, 1), (1, 1, 1), (5, 5, -1), (7, 4, 1)],
        [(0, 3, 1), (3, 5, -1), (6, 1, -1), (7, 2, -1)],
        [(0, 6, 1), (3, 4, -1), (4, 1, -1), (5, 2, -1)],
        [(1, 3, -1), (2, 5, -1), (6, 0, -1), (7, 7, 1)],
        [(1, 6, -1), (2, 4, -1), (4, 0, -1), (5, 7, 1)],
        [(2, 2, 1), (3, 7, 1), (4, 3, -1), (6, 6, 1)],
    ]
    A_list = []
    B_list = []
    for sp in specs:
        M = zero_mat(8, 8)
        for i, j, s in sp:
            M[i][j] = s
        A_list.append(M)
        B_list.append(mat_transpose(M))

    # Extract exact rank-8 clique decomposition of E_8 = SWAP_8 - sum_k A_k (x) B_k
    # Since E_8 * SWAP_8 = sum_{c=1}^8 w_c w_c^T with disjoint {-1,0,1} supports, read nonzero rows.
    rem8 = zero_mat(64, 64)
    for i in range(8):
        for j in range(8):
            rem8[i * 8 + j][j * 8 + i] = 1
    for k in range(8):
        Kmat = kron_int(A_list[k], B_list[k])
        for r in range(64):
            for c in range(64):
                rem8[r][c] -= Kmat[r][c]

    # Collect distinct nonzero rows (up to sign) of rem8; assert exact rank-8 decomposition.
    seen = set()
    E_u_list, E_v_list = [], []
    for r in range(64):
        row = rem8[r]
        nz = [idx for idx, val in enumerate(row) if val != 0]
        if not nz:
            continue
        first_sign = row[nz[0]]
        assert first_sign in (-1, 1)
        canon = tuple(v * first_sign for v in row)
        if canon not in seen:
            seen.add(canon)
            # u_c has entry row[nz[0]] at every row matching +/- canon
            u = [0] * 64
            for r2 in range(64):
                if rem8[r2] == list(canon):
                    u[r2] = 1
                elif rem8[r2] == [-x for x in canon]:
                    u[r2] = -1
            E_u_list.append(u)
            E_v_list.append(list(canon))
    assert len(E_u_list) == 8, f"Expected 8 cliques at N=8, got {len(E_u_list)}"
    # Verify exact rem8 == sum_h u_h v_h^T
    for r in range(64):
        for c in range(64):
            s = sum(E_u_list[h][r] * E_v_list[h][c] for h in range(8))
            assert s == rem8[r][c], f"Exact N=8 clique error at ({r},{c})"

    # S = {0, 1}, K = a_0 + a_1 is a signed permutation matrix so K^{-1} = K^T in Z^{8x8}.
    K = [[A_list[0][i][j] + A_list[1][i][j] for j in range(8)] for i in range(8)]
    K_inv = mat_transpose(K)
    factors = exact_q1_border_lift(8, A_list, B_list, E_u_list, E_v_list, {0: 1, 1: 1}, 0, K_inv)
    verify_deg1_border_identity_int(9, *factors, check_mod2=True, check_unit_entries=True)


def verify_corollary_2B():
    """
    Corollary 2.2: Infinite so(2m) border family ((2m choose 2), 2m+1) for N = 2m + 1
    over Z[eps] and F_2[eps], verified explicitly for m = 1, 2, 3, 4 (N = 3, 5, 7, 9).
    """
    for m in (1, 2, 3, 4):
        p = 2 * m
        A_list, B_list = [], []
        S_signs = {}
        for a in range(p):
            for b in range(a + 1, p):
                s = zero_mat(p, p)
                s[a][b] = 1
                s[b][a] = -1
                A_list.append(s)
                B_list.append(mat_transpose(s))  # -s_ab
                if a % 2 == 0 and b == a + 1:
                    S_signs[len(A_list) - 1] = 1
        # Exact rank-1 error on U x U: omega_p omega_p^T
        omega = [0] * (p * p)
        for i in range(p):
            omega[i * p + i] = 1
        E_u_list = [omega]
        E_v_list = [omega]
        # K = J_{2m}, K^{-1} = -J_{2m} = J_{2m}^T
        J = zero_mat(p, p)
        for i in range(m):
            J[2 * i][2 * i + 1] = 1
            J[2 * i + 1][2 * i] = -1
        K_inv = mat_transpose(J)
        k0 = min(S_signs.keys())
        factors = exact_q1_border_lift(p, A_list, B_list, E_u_list, E_v_list, S_signs, k0, K_inv)
        verify_deg1_border_identity_int(p + 1, *factors, check_mod2=True, check_unit_entries=True)


def verify_theorem_2a_direct_sum():
    """
    Theorem 2(a): Exact-to-border full-sharing direct sum verified explicitly on:
      (1) Symmetric Z[eps] & F_2[eps] cases (p, q) in {(2, 2), (2, 3)} with r1 = r2 = 1.
      (2) Asymmetric non-commuting, non-identity case p = 2, q = 3, r1 = 2, r2 = 3 over Q[eps],
          exercising both the flip sigma and mismatched term counts r1 != r2.
    """
    for (p, q) in [(2, 2), (2, 3)]:
        def exact_id_split(n):
            I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            us, vs = [], []
            for i in range(n):
                for j in range(i + 1, n):
                    u = [0] * (n * n)
                    v = [0] * (n * n)
                    u[i * n + j] = 1
                    u[j * n + i] = -1
                    v[i * n + j] = -1
                    v[j * n + i] = 1
                    us.append(u)
                    vs.append(v)
            return [I], [I], us, vs

        A1, B1, Eu1, Ev1 = exact_id_split(p)
        A2, B2, Eu2, Ev2 = exact_id_split(q)
        N = p + q
        a0_0 = block_diag_int(A1[0], zero_mat(q, q))
        a0_1 = block_diag_int(zero_mat(p, p), A2[0])
        b0_0 = block_diag_int(zero_mat(p, p), B2[0])
        b0_1 = block_diag_int(B1[0], zero_mat(q, q))
        U0, U1, V0, V1 = [], [], [], []
        for u, v in zip(Eu1, Ev1):
            u1, v0 = [0] * (N * N), [0] * (N * N)
            for i in range(p):
                for j in range(p):
                    u1[i * N + j] = u[i * p + j]
                    v0[i * N + j] = v[i * p + j]
            U0.append([0] * (N * N))
            U1.append(u1)
            V0.append(v0)
            V1.append([0] * (N * N))
        for u, v in zip(Eu2, Ev2):
            u1, v0 = [0] * (N * N), [0] * (N * N)
            for i in range(q):
                for j in range(q):
                    u1[(p + i) * N + (p + j)] = u[i * q + j]
                    v0[(p + i) * N + (p + j)] = v[i * q + j]
            U0.append([0] * (N * N))
            U1.append(u1)
            V0.append(v0)
            V1.append([0] * (N * N))
        for i in range(p):
            for j in range(q):
                u0, u1 = [0] * (N * N), [0] * (N * N)
                v0, v1 = [0] * (N * N), [0] * (N * N)
                u0[i * N + (p + j)] = -1
                u1[(p + j) * N + i] = 1
                v0[i * N + (p + j)] = 1
                v1[(p + j) * N + i] = -1
                U0.append(u0)
                U1.append(u1)
                V0.append(v0)
                V1.append(v1)
        assert len(U0) == p * (p - 1) // 2 + q * (q - 1) // 2 + p * q == N * (N - 1) // 2
        verify_deg1_border_identity_int(N, [a0_0], [a0_1], [b0_0], [b0_1], U0, U1, V0, V1,
                                        check_mod2=True, check_unit_entries=True)

    # Asymmetric non-commuting test: p = 2, q = 3, r1 = 2, r2 = 3 over Q[eps]
    p, q, N = 2, 3, 5
    A1 = [[[1, 2], [0, 1]], [[0, 1], [-1, 1]]]
    B1 = [[[2, -1], [1, 1]], [[1, 0], [2, -1]]]
    A2 = [[[1, 0, 1], [1, 1, 0], [0, -1, 1]],
          [[0, 1, 0], [0, 0, 1], [1, 0, 0]],
          [[2, 1, 0], [0, 1, -1], [1, 0, 2]]]
    B2 = [[[1, 1, 0], [0, 1, 1], [0, 0, 1]],
          [[1, 0, -1], [2, 1, 0], [0, 1, 1]],
          [[0, 1, 2], [1, -1, 0], [1, 0, 1]]]

    def kron_frac(A, B):
        ma, na, mb, nb = len(A), len(A[0]), len(B), len(B[0])
        return [[F(A[i // mb][j // nb]) * F(B[i % mb][j % nb]) for j in range(na * nb)] for i in range(ma * mb)]

    def inv_frac(M):
        n = len(M)
        aug = [[F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for col in range(n):
            piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
            assert piv is not None, "Matrix singular!"
            aug[col], aug[piv] = aug[piv], aug[col]
            pv = aug[col][col]
            for c in range(2 * n):
                aug[col][c] /= pv
            for r in range(n):
                if r != col and aug[r][col] != 0:
                    fac = aug[r][col]
                    for c in range(2 * n):
                        aug[r][c] -= fac * aug[col][c]
        return [row[n:] for row in aug]

    # Exact E_p and E_q
    Ep = [[F(1 if (r // p == c % p and r % p == c // p) else 0) for c in range(p * p)] for r in range(p * p)]
    for k in range(2):
        Kmat = kron_frac(A1[k], B1[k])
        for r in range(p * p):
            for c in range(p * p):
                Ep[r][c] -= Kmat[r][c]
    Eq = [[F(1 if (r // q == c % q and r % q == c // q) else 0) for c in range(q * q)] for r in range(q * q)]
    for k in range(3):
        Kmat = kron_frac(A2[k], B2[k])
        for r in range(q * q):
            for c in range(q * q):
                Eq[r][c] -= Kmat[r][c]

    # K_sh = sum_{k=0}^1 A1[k] (x) B2[k] in GL_6(Q)
    Ksh = [[F(0)] * (p * q) for _ in range(p * q)]
    for k in range(2):
        km = kron_frac(A1[k], B2[k])
        for r in range(p * q):
            for c in range(p * q):
                Ksh[r][c] += km[r][c]
    Ksh_inv = inv_frac(Ksh)

    # Assemble 3 block-diagonal Kronecker terms on Q[eps]^5
    a0s, a1s, b0s, b1s = [], [], [], []
    for k in range(3):
        a0 = [[F(0)] * N for _ in range(N)]
        a1 = [[F(0)] * N for _ in range(N)]
        b0 = [[F(0)] * N for _ in range(N)]
        b1 = [[F(0)] * N for _ in range(N)]
        if k < 2:
            for i in range(p):
                for j in range(p):
                    a0[i][j] = F(A1[k][i][j])
                    b1[i][j] = F(B1[k][i][j])
            for i in range(q):
                for j in range(q):
                    a1[p + i][p + j] = F(A2[k][i][j])
                    b0[p + i][p + j] = F(B2[k][i][j])
        else:
            for i in range(q):
                for j in range(q):
                    a1[p + i][p + j] = F(A2[k][i][j])
                    b0[p + i][p + j] = F(B2[k][i][j])
        a0s.append(a0); a1s.append(a1); b0s.append(b0); b1s.append(b1)

    # Assemble Y(eps) = eps*Ep (+) eps*Eq (+) Y_cross (rank <= 4 + 9 + 6)
    M0 = [[F(0)] * (N * N) for _ in range(N * N)]
    M1 = [[F(0)] * (N * N) for _ in range(N * N)]
    for k in range(3):
        for i in range(N):
            for j in range(N):
                for u in range(N):
                    for v in range(N):
                        M0[i * N + u][j * N + v] += a0s[k][i][j] * b0s[k][u][v]
                        M1[i * N + u][j * N + v] += a0s[k][i][j] * b1s[k][u][v] + a1s[k][i][j] * b0s[k][u][v]
    # Add eps * Ep on U x U and eps * Eq on W x W
    for i in range(p):
        for u in range(p):
            for j in range(p):
                for v in range(p):
                    M1[i * N + u][j * N + v] += Ep[i * p + u][j * p + v]
    for i in range(q):
        for u in range(q):
            for j in range(q):
                for v in range(q):
                    M1[(p + i) * N + (p + u)][(p + j) * N + (p + v)] += Eq[i * q + u][j * q + v]
    # Add rank-(pq) Y_cross = [-Ksh; eps I] [I, -eps Ksh_inv]
    # U x W index (i, p+u) <-> i*q + u; W x U index (p+u, i) <-> i*q + u (via flip sigma.)
    for m in range(p * q):
        u0 = [F(0)] * (N * N); u1 = [F(0)] * (N * N)
        v0 = [F(0)] * (N * N); v1 = [F(0)] * (N * N)
        for i in range(p):
            for u in range(q):
                u0[i * N + (p + u)] = -Ksh[i * q + u][m]
        mi, mu = divmod(m, q)
        u1[(p + mu) * N + mi] = F(1)
        v0[mi * N + (p + mu)] = F(1)
        for j in range(p):
            for v in range(q):
                v1[(p + v) * N + j] = -Ksh_inv[m][j * q + v]
        for r in range(N * N):
            for c in range(N * N):
                M0[r][c] += u0[r] * v0[c]
                M1[r][c] += u0[r] * v1[c] + u1[r] * v0[c]
    # Verify all 625 entries mod eps^2
    for i in range(N):
        for u in range(N):
            for j in range(N):
                for v in range(N):
                    assert M0[i * N + u][j * N + v] == 0
                    want1 = F(1) if (i == v and u == j) else F(0)
                    assert M1[i * N + u][j * N + v] == want1


def verify_corollary_2C():
    """
    Corollary 2.3: Lift the degree-3 (3, 6) border certificate at N = 5 of [G7], Appendix A
    via Theorem 2(c) (P=4, d=3 -> b=2, D=5) to a degree-5 (3, 11) border splitting of SWAP_6
    over Z[1/2][t] (valid over every field of characteristic != 2).
    """
    A_raw = [
        {(0, 1): {2: 1}, (1, 2): {2: 1}, (3, 4): {3: 2}, (4, 0): {3: -1}},
        {(0, 0): {2: F(1, 2)}, (1, 1): {1: -1}, (2, 2): {0: -1}, (3, 3): {3: -1}},
        {(0, 4): {1: -1, 3: -2}, (1, 0): {1: 1, 3: -4}, (2, 1): {0: F(1, 2)}, (4, 3): {2: 1, 3: -4}},
    ]
    B_raw = [
        {(0, 4): {0: -1, 2: -4}, (1, 0): {1: 1, 2: 4, 3: -4}, (2, 1): {1: 1}, (4, 3): {0: F(1, 2), 2: -4, 3: 2}},
        {(0, 0): {2: F(1, 2)}, (2, 2): {3: -1}, (3, 3): {0: -1}, (4, 4): {1: 1}},
        {(0, 1): {2: 1}, (1, 2): {3: 2}, (3, 4): {1: 1}, (4, 0): {2: -1}},
    ]
    U_raw = [
        {(1, 4): {2: F(-1, 2)}, (2, 3): {0: -1}, (3, 2): {3: 1}},
        {(0, 0): {1: -1}, (1, 4): {1: -1, 2: F(-1, 4)}, (3, 2): {3: 2}, (4, 1): {2: -1, 3: 4}},
        {(1, 0): {2: 1}, (2, 4): {1: 1}, (4, 2): {3: 1}},
        {(0, 2): {1: 1, 2: -1, 3: -4}, (1, 1): {1: -1, 2: -4, 3: 4}, (2, 0): {0: F(1, 2), 2: -4}},
        {(0, 3): {2: F(-1, 2)}, (3, 0): {3: -1}, (4, 4): {3: F(-1, 2)}},
        {(0, 4): {1: F(-1, 2)}, (1, 3): {0: -1}, (3, 1): {2: 1, 3: 4}},
    ]
    V_raw = [
        {(1, 4): {1: F(1, 2)}, (2, 3): {0: 1}, (3, 2): {3: -1}},
        {(0, 0): {2: -1}, (1, 4): {1: -1}, (4, 1): {2: -1}},
        {(1, 0): {1: F(1, 2), 3: 4}, (2, 4): {0: 1}, (4, 2): {2: 1, 3: 2}},
        {(0, 2): {3: 2}, (1, 1): {2: -1}, (2, 0): {2: 1}},
        {(0, 3): {0: -1, 2: -4, 3: -4}, (3, 0): {1: -2, 2: -3, 3: -4}, (4, 4): {0: -2, 2: 2, 3: 4}},
        {(0, 4): {2: 1}, (1, 3): {1: 1}, (3, 1): {3: -1}},
    ]

    def p_add(a, b, deg):
        return [a[i] + b[i] for i in range(deg + 1)]

    def p_mul(a, b, deg):
        out = [F(0)] * (deg + 1)
        for i in range(deg + 1):
            if a[i] == 0:
                continue
            for j in range(deg + 1 - i):
                if b[j] == 0:
                    continue
                out[i + j] += a[i] * b[j]
        return out

    def p_shift(a, s, deg):
        out = [F(0)] * (deg + 1)
        for i in range(deg + 1 - s):
            out[i + s] = a[i]
        return out

    def to_poly(d, deg):
        out = [F(0)] * (deg + 1)
        for k, v in d.items():
            if k <= deg:
                out[k] = F(v)
        return out

    # Step 1: Verify Green N=5 certificate mod t^4
    for i in range(5):
        for k in range(5):
            for j in range(5):
                for l in range(5):
                    acc = [F(0)] * 4
                    for nu in range(3):
                        acc = p_add(acc, p_mul(to_poly(A_raw[nu].get((i, j), {}), 3),
                                               to_poly(B_raw[nu].get((k, l), {}), 3), 3), 3)
                    for h in range(6):
                        acc = p_add(acc, p_mul(to_poly(U_raw[h].get((i, k), {}), 3),
                                               to_poly(V_raw[h].get((j, l), {}), 3), 3), 3)
                    want = [F(0), F(0), F(0), F(1) if (i == l and k == j) else F(0)]
                    assert acc == want, f"N=5 base fail at ({i},{k}),({j},{l})"

    # Step 2: Invert K(t) = B1(t) + B2(t) + B3(t) in truncated Laurent series Q((t))
    SHIFT, LEN = 6, 16

    def l_sub(a, b):
        return [a[i] - b[i] for i in range(LEN)]

    def l_mul(a, b):
        out = [F(0)] * LEN
        for i in range(LEN):
            if a[i] == 0:
                continue
            pi = i - SHIFT
            for j in range(LEN):
                if b[j] == 0:
                    continue
                p = pi + (j - SHIFT)
                if -SHIFT <= p < LEN - SHIFT:
                    out[p + SHIFT] += a[i] * b[j]
        return out

    def l_inv(a):
        v = next(i for i in range(LEN) if a[i] != 0)
        lead = a[v]
        pv = v - SHIFT
        inv = [F(0)] * LEN
        for k in range(LEN):
            idx = -pv + k + SHIFT
            if idx < 0 or idx >= LEN:
                continue
            rem = F(1) if k == 0 else F(0)
            for j in range(1, LEN - v):
                if idx - j >= 0 and a[v + j] != 0:
                    rem -= a[v + j] * inv[idx - j]
            inv[idx] = rem / lead
        return inv

    K = [[[F(0)] * LEN for _ in range(5)] for _ in range(5)]
    for nu in range(3):
        for (r, c), d in B_raw[nu].items():
            for dk, val in d.items():
                K[r][c][dk + SHIFT] += F(val)

    Aug = [[K[r][c][:] for c in range(5)] +
           [[F(1) if (r == c and p == SHIFT) else F(0) for p in range(LEN)] for c in range(5)]
           for r in range(5)]
    for col in range(5):
        best_r, best_v = None, 10**9
        for r in range(col, 5):
            nz = [i for i in range(LEN) if Aug[r][col][i] != 0]
            if nz and nz[0] < best_v:
                best_v = nz[0]
                best_r = r
        assert best_r is not None, "K(t) singular!"
        Aug[col], Aug[best_r] = Aug[best_r], Aug[col]
        pinv = l_inv(Aug[col][col])
        for c in range(10):
            Aug[col][c] = l_mul(Aug[col][c], pinv)
        for r in range(5):
            if r == col:
                continue
            fac = Aug[r][col][:]
            for c in range(10):
                Aug[r][c] = l_sub(Aug[r][c], l_mul(fac, Aug[col][c]))
    Kinv = [[Aug[r][5 + c] for c in range(5)] for r in range(5)]

    # Check pole order P = 4
    min_pow = min(i - SHIFT for r in range(5) for c in range(5) for i in range(LEN) if Kinv[r][c][i] != 0)
    P = -min_pow
    assert P == 4, f"Expected pole order 4, got {P}"
    d, b, D = 3, 2, 5
    assert b == max(1, P - d + 1) and D == b + d

    # Construct Q(t) = trunc_{t^D}(-t^D K(t)^{-1}) in Q[t]^{5x5}; assert all denoms are powers of 2
    Q = [[[F(0)] * (D + 1) for _ in range(5)] for _ in range(5)]
    for r in range(5):
        for c in range(5):
            for deg_k in range(D + 1):
                # coeff of t^{deg_k} in -t^D Kinv is -coeff of t^{deg_k - D} in Kinv
                idx = (deg_k - D) + SHIFT
                val = -Kinv[r][c][idx]
                assert val.denominator in (1, 2, 4, 8), f"Unexpected denominator {val.denominator}"
                Q[r][c][deg_k] = val
            assert Q[r][c][0] == 0, "Q(t) must have zero constant term since D - P >= 1"

    # Build N = 6 degree-5 (3, 11) factors:
    # 3 Kronecker pairs: a_nu = diag(t^2 A_nu, 1), b_nu = diag(B_nu, t^5 if nu==0 else 0)
    A6 = [[[[F(0)] * (D + 1) for _ in range(6)] for _ in range(6)] for _ in range(3)]
    B6 = [[[[F(0)] * (D + 1) for _ in range(6)] for _ in range(6)] for _ in range(3)]
    for nu in range(3):
        for (i, j), poly_d in A_raw[nu].items():
            A6[nu][i][j] = p_shift(to_poly(poly_d, D), b, D)
        A6[nu][5][5][0] = F(1)
        for (i, j), poly_d in B_raw[nu].items():
            B6[nu][i][j] = to_poly(poly_d, D)
        if nu == 0:
            B6[nu][5][5][D] = F(1)

    # 11 ordinary rank-1 pairs: 6 lifted t^2 * u_h v_h^T + 5 cross-block pairs
    U6 = [[[F(0)] * (D + 1) for _ in range(36)] for _ in range(11)]
    V6 = [[[F(0)] * (D + 1) for _ in range(36)] for _ in range(11)]
    for h in range(6):
        for (i, k), poly_d in U_raw[h].items():
            U6[h][i * 6 + k] = p_shift(to_poly(poly_d, D), b, D)
        for (j, l), poly_d in V_raw[h].items():
            V6[h][j * 6 + l] = to_poly(poly_d, D)
    # Cross-block rank-5 factorization:
    # R_cross = [[0, t^5 I_5], [t^5 I_5, -K(t)]] == [[Q(t)], [I_5]] * [[t^5 I_5, -K(t)]] (mod t^6)
    # Rows (U x W) = (i, 5), (W x U) = (5, i); columns (U x W) = (j, 5), (W x U) = (5, j). For m = 0.4:
    #   u_{6+m}: row (i, 5) gets Q[i][m](t), row (5, m) gets 1;
    #   v_{6+m}: column (m, 5) gets t^5, column (5, j) gets -K[m][j](t).
    # Since Q(0) = 0 and Q K = -t^5 I modulo t^6, the four blocks of u v^T are
    #   O(t^6), t^5 I, t^5 I and -K(t), which is the cross-block remainder of Theorem 2(c).
    for m in range(5):
        for i in range(5):
            U6[6 + m][i * 6 + 5] = Q[i][m][:]
        U6[6 + m][5 * 6 + m][0] = F(1)
        V6[6 + m][m * 6 + 5][D] = F(1)
        for j in range(5):
            V6[6 + m][5 * 6 + j] = [-K[m][j][dk + SHIFT] for dk in range(D + 1)]

    # Check all factor denominators are powers of 2
    for arr in (A6, B6):
        for nu in range(3):
            for i in range(6):
                for j in range(6):
                    for coeff in arr[nu][i][j]:
                        assert coeff.denominator in (1, 2, 4, 8)
    for arr in (U6, V6):
        for h in range(11):
            for idx in range(36):
                for coeff in arr[h][idx]:
                    assert coeff.denominator in (1, 2, 4, 8)

    # Verify all 36 x 36 = 1296 entries across degrees 0.5 == t^5 * SWAP_6 (mod t^6)
    for i in range(6):
        for k in range(6):
            row = i * 6 + k
            for j in range(6):
                for l in range(6):
                    col = j * 6 + l
                    acc = [F(0)] * (D + 1)
                    for nu in range(3):
                        acc = p_add(acc, p_mul(A6[nu][i][j], B6[nu][k][l], D), D)
                    for h in range(11):
                        acc = p_add(acc, p_mul(U6[h][row], V6[h][col], D), D)
                    want = [F(0)] * D + [F(1) if (i == l and k == j) else F(0)]
                    assert acc == want, f"N=6 (3,11) deg-5 fail at ({i},{k}),({j},{l}): {acc} != {want}"


# =============================================================================
# THEOREM 3: Iterated Rank-Drop Projected-Pivot Border Trade-Off Bounds
# =============================================================================

def c_rst(r, s, t):
    total = 0
    for j in range(max(0, t - s), min(r, t) + 1):
        total += (-1 if (j & 1) else 1) * math.comb(r, j) * math.comb(s, t - j)
    return total


def dp_border_tradeoff(Nmax, r):
    dp = [[0] * (Nmax + 1) for _ in range(Nmax + 1)]
    for n in range(1, Nmax + 1):
        for m in range(1, Nmax + 1):
            best = max(0, n + m - 2 - r)
            s_top = n + m - 2 - r
            if s_top >= 0 and c_rst(r, s_top, m - 1) != 0:
                best = max(best, s_top + 1)
            limA = min(r, m)
            for kA in range(limA + 1):
                cA = (r - kA) * (m - kA)
                if cA > n - 1:
                    continue
                for kB in range(kA, limA + 1):
                    if cA + (r - kB) * (m - kB) <= n - 1:
                        p = m - kA
                        m2 = m - kA - kB
                        val = p + (dp[n - 1][m2] if m2 > 0 else 0)
                        if val > best:
                            best = val
                        break
            limB = min(r, n)
            for kA in range(limB + 1):
                cA = (r - kA) * (n - kA)
                if cA > m - 1:
                    continue
                for kB in range(kA, limB + 1):
                    if cA + (r - kB) * (n - kB) <= m - 1:
                        p = n - kA
                        n2 = n - kA - kB
                        val = p + (dp[n2][m - 1] if n2 > 0 else 0)
                        if val > best:
                            best = val
                        break
            dp[n][m] = best
    return dp


def verify_theorem_3(mutate=False):
    # Part (b)(1): Elementary two-phase schedule & exact closed-form bound for all 1<=r<=25, 1<=N<=120
    for r in range(1, 26):
        for N in range(1, 121):
            t, q = divmod(N, 2 * r + 1)
            u = t if q <= r else t + 1
            n, m, total = N, N, 0
            for _ in range(t):
                assert m >= 2 * r or u == 0
                assert m >= r
                total += m - r
                n -= 1
                m -= 2 * r
            if u > 0:
                assert m >= u
            for step in range(u):
                if step < u - 1:
                    assert n >= 2 * r
                else:
                    assert n >= r
                total += n - r
                m -= 1
                n -= 2 * r
            p1 = t * (N - r * t)
            p2 = u * (N - t - r * u)
            assert total == p1 + p2
            # Exact integer ceiling of (N^2 - 2r^2 + r) / (2r + 1) without floats.
            num = N * N - 2 * r * r + r
            den = 2 * r + 1
            lb = -((-num) // den)
            assert total >= lb, f"Elementary bound fail at N={N}, r={r}: {total} < {lb}"
            # Also check exact algebraic identities for Cases 1 and 2
            if q <= r:
                assert den * total == N * N - q * q
            else:
                assert den * total == N * N - (q * q - (2 * r + 1) * q + r * (2 * r + 1))

    # Part (b)(2): Eagon-Northcott rank-drop two-phase schedule & exact Fraction constant comparison
    for r in range(2, 51):
        c_rd = F(4 * r - 3, 2 * (4 * r * r - 2 * r - 1))
        c_elem = F(1, 2 * r + 1)
        c_schub = F(4, (r + 2) ** 2)
        assert c_rd > c_elem, f"c_rd <= c_elem at r={r}"
        if r >= 4:
            assert c_rd > c_schub, f"c_rd <= c_schub at r={r}"
        # Verify step invariants of rank-drop two-phase schedule at finite N <= 80
        for N in range(1, 81):
            t = ((2 * r - 1) * N) // (4 * r * r - 2 * r - 1)
            n, m, total = N, N, 0
            for _ in range(t):
                # Codimension check for (kA=r-1, kB=r): m - r + 1 <= n - 1
                assert m - r + 1 <= n - 1
                assert m >= 2 * r - 1
                total += m - (r - 1)
                n -= 1
                m -= (2 * r - 1)
            u = n // (2 * r)
            assert m >= u, f"Rank-drop m < u at N={N}, r={r}"
            for _ in range(u):
                assert n >= 2 * r
                total += n - r
                m -= 1
                n -= 2 * r
            closed = t * (N - (r - 1)) - (2 * r - 1) * t * (t - 1) // 2 + u * (N - t - r * u)
            assert total == closed

    # Part (a): Exact finite-N DP records covering ALL cells of Table 3 (r=1.4, N=3.12)
    expected_table3 = {
        1: [3, 6, 10, 15, 21, 28, 36, 45, 55, 66],
        2: [3, 5, 7, 10, 13, 16, 20, 25, 30, 35],
        3: [1, 3, 5, 7, 9, 12, 15, 18, 21, 25],
        4: [1, 3, 5, 7, 9, 11, 13, 15, 17, 20],
    }
    for r, want_row in expected_table3.items():
        dp_r = dp_border_tradeoff(12, r)
        got_row = [dp_r[N][N] for N in range(3, 13)]
        assert got_row == want_row, f"Table 3 mismatch at r={r}: {got_row} != {want_row}"
        if r == 2 and mutate:
            # Negative control: falsely assert g_bar_6(2) >= 11
            assert dp_r[6][6] >= 11, "MUTATION_3_KILLED: DP gives D(6,6;2) = 10, not 11"

    # Verify strict improvements over BOTH Green [G4] and Bulgaru [Bul26, Thm 1.2]
    # Strict winners in Table 3: (7,2)=13>12, (8,3)=12>11, (9,3)=15>13, (11,3)=21>20, (12,3)=25>20
    for (N, r, want_ours, want_prior) in [(7, 2, 13, 12), (8, 3, 12, 11), (9, 3, 15, 13), (11, 3, 21, 20), (12, 3, 25, 20)]:
        p_plus = 2 * ((r + 1) // 2) + 1
        bulg = p_plus * (N // p_plus) ** 2
        green_u = max(2 * N - 2 - r + (1 if r % 2 == 0 else 0), (N * N) // 4 if r == 2 else 0)
        assert max(bulg, green_u) == want_prior and want_ours > want_prior

    # Part (c): Exact odd-r boundary Euler coefficients c_{r, 3r-4}^{(r-1)} != 0 for odd 3 <= r <= 31,
    # plus verification of the odd-odd strip strictly missed by Bulgaru's p_+ floor(N/p_+)^2
    known_checks = {3: -2, 5: -50, 7: -350}
    for r in range(3, 32, 2):
        val = c_rst(r, 3 * r - 4, r - 1)
        assert val != 0, f"Euler coeff vanished at r={r}"
        if r in known_checks:
            assert val == known_checks[r], f"Unexpected coeff at r={r}: {val}"
        p_plus = r + 2
        # For odd r >= 11, all six N in [3r, 3r+5] satisfy Bulgaru <= 2N - 2 - r (missed by Bulgaru's formula)
        if r >= 11:
            for N in range(3 * r, 3 * r + 6):
                assert p_plus * (N // p_plus) ** 2 <= 2 * N - 2 - r
        if r >= 13:
            N0 = 3 * r - 1
            assert p_plus * (N0 // p_plus) ** 2 <= 2 * N0 - 2 - r


# =============================================================================
# THEOREM 4: Unconditional Saturated Top-Row Rank-2 Obstruction
# =============================================================================

def det3_frac(M):
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def verify_theorem_4(mutate=False):
    # 1. Exhaustive enumeration of all 21 Borel-fixed pairs at (n, r, s) = (5, 3, 5)
    def partitions(total, max_len, max_part):
        if total == 0:
            return [(0,) * max_len]
        if max_len == 0:
            return []
        res = []
        for p in range(min(total, max_part), 0, -1):
            for tail in partitions(total - p, max_len - 1, p):
                res.append((p,) + tail)
        return res

    lams = partitions(3, 5, 5)
    mus = partitions(5, 5, 5)
    assert len(lams) == 3 and len(mus) == 7
    saturated = []
    excluded_by_thm4 = []
    for lam in lams:
        for mu in mus:
            h0 = sum(lam[i] * mu[i] for i in range(5))
            m = sum(1 for i in range(5) if lam[i] + mu[i] < 5)
            if h0 == m:
                saturated.append((lam, mu))
                if lam[0] > lam[1] and mu[0] > mu[1] and all(5 - lam[i] - mu[i] >= 3 for i in range(1, 5) if lam[i] + mu[i] < 5):
                    excluded_by_thm4.append((lam, mu))
    assert len(saturated) == 4
    assert excluded_by_thm4 == [((2, 1, 0, 0, 0), (2, 1, 1, 1, 0))]

    # 2. Exact rational chart verification for infinite odd-n family (n=5, 7, 9):
    #    r = n - 2, s = n, lam = (2, 1^{n-4}, 0, 0, 0), mu = (2, 1^{n-2}, 0)
    for n in (5, 7, 9):
        lam = [2] + [1] * (n - 4) + [0, 0, 0]
        mu = [2] + [1] * (n - 2) + [0]
        assert len(lam) == n and len(mu) == n
        h0 = sum(lam[i] * mu[i] for i in range(n))
        m = sum(1 for i in range(n) if lam[i] + mu[i] < n)
        assert h0 == n and m == n, "Must be saturated h0 = m = n"
        assert lam[0] > lam[1] and mu[0] > mu[1]
        for i in range(1, n):
            assert n - lam[i] - mu[i] >= 3

        # Pivot sets of E_0 and F_0
        E_pivs = {(i, k) for i in range(n) for k in range(n - lam[i], n)}
        F_pivs = {(i, j) for i in range(n) for j in range(mu[i])}
        Sigma0 = {(i, j, k) for i in range(n) for j in range(n) for k in range(n)
                  if k >= n - lam[i] or j < mu[i]}
        assert len(Sigma0) == n * (sum(lam) + sum(mu)) - h0

        # Distinguished isolated overlap (0, j0, k0) = (0, mu[0]-1, n-lam[0]) = (0, 1, n-2)
        j0 = mu[0] - 1
        k0 = n - lam[0]

        # Build generic exact rational normalized basis vectors eps0 (pivot (0, k0)) and zeta1 (pivot (0, j0))
        eps0 = [[F(0)] * n for _ in range(n)]
        zeta1 = [[F(0)] * n for _ in range(n)]
        for i in range(n):
            for k in range(n):
                if (i, k) == (0, k0):
                    eps0[i][k] = F(1)
                elif (i, k) in E_pivs:
                    eps0[i][k] = F(0)
                else:
                    eps0[i][k] = F(2 * i + 3 * k + 1, 7)
            for j in range(n):
                if (i, j) == (0, j0):
                    zeta1[i][j] = F(1)
                elif (i, j) in F_pivs:
                    zeta1[i][j] = F(0)
                else:
                    zeta1[i][j] = F(5 * i + 2 * j + 1, 11)

        if mutate and n == 5:
            # Negative control: violate pivot normalization on eps0[1][4]
            eps0[1][4] = F(1)

        # Form sigma[i][j][k] = zeta1[i][j]*eps0[0][k] - zeta1[0][j]*eps0[i][k]
        sigma = [[[zeta1[i][j] * eps0[0][k] - zeta1[0][j] * eps0[i][k]
                   for k in range(n)] for j in range(n)] for i in range(n)]

        # Assert nonzero
        assert any(sigma[i][j][k] != 0 for i in range(n) for j in range(n) for k in range(n))
        # Assert vanishes identically on block i = 0
        for j in range(n):
            for k in range(n):
                assert sigma[0][j][k] == 0
        # Assert vanishes identically on all stable coordinates Sigma0
        for (i, j, k) in Sigma0:
            assert sigma[i][j][k] == 0, f"MUTATION_4_KILLED: sigma nonzero on Sigma0 at {(i,j,k)}"
        # Assert every 3x3 minor of sigma[i] vanishes for all i = 1.n-1 (rank <= 2)
        for i in range(1, n):
            M = sigma[i]
            for r1 in range(n):
                for r2 in range(r1 + 1, n):
                    for r3 in range(r2 + 1, n):
                        for c1 in range(n):
                            for c2 in range(c1 + 1, n):
                                for c3 in range(c2 + 1, n):
                                    sub = [
                                        [M[r1][c1], M[r1][c2], M[r1][c3]],
                                        [M[r2][c1], M[r2][c2], M[r2][c3]],
                                        [M[r3][c1], M[r3][c2], M[r3][c3]],
                                    ]
                                    assert det3_frac(sub) == 0, f"3x3 minor nonzero at block {i}"


# =============================================================================
# THEOREM 4, LEMMAS 4.1-4.2: exact dimensions in the incidence framework
# =============================================================================

def rank_sparse_q(vectors):
    """Exact rank over Q of sparse vectors given as dicts {coordinate: integer or Fraction}."""
    pivots = {}  # pivot coordinate -> reduced row (dict) with entry 1 at the pivot
    rank = 0
    for vec in vectors:
        row = {k: F(v) for k, v in vec.items() if v != 0}
        while row:
            k = min(row)
            if k in pivots:
                c = row[k]
                for kk, vv in pivots[k].items():
                    nv = row.get(kk, F(0)) - c * vv
                    if nv == 0:
                        row.pop(kk, None)
                    else:
                        row[kk] = nv
            else:
                c = row[k]
                pivots[k] = {kk: vv / c for kk, vv in row.items()}
                rank += 1
                break
    return rank


def incidence_vectors(n, E_cells, F_cells):
    """Spanning vectors of L(E, F) = E (x) B + F (x) D in V = A (x) B (x) D, coordinates (i, j, k),
    for coordinate subspaces E = span{a_i (x) d_k : (i, k) in E_cells} and
    F = span{a_i (x) b_j : (i, j) in F_cells}."""
    vecs = []
    for (i, k) in E_cells:
        for j in range(n):
            vecs.append({(i, j, k): 1})
    for (i, j) in F_cells:
        for k in range(n):
            vecs.append({(i, j, k): 1})
    return vecs


def slice_vectors(n):
    """H = span{ a_i (x) sum_j b_j (x) d_j : 0 <= i < n }."""
    return [{(i, j, j): 1 for j in range(n)} for i in range(n)]


def borel_cells(n, lam, mu):
    E_cells = [(i, k) for i in range(n) for k in range(n - lam[i], n)]
    F_cells = [(i, j) for i in range(n) for j in range(mu[i])]
    return E_cells, F_cells


def verify_theorem_4_dimensions(mutate=False):
    # Lemma 4.1 (generic dimension): coordinate E and F on disjoint A-rows give dim L = n(r + s).
    cases = [(5, 3, 5)] + [(n, n - 2, n) for n in range(5, 10)]
    for (n, r, s) in cases:
        # E: r cells in row 0 (r <= n), F: s cells in row n - 1 (s <= n)
        assert r <= n and s <= n
        E_cells = [(0, k) for k in range(r)]
        F_cells = [(n - 1, j) for j in range(s)]
        if mutate and n == 5 and r == 3:
            # Negative control: put F in the same row as E, so the two summands overlap
            F_cells = [(0, j) for j in range(s)]
        dim_L = rank_sparse_q(incidence_vectors(n, E_cells, F_cells))
        assert dim_L == n * (r + s), f"MUTATION_5_KILLED: generic dimension {dim_L} != {n * (r + s)} at {(n, r, s)}"

    # Lemma 4.2 (dimension count) on all 21 Borel-fixed pairs at (5, 3, 5).
    def partitions(total, max_len, max_part):
        if total == 0:
            return [(0,) * max_len]
        if max_len == 0:
            return []
        res = []
        for q in range(min(total, max_part), 0, -1):
            for tail in partitions(total - q, max_len - 1, q):
                res.append((q,) + tail)
        return res

    n, r, s = 5, 3, 5
    saturated = []
    for lam in partitions(r, n, n):
        for mu in partitions(s, n, n):
            E_cells, F_cells = borel_cells(n, lam, mu)
            W0 = incidence_vectors(n, E_cells, F_cells)
            h0 = sum(lam[i] * mu[i] for i in range(n))
            m = sum(1 for i in range(n) if lam[i] + mu[i] < n)
            dim_W0 = rank_sparse_q(W0)
            dim_W0H = rank_sparse_q(W0 + slice_vectors(n))
            assert dim_W0 == n * (r + s) - h0
            assert dim_W0H == n * (r + s) - h0 + m
            if h0 == m:
                saturated.append(("".join(str(x) for x in lam if x), "".join(str(x) for x in mu if x)))
    assert len(partitions(r, n, n)) * len(partitions(s, n, n)) == 21
    assert sorted(saturated) == sorted([("111", "221"), ("111", "32"), ("111", "311"), ("21", "2111")]), saturated

    # Lemma 4.2 on the family of Theorem 4(b)(2), n = 5.9: saturation h0 = m = n with d = 2n(n - 1).
    for n in range(5, 10):
        lam = [2] + [1] * (n - 4) + [0, 0, 0]
        mu = [2] + [1] * (n - 2) + [0]
        E_cells, F_cells = borel_cells(n, lam, mu)
        W0 = incidence_vectors(n, E_cells, F_cells)
        d = n * ((n - 2) + n)
        assert d == 2 * n * (n - 1)
        assert rank_sparse_q(W0) == d - n
        assert rank_sparse_q(W0 + slice_vectors(n)) == d


# =============================================================================
# Base-case control and mutation suite
# =============================================================================

def run_base():
    # Base 1: Exact N=2 (1, 1) identity: SWAP_2 = I_2 (x) I_2 + [0,1,-1,0]^T [0,-1,1,0]
    I2 = [[1, 0], [0, 1]]
    verify_deg1_border_identity_int(
        2, [zero_mat(2, 2)], [I2], [I2], [zero_mat(2, 2)],
        [[0, 0, 0, 0]], [[0, 1, -1, 0]], [[0, -1, 1, 0]], [[0, 0, 0, 0]],
        check_mod2=True, check_unit_entries=True
    )
    # Base 2: m = 1 of Corollary 2.2 gives N = 3 (1, 3) degree-1 border splitting over Z[eps] & F_2[eps]
    s01 = [[0, 1], [-1, 0]]
    factors_n3 = exact_q1_border_lift(
        2, [s01], [mat_transpose(s01)], [[1, 0, 0, 1]], [[1, 0, 0, 1]], {0: 1}, 0, mat_transpose(s01)
    )
    verify_deg1_border_identity_int(3, *factors_n3, check_mod2=True, check_unit_entries=True)
    # Base 3: r=1 DP recovers C(N, 2) on N=2.6, and N=4 Euler gives P_bar(4) >= 6
    dp1 = dp_border_tradeoff(6, 1)
    assert [dp1[N][N] for N in range(2, 7)] == [1, 3, 6, 10, 15]
    assert c_rst(2, 4, 3) == -4 and c_rst(3, 3, 3) == 0
    print("[BASE_CONTROL_OK] N=2 (1,1), N=3 (1,3) Z[eps]/F_2[eps], r=1 C(N,2) base, and N=4 Euler verified.")


def run_mutate():
    """Each corrupted input must be rejected by the checks of the main run."""
    killed = []
    # Mutation 1: drop one ordinary term in Theorem 1 (attempting type (6, 5))
    try:
        verify_theorem_1(mutate=True)
    except AssertionError:
        killed.append("Theorem 1: dropped ordinary term")
    # Mutation 2: corrupt the inverse K^{-1} in Corollary 2.2 at m = 2 (N = 5)
    try:
        s_list, b_list = [], []
        S = {}
        for a in range(4):
            for b in range(a + 1, 4):
                m = zero_mat(4, 4)
                m[a][b] = 1
                m[b][a] = -1
                s_list.append(m)
                b_list.append(mat_transpose(m))
                if a % 2 == 0 and b == a + 1:
                    S[len(s_list) - 1] = 1
        bad_Kinv = zero_mat(4, 4)
        exact_q1_border_lift(4, s_list, b_list, [[1 if i == j else 0 for i in range(4) for j in range(4)]],
                             [[1 if i == j else 0 for i in range(4) for j in range(4)]], S, 0, bad_Kinv)
    except AssertionError:
        killed.append("Theorem 2(b): wrong inverse")
    # Mutation 3: assert the false value D(6, 6; 2) >= 11 in Theorem 3
    try:
        verify_theorem_3(mutate=True)
    except AssertionError:
        killed.append("Theorem 3: false table value")
    # Mutation 4: violate the pivot normalization in Theorem 4
    try:
        verify_theorem_4(mutate=True)
    except AssertionError:
        killed.append("Theorem 4: broken pivot normalization")
    # Mutation 5: overlapping coordinate frames in Lemma 4.1
    try:
        verify_theorem_4_dimensions(mutate=True)
    except AssertionError:
        killed.append("Lemma 4.1: overlapping frames")

    assert len(killed) == 5, f"Expected 5 rejected mutations, got {len(killed)}: {killed}"
    print("[ALL_5_MUTATIONS_REJECTED] " + "; ".join(killed))


def main():
    parser = argparse.ArgumentParser(description="Exact verifier for the small-dimension border crossing bounds.")
    parser.add_argument("--base", action="store_true", help="Run solved base-case controls.")
    parser.add_argument("--mutate", action="store_true", help="Check that five corrupted inputs are rejected.")
    args = parser.parse_args()

    if args.base:
        run_base()
        return
    if args.mutate:
        run_mutate()
        return

    verify_theorem_1(mutate=False)
    verify_theorem_2a_direct_sum()
    verify_corollary_2A()
    verify_corollary_2B()
    verify_corollary_2C()
    verify_theorem_3(mutate=False)
    verify_theorem_4(mutate=False)
    verify_theorem_4_dimensions(mutate=False)
    print("[EXACT_VERIFICATION_OK] Theorems 1-4, Corollaries 2.1-2.3 and Lemmas 4.1-4.2: all finite checks passed in exact arithmetic.")


if __name__ == "__main__":
    main()
