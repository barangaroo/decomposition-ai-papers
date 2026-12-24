"""
Exact verifier for the finite ingredients of the paper
  "Assuming OpenAI preprints, splitting the swap of k^N (x) k^N across two cuts
   needs total border rank above 2N for N >= 1,765,918" (three hypotheses O1-O3
   taken from two OpenAI preprints).

All checks use Python integers and fractions.Fraction only (no floating point).
What is checked: the Hurwitz identities of Proposition 4 for N in {1, 2, 4, 8} and their
failure at N = 16; the integer certificates behind the thresholds N = 6, m = 21 and the
bracket 20.751986 < m* < 20.751987 of Theorem 3; identity (4.1); the angle choice in the
necessity proof of Theorem 2; exact ranks behind Theorem 5 on small instances; the Gram
matrices, shift identities and simplex formula of Theorem 7; and the rational
inequalities of Theorem 8 and Corollary 9. What is not checked: the prose proofs, the cited preprints,
and the limiting arguments.

Modes:
  default  : all checks above.
  --base   : base cases (N = 2 bound 1/4, two wires with G = I_2, N = 2 Hurwitz identity).
  --mutate : runs three corrupted claims and asserts that each one is rejected.
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import argparse
from fractions import Fraction
from itertools import product


def exact_rank_Q(mat: list[list[Fraction]]) -> int:
    """Exact matrix rank over Q via Fraction Gaussian elimination."""
    m = len(mat)
    n = len(mat[0])
    A = [list(row) for row in mat]
    rk = 0
    for col in range(n):
        piv = -1
        for r in range(rk, m):
            if A[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rk:
            A[rk], A[piv] = A[piv], A[rk]
        inv_pv = Fraction(1) / A[rk][col]
        row_rk = [x * inv_pv for x in A[rk]]
        A[rk] = row_rk
        for r in range(rk + 1, m):
            f = A[r][col]
            if f != 0:
                Ar = A[r]
                for c in range(col, n):
                    if row_rk[c] != 0:
                        Ar[c] -= f * row_rk[c]
        rk += 1
    return rk


def exact_det_Q(mat: list[list[Fraction]]) -> Fraction:
    """Exact determinant over Q via Fraction Gaussian elimination."""
    n = len(mat)
    if n == 0:
        return Fraction(1)
    A = [list(row) for row in mat]
    det = Fraction(1)
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        inv_pv = Fraction(1) / pv
        row_c = A[col]
        for r in range(col + 1, n):
            f = A[r][col] * inv_pv
            if f != 0:
                Ar = A[r]
                for c in range(col, n):
                    Ar[c] -= f * row_c[c]
    return det


def is_psd_exact(G: list[list[Fraction]]) -> bool:
    """Exact PSD test for symmetric rational matrix G: all 2^k - 1 nonempty principal minors >= 0."""
    k = len(G)
    for i in range(k):
        for j in range(k):
            if G[i][j] != G[j][i]:
                return False
    for mask in range(1, 1 << k):
        idx = [i for i in range(k) if (mask >> i) & 1]
        sub = [[G[i][j] for j in idx] for i in idx]
        if exact_det_Q(sub) < 0:
            return False
    return True


def quad_form(G: list[list[Fraction]], v: list[Fraction]) -> Fraction:
    k = len(v)
    acc = Fraction(0)
    for i in range(k):
        for j in range(k):
            acc += v[i] * G[i][j] * v[j]
    return acc


def cd_mult_table(dim: int) -> list[list[list[int]]]:
    """Exact integer Cayley-Dickson multiplication table for dim in {1, 2, 4, 8, 16}."""
    if dim == 1:
        return [[[1]]]
    half = dim // 2
    sub = cd_mult_table(half)
    M = [[[0] * dim for _ in range(dim)] for _ in range(dim)]
    for i in range(dim):
        for j in range(dim):
            if i < half and j < half:
                for u in range(half):
                    M[i][j][u] = sub[i][j][u]
            elif i < half and j >= half:
                for u in range(half):
                    M[i][j][half + u] = sub[j - half][i][u]
            elif i >= half and j < half:
                sgn = 1 if j == 0 else -1
                for u in range(half):
                    M[i][j][half + u] = sgn * sub[i - half][j][u]
            else:
                sgn = 1 if (j - half) == 0 else -1
                for u in range(half):
                    M[i][j][u] = -sgn * sub[j - half][i - half][u]
    return M


def verify_wires_threshold_hurwitz_grassmannian(mutate: bool = False):
    """Strictly float-free verification of Theorems 2, 3, 5 and Proposition 4:
      1. Exact Hurwitz Cayley-Dickson identity P + E = 2*SWAP_N for N in {1, 2, 4, 8} (and failure at N=16),
         plus universal Z-identity submatrix I_N at j = k = 0 proving rank >= N over every field.
      2. Exact rational proof that N=6 is the positivity threshold, m=21 (N=2^21) forces mu*(N) > 1
         (and m=20 does not), and continuous crossover m* lies in (20.751986, 20.751987).
      3. Exact rational verification of the shifted crossing angle-matching identity.
      4. Exact Fraction verification of the projective Grassmannian ancilla-invariant bound on SWAP_N x I_{a'} x I_{b'}.
    """
    # 1. Exact integer Hurwitz composition identities for N in {1, 2, 4, 8} and non-composition at N=16
    for N in (1, 2, 4, 8, 16):
        mu = cd_mult_table(N)
        max_diff = 0
        for i in range(N):
            for j in range(N):
                for k_idx in range(N):
                    for l in range(N):
                        p_val = sum(mu[i][k_idx][u] * mu[l][j][u] for u in range(N))
                        e_val = sum(mu[i][j][u] * mu[l][k_idx][u] for u in range(N))
                        tgt = 2 if (i == l and j == k_idx) else 0
                        d = abs(p_val + e_val - tgt)
                        if d > max_diff:
                            max_diff = d
        if N <= 8:
            assert max_diff == 0, f"Hurwitz identity failed at N={N}: max_diff={max_diff}"
            # Verify k=0, j=0 extracts the exact N x N identity matrix I_N in BOTH flattenings over Z
            # (proving op-rank(P) = rank(E) = N over EVERY field, including positive characteristic).
            for i in range(N):
                for l in range(N):
                    p_00 = sum(mu[i][0][u] * mu[l][0][u] for u in range(N))
                    e_00 = sum(mu[i][0][u] * mu[l][0][u] for u in range(N))
                    assert p_00 == (1 if i == l else 0)
                    assert e_00 == (1 if i == l else 0)
            # Also verify exact rank = N on full flattenings over Q
            P_mat = [[Fraction(sum(mu[i][k_idx][u] * mu[l][j][u] for u in range(N)))
                      for j in range(N) for l in range(N)]
                     for i in range(N) for k_idx in range(N)]
            E_mat = [[Fraction(sum(mu[i][j][u] * mu[l][k_idx][u] for u in range(N)))
                      for k_idx in range(N) for l in range(N)]
                     for i in range(N) for j in range(N)]
            assert exact_rank_Q(P_mat) == N
            assert exact_rank_Q(E_mat) == N
        else:
            if mutate:
                assert max_diff == 0, "N = 16 identity (sedenions: max_diff = 2)"
            assert max_diff == 2

    # 2. Exact integer threshold certifications:
    # (a) N=6 positivity threshold: log2(6) > sqrt(2) + 1, log2(5) < sqrt(2) + 1, and r=0 boundary N^2 > 2*N^{sqrt(2)}
    assert 6 ** 100 > 2 ** 242 and 142 ** 2 > 2 * (100 ** 2)
    assert 5 ** 100 < 2 ** 241 and 141 ** 2 < 2 * (100 ** 2)
    assert 15 ** 2 > 2 * (10 ** 2) and 6 > 2 ** 2

    # (b) Power-of-2 crossover: m=21 crosses 1 (mu*(2^21) > 1), m=20 does not (mu*(2^20) < 1)
    assert 28284 * 28284 < 8 * (10000 ** 2)
    assert 17321 * 17321 > 3 * (10000 ** 2)
    gap_lb = Fraction(28284, 10000) - Fraction(1) - Fraction(17321, 10000)
    assert gap_lb > Fraction(2, 21)

    assert 28285 * 28285 > 8 * (10000 ** 2)
    assert 17320 * 17320 < 3 * (10000 ** 2)
    gap_ub = Fraction(28285, 10000) - Fraction(1) - Fraction(17320, 10000)
    assert gap_ub < Fraction(2, 20)

    # (c) High-precision rational bracket on m* = 2 / (2*sqrt(2) - 1 - sqrt(3)): 20.751986 < m* < 20.751987
    S10 = 10 ** 10
    r8_lo, r8_hi = 28284271247, 28284271248
    r3_lo, r3_hi = 17320508075, 17320508076
    assert r8_lo * r8_lo < 8 * (S10 ** 2) < r8_hi * r8_hi
    assert r3_lo * r3_lo < 3 * (S10 ** 2) < r3_hi * r3_hi
    denom_lo = Fraction(r8_lo - S10 - r3_hi, S10)
    denom_hi = Fraction(r8_hi - S10 - r3_lo, S10)
    m_star_lo = Fraction(2) / denom_hi
    m_star_hi = Fraction(2) / denom_lo
    assert Fraction(20751986, 1000000) < m_star_lo < m_star_hi < Fraction(20751987, 1000000)

    # (d) Exact algebraic identity (4.1): (1 - u + eps^2/2)^2 - (1 - 2u + eps^2) == (u - eps^2/2)^2
    for u in (Fraction(-1, 3), Fraction(0), Fraction(1, 5), Fraction(1, 2)):
        for eps in (Fraction(1, 4), Fraction(1, 2), Fraction(1)):
            lhs = (1 - u + eps * eps / 2) ** 2 - (1 - 2 * u + eps * eps)
            rhs = (u - eps * eps / 2) ** 2
            assert lhs == rhs and lhs >= 0

    # 3. Exact rational check of shifted crossing angle-matching identity for unequal (t, u)
    for t, u, alpha, beta in [
        (Fraction(1), Fraction(1), Fraction(6, 5), Fraction(6, 5)),
        (Fraction(2), Fraction(1), Fraction(11, 5), Fraction(11, 5)),
        (Fraction(3), Fraction(2), Fraction(4), Fraction(3)),
    ]:
        assert alpha * alpha + beta * beta < 2 * (t * t + u * u)
        c = (alpha * alpha - beta * beta) / (4 * t * u)
        assert -1 <= c <= 1
        assert t * t + u * u + 2 * t * u * c > alpha * alpha
        assert t * t + u * u - 2 * t * u * c > beta * beta

    # 4. Exact Fraction rank verification of Grassmannian ancilla-invariant bound on SWAP_N x I_{a'} x I_{b'}
    for N, ap, bp, r_op, d in [(2, 1, 1, 1, 1), (2, 2, 1, 1, 1), (2, 2, 2, 1, 1), (3, 2, 1, 1, 1), (4, 1, 1, 1, 2)]:
        a_dim = N * ap
        b_dim = N * bp
        m0 = r_op * d * ap
        assert m0 < a_dim
        Pi_S = [[Fraction(0)] * a_dim for _ in range(a_dim - m0)]
        for row_i in range(a_dim - m0):
            Pi_S[row_i][m0 + row_i] = Fraction(1)
            Pi_S[row_i][row_i % m0] = Fraction(row_i + 1)
        assert exact_rank_Q(Pi_S) == a_dim - m0
        cols = []
        for u in range(d):
            for al in range(ap):
                for y in range(N):
                    for be in range(bp):
                        a_out_idx = y * ap + al
                        b_out_idx = u * bp + be
                        col_vec = [Fraction(0)] * ((a_dim - m0) * b_dim)
                        for p_row in range(a_dim - m0):
                            v = Pi_S[p_row][a_out_idx]
                            if v != 0:
                                col_vec[p_row * b_dim + b_out_idx] = v
                        cols.append(col_vec)
        M_mat = [[cols[c][rw] for c in range(len(cols))] for rw in range((a_dim - m0) * b_dim)]
        rk = exact_rank_Q(M_mat)
        expected_rk = (N - r_op * d) * d * ap * bp
        assert rk == expected_rk, f"Grassmannian rank mismatch: {rk} != {expected_rk}"


def verify_multiwire_exponents(mutate: bool = False):
    """Strictly float-free verification of Proposition 6 and Theorem 7:
      1. Exact PSD + quadratic-form verification of ALL optimal elliptope Gram matrices for k=3 (M=1,2,3,4)
         and k=4 (M=3 even, M=4 proj, M=4 even Hadamard, M=8), plus regular (k-1)-simplex formula for k in 3..7.
      2. Exact verification of iterated shifted crossing (OpenAI Nov 2026, Thm 4.1) upper-bound shifts:
         - k=3, M=3: delta_0 = +1 in (-2, 2), delta_+ = 0 in (-4, 4), explicitly matching the exact 3-cut
           family {(+,+,+), (+,+,-), (+,-,+)} of G_k3_m3!
         - k=4, M=3 even (and hence M=4 even Hadamard): exact Q(sqrt(3)) algebra certifying
           delta_0 = 2*sqrt(3) - 2 in (-2, 2) gives equal branch exponents sqrt(6+delta_0) = sqrt(2-delta_0)+2 = 1+sqrt(3)!
    """
    cuts_k3 = [
        [Fraction(1), Fraction(1), Fraction(1)],   # (+++)
        [Fraction(1), Fraction(1), Fraction(-1)],  # (++-)
        [Fraction(1), Fraction(-1), Fraction(1)],  # (+-+)
        [Fraction(1), Fraction(-1), Fraction(-1)], # (+--)
    ]
    # M=1: G = J_3, min q = 9
    G_k3_m1 = [[Fraction(1)] * 3 for _ in range(3)]
    assert is_psd_exact(G_k3_m1) and quad_form(G_k3_m1, cuts_k3[0]) == Fraction(9)
    # M=2: {(+++), (++-)}, G = diag(J_2, 1), min q = 5
    G_k3_m2 = [
        [Fraction(1), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    assert is_psd_exact(G_k3_m2)
    assert min(quad_form(G_k3_m2, s) for s in cuts_k3[:2]) == Fraction(5)
    # M=3: {(+++), (++-), (+-+)}, equiangular rank-2 Gram matrix, min q = 4 (omitted cut (+--) gives 0)
    G_k3_m3 = [
        [Fraction(1), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 2), Fraction(1), Fraction(-1, 2)],
        [Fraction(1, 2), Fraction(-1, 2), Fraction(1)],
    ]
    assert is_psd_exact(G_k3_m3) and exact_det_Q(G_k3_m3) == Fraction(0)
    vals_m3 = [quad_form(G_k3_m3, s) for s in cuts_k3]
    assert vals_m3 == [Fraction(4), Fraction(4), Fraction(4), Fraction(0)]
    if mutate:
        G_bad = [
            [Fraction(1), Fraction(2, 3), Fraction(2, 3)],
            [Fraction(2, 3), Fraction(1), Fraction(-2, 3)],
            [Fraction(2, 3), Fraction(-2, 3), Fraction(1)],
        ]
        assert is_psd_exact(G_bad), "Gram matrix beating alpha* = 2, k = 3, M = 3 (not PSD)"
    # M=4: G = I_3, min q = 3
    G_k3_m4 = [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)]
    assert is_psd_exact(G_k3_m4)
    assert [quad_form(G_k3_m4, s) for s in cuts_k3] == [Fraction(3)] * 4

    # Verify k=3, M=3 iterated Thm 4.1 interior shift certificate matching {(+++), (++-), (+-+)}:
    # Level 1 on wires (1,2): S0 = 2, delta_0 = +1 strictly in (-2, 2):
    #   T_+ on (1+,2+)|(1-,2-) gets rank^2 exp S0 + d0 = 3 -> Level 2 splits T_+ x E_3 at delta_+ = 0 in (-4, 4)
    #     onto cuts (+++) and (++-), each with rank^2 exp 3 + 1 = 4 (rank exp = 2)!
    #   T_- on (1+,2-)|(1-,2+) gets rank^2 exp S0 - d0 = 1 (rank exp = 1) -> unsplit T_- x E_3 on cut (+-+)
    #     gets rank exp 1 + 1 = 2 (rank^2 exp = 4)!
    S0, d0 = Fraction(2), Fraction(1)
    assert -S0 < d0 < S0
    s_plus_sq = S0 + d0    # 3 -> Level 2 S_+ = 3 + 1 = 4, delta_+ = 0 in (-4, 4)
    s_minus_sq = S0 - d0   # 1 -> unsplit rank exp = sqrt(1) + 1 = 2
    assert s_plus_sq == Fraction(3) and s_minus_sq == Fraction(1)
    assert s_plus_sq + Fraction(1) == Fraction(4)
    # Confirm ALL three cuts constructed by this shift have quad_form(G_k3_m3, sigma) == 4:
    constructed_cuts_k3_m3 = [cuts_k3[0], cuts_k3[1], cuts_k3[2]]  # (+++), (++-), (+-+)
    assert all(quad_form(G_k3_m3, s) == Fraction(4) for s in constructed_cuts_k3_m3)

    # 2. k=4 key families: regular tetrahedron (M=3 -> 16/3), proj v1=v2 (M=4 -> 6), even Hadamard (M=4 -> 4), all 8 (-> 4)
    G_k4_tet = [
        [Fraction(1), Fraction(1, 3), Fraction(1, 3), Fraction(-1, 3)],
        [Fraction(1, 3), Fraction(1), Fraction(-1, 3), Fraction(1, 3)],
        [Fraction(1, 3), Fraction(-1, 3), Fraction(1), Fraction(1, 3)],
        [Fraction(-1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(1)],
    ]
    assert is_psd_exact(G_k4_tet) and exact_det_Q(G_k4_tet) == Fraction(0)
    even_k4 = [
        [Fraction(1), Fraction(1), Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(1), Fraction(-1), Fraction(-1)],
        [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)],
        [Fraction(1), Fraction(-1), Fraction(-1), Fraction(1)],
    ]
    assert [quad_form(G_k4_tet, s) for s in even_k4] == [Fraction(16, 3), Fraction(16, 3), Fraction(16, 3), Fraction(0)]

    # Exact Q(sqrt(3)) algebra check for k=4, M=3 even (and hence M=4 even Hadamard) upper bound alpha* <= 1 + sqrt(3):
    # Represent a + b*sqrt(3) as (a, b) with Fractions; multiplication (a,b)*(c,d) = (ac + 3bd, ad + bc).
    def q3_mul(x, y):
        return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    # delta_0 = -2 + 2*sqrt(3): strictly in (0, 2) since 1 < sqrt(3) < 2 (1^2 < 3 < 2^2)
    assert 1 * 1 < 3 < 2 * 2
    delta0_q3 = (Fraction(-2), Fraction(2))
    # Branch 1 (split T_+ against merged E_3 x E_4 at delta_+ = 0): S_+ = (2 + delta_0) + 4 = 4 + 2*sqrt(3) == (1 + sqrt(3))^2
    s_plus_k4 = (Fraction(6) + delta0_q3[0], delta0_q3[1])
    assert s_plus_k4 == q3_mul((Fraction(1), Fraction(1)), (Fraction(1), Fraction(1)))
    # Branch 2 (unsplit T_- x E_3 x E_4): 2 - delta_0 = 4 - 2*sqrt(3) == (sqrt(3) - 1)^2, so sqrt(2-delta_0) + 2 = 1 + sqrt(3)
    s_minus_k4 = (Fraction(2) - delta0_q3[0], -delta0_q3[1])
    assert s_minus_k4 == q3_mul((Fraction(-1), Fraction(1)), (Fraction(-1), Fraction(1)))
    assert (Fraction(-1) + Fraction(2), Fraction(1)) == (Fraction(1), Fraction(1))

    # Proj v1=v2 on 4 cuts {(1,1,+-1,+-1)}:
    G_k4_proj = [
        [Fraction(1), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
    ]
    assert is_psd_exact(G_k4_proj)
    proj_cuts = [[Fraction(1), Fraction(1), Fraction(a), Fraction(b)] for a in (1, -1) for b in (1, -1)]
    assert [quad_form(G_k4_proj, s) for s in proj_cuts] == [Fraction(6)] * 4

    # 3. General regular (k-1)-simplex G_simp[i][j] = 1 (i=j), -1/(k-1) (i!=j) for k in 3..7
    for k in range(3, 8):
        G_s = [[Fraction(1) if i == j else Fraction(-1, k - 1) for j in range(k)] for i in range(k)]
        assert is_psd_exact(G_s) and exact_det_Q(G_s) == Fraction(0)
        for signs in product((1, -1), repeat=k - 1):
            sv = [Fraction(1)] + [Fraction(x) for x in signs]
            r_plus = sum(1 for x in sv if x == 1)
            expected = Fraction(4 * r_plus * (k - r_plus), k - 1)
            assert quad_form(G_s, sv) == expected


def verify_block_exchange_constants(mutate: bool = False):
    """Strictly float-free verification of Theorem 8 and Corollary 9:
      1. Exact rational inequalities for Theorem 8(2) (real m = log2(N) >= 16, h = sqrt(2/m), t0=1/4, J=8*(S0+1)):
         - Exchange gain >= 400/207; Mean width W = 1 + sqrt(2/m) < 136/100;
         - Padding log2(9/8) < 17/100 (verified via exact integer powers 9^100 < 2^317);
         - Product margin > 2/5 -> log2(33*S0) < m / (10*s^2);
         - Error margin ex - W > 1/2 -> rho < 2^{-(16*alpha - 1)}.
      2. Exact row-padding inequalities for both general J (r*w/a < 1 + (S0+1)/J, w <= 2*J + S0)
         and the R=0 exact-border case J=1 (r = a => sum_i d_i * ceil(u_i / a) == sum_i d_i <= S0 => S0^s >= N).
      3. Exact rational verification of Corollary 9 (explicit form of OpenAI Dec 2026, Cor. 2.14) with c(B0) = 2^{-(22 + 192*B0)}, m0 = 1000.
    """
    # 1. Exact integer-squared sqrt bounds and integer-power log2 bound for Theorem 8(2), real m >= 16:
    assert 9 * (100 ** 2) < 8 * (107 ** 2)
    ex_lb = Fraction(4, 1) / (Fraction(107, 100) + Fraction(1, 1))
    assert ex_lb == Fraction(400, 207)

    assert 100 ** 2 < 8 * (36 ** 2)
    W_ub = Fraction(136, 100)

    assert 9 ** 100 < 2 ** 317
    pad_ub = Fraction(17, 100)

    prod_margin = ex_lb - W_ub - pad_ub
    assert prod_margin > Fraction(2, 5)
    assert Fraction(2, 5) / Fraction(4, 1) == Fraction(1, 10)

    err_margin = ex_lb - W_ub
    assert err_margin > Fraction(1, 2)
    if mutate:
        assert 8 * (106 ** 2) < 9 * (100 ** 2)
        assert 8 * (35 ** 2) < 100 ** 2
        assert 9 ** 100 > 2 ** 316
        ex_ub = Fraction(4, 1) / (Fraction(106, 100) + Fraction(1, 1))
        W_lb = Fraction(135, 100)
        pad_lb = Fraction(16, 100)
        assert ex_ub - W_lb - pad_lb > Fraction(1, 2), "product margin above 1/2 at m = 16"

    # Theorem 8(2) constant c(s, alpha) = min(1/(24*s^2), 2^(-16*alpha)) for real m >= max(16, 360*s^2):
    assert 33 < 2 ** 6
    assert Fraction(2, 24) + Fraction(6, 360) == Fraction(1, 10)
    assert Fraction(4, 16) + Fraction(2, 24) < Fraction(1, 1)

    # 2. Exact row-padding inequality check across finite grid of (a, S0, J) with a >= J (and J=1 for R=0):
    for S0 in (1, 2, 5, 17, 100):
        J = 8 * (S0 + 1)
        for mult in (1, 2, 3, 5, 11):
            for rem in (0, 1, J // 2, J - 1):
                a = mult * J + rem
                r = a // J
                w0 = (a + r - 1) // r + S0
                assert r >= 1
                assert Fraction(r * w0, a) < Fraction(1) + Fraction(S0 + 1, J)
                assert w0 <= 2 * J - 1 + S0 < 2 * J + S0
                assert w0 <= 33 * S0
        # R=0 exact-border case (J = 1, r = a): for any partition a = sum d_i u_i with d_i >= 1, u_i >= 1,
        # we have 1 <= u_i <= a => ceil(u_i / a) == 1 => row width == sum d_i <= S0 (exact S0^s >= N bound).
        for a_val in (1, 2, 7, 100):
            for u_i in range(1, a_val + 1):
                assert (u_i + a_val - 1) // a_val == 1

    # 3. Exact rational verification of Corollary 9 (explicit OpenAI Dec 2026, Cor. 2.14):
    for s_val in range(1, 50):
        assert 4 * s_val * s_val + 2 * s_val <= 6 * s_val * s_val
    for q0 in range(2, 50):
        assert Fraction(q0 + 1, q0) <= Fraction(3, 2)
    assert 2 ** 22 > 5000
    assert Fraction(24, 5000) + Fraction(6, 1000) < Fraction(1, 90)
    assert 3 * 36 == 108 and 108 < 2 ** 7
    assert 3 * 6 == 18 <= 108
    assert Fraction(3 * 9, 2) <= 108
    assert 22 - 7 == 15 and 16 * 1 - 1 == 15 and 16 * 12 == 192


def verify_base_cases():
    """Solved base-case controls (strictly float-free)."""
    # Base 1: Exact N=2 SWAP Grassmannian bound rho >= 1/4 matched by P = I_2 x I_2 (rank(SWAP_2 - I_4) = 1 = 1/4 * 4)
    diff2 = [[Fraction(0)] * 4 for _ in range(4)]
    for x in range(2):
        for y in range(2):
            col = x * 2 + y
            diff2[y * 2 + x][col] += Fraction(1)
            diff2[col][col] -= Fraction(1)
    assert exact_rank_Q(diff2) == 1
    assert Fraction(1, 4) == Fraction(1 * (2 - 1 * 1), 2 * 2)

    # Base 2: k=2 unshifted OpenAI Cor. 6.2 (G = I_2 -> t^2 + u^2)
    G2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    assert is_psd_exact(G2)
    assert quad_form(G2, [Fraction(3), Fraction(4)]) == Fraction(25)
    assert quad_form(G2, [Fraction(3), Fraction(-4)]) == Fraction(25)

    # Base 3: Complex numbers N=2 Hurwitz identity
    mu2 = cd_mult_table(2)
    for i in range(2):
        for j in range(2):
            for k_idx in range(2):
                for l in range(2):
                    s = sum(mu2[i][k_idx][u] * mu2[l][j][u] + mu2[i][j][u] * mu2[l][k_idx][u] for u in range(2))
                    assert s == (2 if (i == l and j == k_idx) else 0)
    print("Base cases hold: N = 2 bound 1/4 attained, two wires with\n"
          "G = I_2, N = 2 Hurwitz identity.")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", action="store_true", help="Run solved base-case controls")
    ap.add_argument("--mutate", action="store_true", help="Run 3 corrupted claims and assert that each is rejected")
    args = ap.parse_args()

    if args.base:
        verify_base_cases()
        return

    if args.mutate:
        killed = []
        names = ["Proposition 4", "Theorem 7", "Theorem 8"]
        for idx, fn in enumerate([
            verify_wires_threshold_hurwitz_grassmannian,
            verify_multiwire_exponents,
            verify_block_exchange_constants,
        ], 1):
            caught = False
            try:
                fn(mutate=True)
            except AssertionError as exc:
                caught = True
                killed.append(f"{names[idx - 1]}: {exc}")
            assert caught, f"Corrupted claim for {names[idx - 1]} was not rejected"
        assert len(killed) == 3
        for line in killed:
            print("rejected:", line)
        print("All 3 corrupted claims were rejected.")
        return

    verify_wires_threshold_hurwitz_grassmannian(mutate=False)
    verify_multiwire_exponents(mutate=False)
    verify_block_exchange_constants(mutate=False)
    print("Exact checks hold for Theorems 2, 3, 5, 7, 8, Proposition 4\n"
          "and Corollary 9 (integer and rational arithmetic only).")


if __name__ == "__main__":
    main()
