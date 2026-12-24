"""
Independent stress checks for the paper
  "Assuming OpenAI preprints, splitting the swap of k^N (x) k^N across two cuts
   needs total border rank above 2N for N >= 1,765,918" (three hypotheses O1-O3
   taken from two OpenAI preprints).

No code is shared with check.py. Every primitive (Cayley-Dickson multiplication by
recursive doubling, a pivoted LDL^T test for positive semidefiniteness, Gaussian
elimination modulo p, series bounds for logarithms) is implemented here again.

Coverage:
  1. Theorem 5 on small instances: 175 random F_5 and 240 F_2 perturbations of
     SWAP_N (x) I_a' (x) I_b' by operators of operator rank r, and a divergent 1/eps
     family over Q; Hurwitz identities and exact ranks over F_2, F_3, F_5, F_7, and the
     collapse of the identity modulo 2.
  2. Theorem 7: primal Gram matrices and dual certificates for all 15 nonempty k = 3
     cut families and the k = 4 cases, with an LDL^T test.
  3. Theorem 3: 60-digit decimal check of N* = 1,765,918; Corollary 9: the real
     non-integer m = 1024 log2(3); the s = 2, S_0 = 2, N = 4 witness for S_0^s = N;
     a floating-point concavity grid (sanity check only); 5 corrupted claims rejected.
  4. Exact rational certificate 1,765,917 < 2^(m*) < 1,765,918 (series bounds for ln),
     so N* = 1,765,918 holds in exact arithmetic; the region R(t, u) of Theorem 2
     on a rational grid (the condition min >= |t - u| is implied by the others; the
     shift interval used for sufficiency is nonempty and inside (-S, S)); and the
     comparison of Theorem 5 with the all-field bounds of Bulgaru for N <= 40.
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import decimal
import math
import random
from fractions import Fraction
from itertools import combinations, product


# --- Independent algebraic primitives (no imports from check.py) ---

def indep_mod_rank(mat: list[list[int]], p: int) -> int:
    m = len(mat)
    n = len(mat[0])
    A = [[x % p for x in row] for row in mat]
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
        inv_pv = pow(A[rk][col], -1, p)
        row_rk = [(x * inv_pv) % p for x in A[rk]]
        A[rk] = row_rk
        for r in range(rk + 1, m):
            f = A[r][col]
            if f != 0:
                Ar = A[r]
                for c in range(col, n):
                    Ar[c] = (Ar[c] - f * row_rk[c]) % p
        rk += 1
    return rk


def indep_rank_Q(mat: list[list[Fraction]]) -> int:
    m = len(mat)
    n = len(mat[0])
    A = [list(row) for row in mat]
    rk = 0
    for col in range(n):
        piv = next((r for r in range(rk, m) if A[r][col] != 0), -1)
        if piv == -1:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv_p = Fraction(1) / A[rk][col]
        row_rk = [v * inv_p for v in A[rk]]
        A[rk] = row_rk
        for r in range(rk + 1, m):
            f = A[r][col]
            if f != 0:
                for c in range(col, n):
                    A[r][c] -= f * row_rk[c]
        rk += 1
    return rk


def indep_is_psd_ldlt(M: list[list[Fraction]]) -> bool:
    """Exact rational PSD test via symmetric diagonal-pivoting Schur complement (independent of Sylvester minors)."""
    n = len(M)
    A = [list(row) for row in M]
    for i in range(n):
        for j in range(n):
            if A[i][j] != A[j][i]:
                return False
    for k in range(n):
        # Find maximum diagonal entry among k..n-1
        piv = max(range(k, n), key=lambda idx: A[idx][idx])
        if A[piv][piv] < 0:
            return False
        if A[piv][piv] == 0:
            # All remaining diagonals are 0; PSD iff the entire remaining block is 0
            for i in range(k, n):
                for j in range(k, n):
                    if A[i][j] != 0:
                        return False
            return True
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for r in range(n):
                A[r][k], A[r][piv] = A[r][piv], A[r][k]
        d = A[k][k]
        for i in range(k + 1, n):
            lik = A[i][k]
            if lik != 0:
                for j in range(i, n):
                    val = A[i][j] - lik * A[j][k] / d
                    A[i][j] = val
                    A[j][i] = val
    return True


def indep_quad(G: list[list[Fraction]], v: list[Fraction]) -> Fraction:
    return sum(v[i] * G[i][j] * v[j] for i in range(len(v)) for j in range(len(v)))


def indep_cd_product(dim: int, a: list[int], b: list[int]) -> list[int]:
    """Independent recursive Cayley-Dickson vector product (a, b) -> (ac - d*b, da + bc*)."""
    if dim == 1:
        return [a[0] * b[0]]
    h = dim // 2
    p, q = a[:h], a[h:]
    r, s = b[:h], b[h:]

    def conj(x: list[int]) -> list[int]:
        return [x[0]] + [-v for v in x[1:]]

    pr = indep_cd_product(h, p, r)
    sq = indep_cd_product(h, conj(s), q)
    sp = indep_cd_product(h, s, p)
    qr = indep_cd_product(h, q, conj(r))
    return [pr[i] - sq[i] for i in range(h)] + [sp[i] + qr[i] for i in range(h)]


def indep_cd_table(dim: int) -> list[list[list[int]]]:
    basis = [[1 if j == i else 0 for j in range(dim)] for i in range(dim)]
    return [[indep_cd_product(dim, basis[i], basis[j]) for j in range(dim)] for i in range(dim)]


# --- Stress Test 1: Grassmannian (F_5, F_2, diverging border Q) + Hurwitz (F_2, F_3, F_5, F_7) ---

def stress_1_grassmannian_and_hurwitz():
    rng = random.Random(20261223)

    # 1a. 175 random F_5 Grassmannian ancilla trials (7 tuples x 25 trials)
    for N, ap, bp, r_op in [(2, 1, 1, 1), (2, 2, 1, 1), (2, 2, 2, 1), (3, 1, 1, 1), (3, 2, 1, 1), (4, 1, 1, 1), (4, 1, 1, 2)]:
        a_dim, b_dim = N * ap, N * bp
        ab = a_dim * b_dim
        T = [[0] * ab for _ in range(ab)]
        for x in range(N):
            for al in range(ap):
                for y in range(N):
                    for be in range(bp):
                        T[(y * ap + al) * b_dim + (x * bp + be)][(x * ap + al) * b_dim + (y * bp + be)] = 1
        lb = max(d * (N - r_op * d) for d in range(1, N // r_op + 1)) * ap * bp
        for _ in range(25):
            M = [list(row) for row in T]
            for _t in range(r_op):
                X = [[rng.randrange(5) for _ in range(a_dim)] for _ in range(a_dim)]
                Y = [[rng.randrange(5) for _ in range(b_dim)] for _ in range(b_dim)]
                for i in range(a_dim):
                    for j in range(a_dim):
                        xij = X[i][j]
                        if xij:
                            for u in range(b_dim):
                                row = i * b_dim + u
                                for v in range(b_dim):
                                    yuv = Y[u][v]
                                    if yuv:
                                        M[row][j * b_dim + v] = (M[row][j * b_dim + v] - xij * yuv) % 5
            assert indep_mod_rank(M, 5) >= lb

    # 1b. 240 structured + random F_2 (characteristic 2) Grassmannian ancilla trials (6 tuples x 40 trials)
    for N, ap, bp, r_op in [(2, 1, 1, 1), (2, 2, 2, 1), (3, 2, 1, 1), (3, 1, 2, 2), (4, 1, 1, 1), (4, 1, 1, 2)]:
        a_dim, b_dim = N * ap, N * bp
        ab = a_dim * b_dim
        T = [[0] * ab for _ in range(ab)]
        for x in range(N):
            for al in range(ap):
                for y in range(N):
                    for be in range(bp):
                        T[(y * ap + al) * b_dim + (x * bp + be)][(x * ap + al) * b_dim + (y * bp + be)] = 1
        lb = max(d * (N - r_op * d) for d in range(1, N // r_op + 1)) * ap * bp
        for trial in range(40):
            M = [list(row) for row in T]
            for t_idx in range(r_op):
                if trial == 0 and t_idx == 0:
                    # Identity perturbation I_A kron I_B (tight at N=2, r=1)
                    X = [[1 if i == j else 0 for j in range(a_dim)] for i in range(a_dim)]
                    Y = [[1 if i == j else 0 for j in range(b_dim)] for i in range(b_dim)]
                elif trial < 10:
                    # Upper-triangular matrices over F_2
                    X = [[rng.randrange(2) if i <= j else 0 for j in range(a_dim)] for i in range(a_dim)]
                    Y = [[rng.randrange(2) if i <= j else 0 for j in range(b_dim)] for i in range(b_dim)]
                else:
                    X = [[rng.randrange(2) for _ in range(a_dim)] for _ in range(a_dim)]
                    Y = [[rng.randrange(2) for _ in range(b_dim)] for _ in range(b_dim)]
                for i in range(a_dim):
                    for j in range(a_dim):
                        if X[i][j]:
                            for u in range(b_dim):
                                row = i * b_dim + u
                                for v in range(b_dim):
                                    if Y[u][v]:
                                        M[row][j * b_dim + v] ^= 1
            rk = indep_mod_rank(M, 2)
            assert rk >= lb
            if N == 2 and r_op == 1 and trial == 0:
                assert rk == ap * bp == lb

    # 1c. Diverging 1/eps border sequence over Q: P(eps) = (1/eps)(I + eps X) kron (I + eps Y) - (1/eps)(I kron I)
    # has op-rank <= 2 for all eps != 0, and converges as eps -> 0 to P_0 = X kron I + I kron Y (op-rank 2).
    for N, ap, bp in [(3, 2, 1), (4, 1, 1)]:
        a_dim, b_dim = N * ap, N * bp
        ab = a_dim * b_dim
        T_Q = [[Fraction(0)] * ab for _ in range(ab)]
        for x in range(N):
            for al in range(ap):
                for y in range(N):
                    for be in range(bp):
                        T_Q[(y * ap + al) * b_dim + (x * bp + be)][(x * ap + al) * b_dim + (y * bp + be)] = Fraction(1)
        X = [[Fraction(rng.randint(-2, 2)) for _ in range(a_dim)] for _ in range(a_dim)]
        Y = [[Fraction(rng.randint(-2, 2)) for _ in range(b_dim)] for _ in range(b_dim)]
        lb = max(d * (N - 2 * d) for d in range(1, N // 2 + 1)) * ap * bp
        for eps in (Fraction(1, 10000), Fraction(0)):
            M = [list(row) for row in T_Q]
            for i in range(a_dim):
                for j in range(a_dim):
                    for u in range(b_dim):
                        row = i * b_dim + u
                        for v in range(b_dim):
                            # P(eps) = X kron I + I kron Y + eps*(X kron Y)
                            p_val = (X[i][j] if u == v else Fraction(0)) + (Y[u][v] if i == j else Fraction(0)) + eps * X[i][j] * Y[u][v]
                            if p_val != 0:
                                M[row][j * b_dim + v] -= p_val
            assert indep_rank_Q(M) >= lb

    # 1d. Hurwitz Cayley-Dickson across F_2, F_3, F_5, F_7 (identity + exact flattening ranks == N + non-vacuous char-2 boundary)
    for N in (1, 2, 4, 8):
        mu = indep_cd_table(N)
        P_int = [[sum(mu[i][k_idx][u] * mu[l][j][u] for u in range(N)) for j in range(N) for l in range(N)]
                 for i in range(N) for k_idx in range(N)]
        E_int = [[sum(mu[i][j][u] * mu[l][k_idx][u] for u in range(N)) for k_idx in range(N) for l in range(N)]
                 for i in range(N) for j in range(N)]
        for p in (2, 3, 5, 7):
            assert indep_mod_rank(P_int, p) == N
            assert indep_mod_rank(E_int, p) == N
        for p_odd in (3, 5, 7):
            inv2 = pow(2, -1, p_odd)
            for i in range(N):
                for j in range(N):
                    for k_idx in range(N):
                        for l in range(N):
                            val = (inv2 * (P_int[i * N + k_idx][j * N + l] + E_int[i * N + j][k_idx * N + l])) % p_odd
                            assert val == (1 if (i == l and j == k_idx) else 0)
        # Non-vacuous char-2 check across ALL N^4 tuples: P + E == 0 (mod 2) everywhere while SWAP_N has N^2 ones (mod 2)
        swap_ones = 0
        for i in range(N):
            for j in range(N):
                for k_idx in range(N):
                    for l in range(N):
                        assert (P_int[i * N + k_idx][j * N + l] + E_int[i * N + j][k_idx * N + l]) % 2 == 0
                        if i == l and j == k_idx:
                            swap_ones += 1
        assert swap_ones == N * N
    print("Theorem 5 instances: 175 F_5 trials, 240 F_2 trials and the\n"
          "divergent family over Q respect the bound.\n"
          "Hurwitz ranks equal N over F_2, F_3, F_5, F_7.")


# --- Stress Test 2: Exact rational SDP strong-duality certificates (all 15 k=3 families + all k=4 cases) ---

def stress_2_dual_sdp_optimality_certificates():
    def check_primal_dual(cuts, G, mu, D_diag, val):
        k = len(cuts[0])
        assert indep_is_psd_ldlt(G), "Primal G not PSD (LDL^T)"
        assert all(G[i][i] == Fraction(1) for i in range(k))
        assert min(indep_quad(G, s) for s in cuts) == val
        assert sum(mu) == Fraction(1) and all(w >= 0 for w in mu)
        assert sum(D_diag) == val
        M_mu = [[sum(w * s[i] * s[j] for s, w in zip(cuts, mu)) for j in range(k)] for i in range(k)]
        diff = [[(D_diag[i] if i == j else Fraction(0)) - M_mu[i][j] for j in range(k)] for i in range(k)]
        assert indep_is_psd_ldlt(diff), f"Dual certificate D - M_mu NOT PSD for val={val}!"

    # Exhaustive check of ALL 15 nonempty subsets of k=3 cuts {+1} x {+1, -1}^2!
    all_k3 = [[Fraction(1), Fraction(a), Fraction(b)] for a in (1, -1) for b in (1, -1)]
    expected_by_size = {1: Fraction(9), 2: Fraction(5), 3: Fraction(4), 4: Fraction(3)}
    checked_subsets = 0
    for M_sz in (1, 2, 3, 4):
        for subset in combinations(all_k3, M_sz):
            cuts = list(subset)
            val = expected_by_size[M_sz]
            if M_sz == 1:
                s0 = cuts[0]
                G = [[s0[i] * s0[j] for j in range(3)] for i in range(3)]
                check_primal_dual(cuts, G, [Fraction(1)], [Fraction(3)] * 3, val)
            elif M_sz == 2:
                # Two distinct cuts agree on J (size 1 or 2) and disagree on J^c (size 2 or 1);
                # whichever block has size 2 gets rank-1 Gram block, giving 2^2 + 1^2 = 5!
                agree = [j for j in range(3) if cuts[0][j] == cuts[1][j]]
                disagree = [j for j in range(3) if cuts[0][j] != cuts[1][j]]
                assert sorted([len(agree), len(disagree)]) == [1, 2]
                pair = agree if len(agree) == 2 else disagree
                G = [[Fraction(1) if i == j else (cuts[0][i] * cuts[0][j] if (i in pair and j in pair) else Fraction(0))
                      for j in range(3)] for i in range(3)]
                D = [Fraction(2) if i in pair else Fraction(1) for i in range(3)]
                check_primal_dual(cuts, G, [Fraction(1, 2), Fraction(1, 2)], D, val)
            elif M_sz == 3:
                # Omitted cut s_out determines signs of equiangular rank-2 Gram matrix: G_ij = -1/2 * s_out[i]*s_out[j] (i != j)
                s_out = [s for s in all_k3 if s not in cuts][0]
                G = [[Fraction(1) if i == j else Fraction(-1, 2) * s_out[i] * s_out[j] for j in range(3)] for i in range(3)]
                assert indep_quad(G, s_out) == Fraction(0)
                check_primal_dual(cuts, G, [Fraction(1, 3)] * 3, [Fraction(4, 3)] * 3, val)
            else:
                G = [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)]
                check_primal_dual(cuts, G, [Fraction(1, 4)] * 4, [Fraction(1)] * 3, val)
            checked_subsets += 1
    assert checked_subsets == 15

    # k=4 Table 2 cases (M=3 even, M=4 proj, M=4 even Hadamard, M=8 all)
    cuts_k4_m3 = [
        [Fraction(1), Fraction(1), Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(1), Fraction(-1), Fraction(-1)],
        [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)],
    ]
    G_k4_tet = [
        [Fraction(1), Fraction(1, 3), Fraction(1, 3), Fraction(-1, 3)],
        [Fraction(1, 3), Fraction(1), Fraction(-1, 3), Fraction(1, 3)],
        [Fraction(1, 3), Fraction(-1, 3), Fraction(1), Fraction(1, 3)],
        [Fraction(-1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(1)],
    ]
    check_primal_dual(cuts_k4_m3, G_k4_tet, [Fraction(1, 3)] * 3, [Fraction(4, 3)] * 4, Fraction(16, 3))

    even_k4 = cuts_k4_m3 + [[Fraction(1), Fraction(-1), Fraction(-1), Fraction(1)]]
    I4 = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    check_primal_dual(even_k4, I4, [Fraction(1, 4)] * 4, [Fraction(1)] * 4, Fraction(4))

    proj_k4 = [[Fraction(1), Fraction(1), Fraction(a), Fraction(b)] for a in (1, -1) for b in (1, -1)]
    G_k4_proj = [
        [Fraction(1), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
    ]
    check_primal_dual(proj_k4, G_k4_proj, [Fraction(1, 4)] * 4, [Fraction(2), Fraction(2), Fraction(1), Fraction(1)], Fraction(6))

    all_k4 = [[Fraction(1), Fraction(a), Fraction(b), Fraction(c)] for a, b, c in product((1, -1), repeat=3)]
    check_primal_dual(all_k4, I4, [Fraction(1, 8)] * 8, [Fraction(1)] * 4, Fraction(4))
    print("Theorem 7: primal and dual certificates agree for all 15 k = 3\n"
          "cut families and the k = 4 cases.")


# --- Stress Test 3: 60-digit Decimal crossover, sharpness witness, concavity, char-2 non-integer m, and 5 mutations ---

def stress_3_precision_concavity_and_mutations():
    # 60-digit Decimal certification of exact integer threshold N* = 1,765,918
    with decimal.localcontext() as ctx:
        ctx.prec = 60
        D = decimal.Decimal
        s2 = D(2).sqrt()
        s3 = D(3).sqrt()
        ln2 = D(2).ln()
        m_star = D(2) / (D(2) * s2 - D(1) - s3)
        assert D("20.751986") < m_star < D("20.751987")

        def mu_star_dec(N_int: int) -> decimal.Decimal:
            log2N = D(N_int).ln() / ln2
            inv = D(1) / log2N
            return s2 - inv - (D(2) * s2 * inv - inv * inv).sqrt()

        assert mu_star_dec(1765917) < D(1)
        assert mu_star_dec(1765918) > D(1)
        assert mu_star_dec(2 ** 20) < D(1) < mu_star_dec(2 ** 21)

        # Verify Theorem 8(2) -> Corollary 9 with real non-integer m = 1024 * log2(3) (char 2, q0=2, r=3, s=32)
        m_real = D(1024) * (D(3).ln() / ln2)
        assert m_real > D(1000)
        h = (D(2) / m_real).sqrt()
        ex = D(2) * m_real * ((D(1) + h * h).sqrt() - D(1))
        W = D(1) + h
        pad = (D(9) / D(8)).ln() / ln2
        assert ex - W - pad > D("0.4")
        assert ex - W > D("0.5")

    # Floating-point grid sanity check of concavity g''(r) < 0
    for m in (3, 6, 21, 64):
        L = m * math.log(2.0)
        for i in range(1, 100):
            x = math.sqrt(2.0) * i / 100.0
            phi_p = 0.5 * (1.0 - x / math.sqrt(4.0 - x * x))
            phi_pp = -2.0 / ((4.0 - x * x) ** 1.5)
            assert phi_p * (phi_p - 1.0) + phi_pp / L < 0.0

    # 5 independent negative-control mutation attacks
    caught = 0
    try:
        # Mut 1: False claim N = 1,765,917 crosses mu* > 1
        inv = 1.0 / math.log2(1765917)
        mu_lo = math.sqrt(2.0) - inv - math.sqrt(2 * math.sqrt(2.0) * inv - inv * inv)
        assert mu_lo > 1.0
    except AssertionError:
        caught += 1

    try:
        # Mut 2: Non-PSD fake Gram matrix at k=3, M=3
        assert indep_is_psd_ldlt([[Fraction(1), Fraction(2, 3), Fraction(2, 3)],
                                  [Fraction(2, 3), Fraction(1), Fraction(-2, 3)],
                                  [Fraction(2, 3), Fraction(-2, 3), Fraction(1)]])
    except AssertionError:
        caught += 1

    try:
        # Mut 3: false claim that m = 4 satisfies the Theorem 8(2) exchange margin
        h4 = math.sqrt(2.0 / 4.0)
        assert 2 * 4 * (math.sqrt(1 + h4 * h4) - 1) > 1 + h4 + math.log2(9 / 8)
    except AssertionError:
        caught += 1

    try:
        # Mut 4: False claim 3-cut k=3 admits dual D = I_3
        M_m3 = [[Fraction(1), Fraction(1, 3), Fraction(1, 3)],
                [Fraction(1, 3), Fraction(1), Fraction(-1, 3)],
                [Fraction(1, 3), Fraction(-1, 3), Fraction(1)]]
        diff = [[(Fraction(1) if i == j else Fraction(0)) - M_m3[i][j] for j in range(3)] for i in range(3)]
        assert indep_is_psd_ldlt(diff)
    except AssertionError:
        caught += 1

    try:
        # Mut 5: False claim N=16 sedenions satisfy Hurwitz crossing
        mu16 = indep_cd_table(16)
        assert all(sum(mu16[i][k][u] * mu16[l][j][u] + mu16[i][j][u] * mu16[l][k][u] for u in range(16))
                   == (2 if (i == l and j == k) else 0)
                   for i in range(16) for j in range(16) for k in range(16) for l in range(16))
    except AssertionError:
        caught += 1

    # Explicit 16x16 matrix witness of sharpness S_0^s = N at s = 2, S_0 = 2, N = 4 (R = 0):
    # Factor A = k^2 x k^2 (bits a1, a2) and B = k^2 x k^2 (bits b1, b2); basis idx = ((a1*2+a2)*2+b1)*2+b2.
    # B1: block operator on A with single block V1 = k^2 (dim S_0=2, mult u1=2 on a1) swapping a2 <-> b2.
    # L1: local permutation on A swapping a1 <-> a2.
    # B2: same block operator structure (dim S_0=2, mult u1=2 on a1) swapping a2 <-> b1.
    # L2: local permutation on A swapping a1 <-> a2.
    # Check (L2 o B2 o L1 o B1)(a1, a2, b1, b2) = (b1, b2, a1, a2) == SWAP_4!
    for a1 in (0, 1):
        for a2 in (0, 1):
            for b1 in (0, 1):
                for b2 in (0, 1):
                    # B1 swaps a2 <-> b2 (depends on A only via a2, acting identically on each a1-copy)
                    x1, x2, y1, y2 = a1, b2, b1, a2
                    # L1 locally swaps a1 <-> a2 on A
                    x1, x2 = x2, x1
                    # B2 swaps a2 <-> b1 (single block V1=k^2 on a2, identical across a1-copies)
                    x1, x2, y1, y2 = x1, y1, x2, y2
                    # L2 locally swaps a1 <-> a2 on A
                    x1, x2 = x2, x1
                    assert (x1, x2, y1, y2) == (b1, b2, a1, a2)

    assert caught == 5
    print("60-digit check of N* = 1,765,918; S_0^s = N witness at N = 4;\n"
          "case m = 1024 log2(3); concavity grid; 5 corrupted claims rejected.")


# --- Stress Test 4: exact N* certificate, region R(t, u), comparison with Bulgaru's all-field bound ---

def ln_bounds(y: Fraction, terms: int = 40) -> tuple[Fraction, Fraction]:
    """Rational bounds lo <= ln(y) <= hi for y > 1 from ln y = 2 * sum z^(2k+1)/(2k+1), z = (y-1)/(y+1)."""
    assert y > 1
    z = (y - 1) / (y + 1)
    z2 = z * z
    s = Fraction(0)
    pw = z
    for k in range(terms):
        s += pw / (2 * k + 1)
        pw *= z2
    lo = 2 * s
    hi = lo + 2 * pw / ((2 * terms + 1) * (1 - z2))  # tail is at most a geometric series
    return lo, hi


def isqrt_bounds(n: int, scale: int) -> tuple[Fraction, Fraction]:
    """Rational bounds on sqrt(n) with denominator scale, from integer square roots."""
    from math import isqrt
    a = isqrt(n * scale * scale)
    assert a * a <= n * scale * scale < (a + 1) * (a + 1)
    return Fraction(a, scale), Fraction(a + 1, scale)


def stress_4_exact_threshold_region_and_comparison():
    # (a) Exact certificate: 1765917 < 2^(m*) < 1765918 with m* = 2 / (2 sqrt 2 - 1 - sqrt 3).
    S = 10 ** 30
    s2_lo, s2_hi = isqrt_bounds(2, S)
    s3_lo, s3_hi = isqrt_bounds(3, S)
    den_lo = 2 * s2_lo - 1 - s3_hi
    den_hi = 2 * s2_hi - 1 - s3_lo
    assert den_lo > 0
    m_lo, m_hi = Fraction(2) / den_hi, Fraction(2) / den_lo
    ln2_lo, ln2_hi = ln_bounds(Fraction(2))
    # log2(N) = 20 + ln(N / 2^20) / ln 2
    a_lo, a_hi = ln_bounds(Fraction(1765917, 2 ** 20))
    b_lo, b_hi = ln_bounds(Fraction(1765918, 2 ** 20))
    assert (m_lo - 20) * ln2_lo > a_hi      # m* > log2(1765917): mu*(1765917) < 1
    assert (m_hi - 20) * ln2_hi < b_lo      # m* < log2(1765918): mu*(1765918) > 1
    # mutation: the same test must fail one step lower
    c_lo, c_hi = ln_bounds(Fraction(1765916, 2 ** 20))
    assert not ((m_hi - 20) * ln2_hi < c_lo)

    # (b) Region R(t, u): on a rational grid, check that max < t + u and a^2 + b^2 >= 2S
    # force min > |t - u|, and that the shift interval [S - b^2, a^2 - S] is nonempty and
    # inside (-S, S) whenever (a, b) lies in R with max < t + u.
    grid = [Fraction(i, 8) for i in range(0, 49)]
    checked = 0
    for t, u in [(Fraction(1), Fraction(1)), (Fraction(2), Fraction(1)), (Fraction(3, 2), Fraction(1, 2)),
                 (Fraction(1, 3), Fraction(5, 4))]:
        Ssum = t * t + u * u
        for a in grid:
            for b in grid:
                if max(a, b) < t + u and a * a + b * b >= 2 * Ssum:
                    assert min(a, b) > abs(t - u)
                    lo, hi = Ssum - b * b, a * a - Ssum
                    assert lo <= hi and -Ssum < lo and hi < Ssum
                    checked += 1
        # endpoints of the circle law for t = u: at a = 0 one needs b >= t + u
        if t == u:
            assert all(not (b < t + u and 0 + b * b >= 2 * Ssum) for b in grid)
    assert checked > 0

    # (c) Theorem 5 with a' = b' = 1 against the border bounds of Bulgaru (hexagon:2612.00814v4,
    # Thm 1.2): the general formulas p+ * floor(N/p+)^2 (p+ = 2*ceil(r/2) + 1) and 2N - 1 - r for
    # even r, the values f_5(1) = 10 and f_4(2) = 5, and f_4(1) >= f_4(2) (monotonicity in r).
    def ours(N, r):
        return max(d * (N - r * d) for d in range(1, N // r + 1))

    def bul(N, r):
        p = 2 * ((r + 1) // 2) + 1
        v = p * (N // p) ** 2
        if r % 2 == 0:
            v = max(v, 2 * N - 1 - r)
        if (N, r) == (5, 1):
            v = max(v, 10)
        if (N, r) in ((4, 1), (4, 2)):
            v = max(v, 5)
        return v

    wins = [(N, r) for N in range(2, 41) for r in range(1, N) if ours(N, r) > bul(N, r)]
    trivial = [(N, r) for (N, r) in wins if r == N - 1]
    other = [(N, r) for (N, r) in wins if r != N - 1]
    assert len(wins) == 31 and len(trivial) == 20
    assert all(N % 2 == 0 for (N, r) in trivial)
    assert other == [(8, 1), (9, 3), (11, 1), (13, 5), (14, 1), (17, 7), (21, 9),
                     (25, 11), (29, 13), (33, 15), (37, 17)]
    # the special values of Bulgaru's Theorem 1.2 remove exactly the cells (4, 1) and (5, 1)
    assert ours(4, 1) == 4 and ours(5, 1) == 6
    print("Exact check 1,765,917 < 2^(m*) < 1,765,918 (one negative control).\n"
          f"Region R(t, u) checked at {checked} grid points.\n"
          "Theorem 5 exceeds the border bounds of Bulgaru's Theorem 1.2 in\n"
          "31 of the 780 cells with N <= 40.")


if __name__ == "__main__":
    stress_1_grassmannian_and_hurwitz()
    stress_2_dual_sdp_optimality_certificates()
    stress_3_precision_concavity_and_mutations()
    stress_4_exact_threshold_region_and_comparison()
    print("All stress checks hold.")
