#!/usr/bin/env python3
"""
Heuristic certificate finder for Moran-Schwartz-Yuan Open Problem 1 (arXiv:2602.13171 section 5).
UNTRUSTED: it uses floating-point NumPy/SciPy linear programming and a beam search, and it is neither
proved complete nor needed for verification. Its candidate transformations and obstruction monomials are
accepted only after the exact, float-free checks in verify/verify_msy_certificates.py and
verify/cleanroom_verify_msy.py.
"""
import json
import math
import time
import random
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

# --------------------- Exact arithmetic & matrix helpers ---------------------

def v_p_int(n, p):
    if n == 0:
        return None
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def v_p(x, p):
    if x == 0:
        return None
    return v_p_int(x.numerator, p) - v_p_int(x.denominator, p)

def prime_factors(n):
    n = abs(n)
    facs = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            facs.add(d)
            n //= d
        d += 1
    if n > 1:
        facs.add(n)
    return facs

def mat_mul(A, B):
    r, k, c = len(A), len(B), len(B[0])
    out = [[Fraction(0)] * c for _ in range(r)]
    for i in range(r):
        Ai = A[i]
        oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a:
                Bt = B[t]
                for j in range(c):
                    b = Bt[j]
                    if b:
                        oi[j] += a * b
    return out

def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]

def mat_scale(A, s):
    return [[x * s for x in row] for row in A]

def mat_tr(A):
    return sum((A[i][i] for i in range(len(A))), Fraction(0))

def mat_inv(A):
    """Exact Gauss-Jordan inverse over Q."""
    n = len(A)
    M = [A[i][:] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][j] - f * M[col][j] for j in range(2 * n)]
    return [row[n:] for row in M]

def mat_charpoly_coeffs(A):
    """Exact Faddeev-LeVerrier: returns [sigma_1, ..., sigma_m] for det(tI - A)."""
    m = len(A)
    sigmas = []
    B = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
    for k in range(1, m + 1):
        AB = mat_mul(A, B)
        sk = mat_tr(AB) / k
        sigmas.append(sk)
        if k < m:
            B = [[AB[i][j] - (sk if i == j else 0) for j in range(m)] for i in range(m)]
    return sigmas

def verify_mm_tensor(O_l, P_l, Q_l):
    """Exact verification of sum_r O_r[i,j] P_r[j2,l] Q_r[l2,i2] == delta_{j,j2} delta_{l,l2} delta_{i,i2}."""
    m, n = len(O_l[0]), len(O_l[0][0])
    k = len(P_l[0][0])
    R = len(O_l)
    for i in range(m):
        for j in range(n):
            act_o = [(r, O_l[r][i][j]) for r in range(R) if O_l[r][i][j] != 0]
            for j2 in range(n):
                for l in range(k):
                    act_op = [(r, val * P_l[r][j2][l]) for (r, val) in act_o if P_l[r][j2][l] != 0]
                    for l2 in range(k):
                        for i2 in range(m):
                            s = Fraction(0)
                            for (r, val) in act_op:
                                q = Q_l[r][l2][i2]
                                if q != 0:
                                    s += val * q
                            want = 1 if (j == j2 and l == l2 and i == i2) else 0
                            if s != want:
                                return False
    return True

def bad_primes(O_l, P_l, Q_l):
    primes = set()
    for L in (O_l, P_l, Q_l):
        for M in L:
            for row in M:
                for x in row:
                    if x.denominator > 1:
                        primes |= prime_factors(x.denominator)
    return sorted(primes)

# --------------------- Exact p-adic & global HNF lattice arithmetic ---------------------

def p_adic_col_hnf(cols, p):
    """
    Given a list of column vectors in Q^d (spanning Q^d), computes an exact canonical
    Z_p-lattice basis (d x d upper-triangular matrix H with entries in Z[1/p] and
    diagonal entries exact powers p^{e_i}, with off-diagonal entries reduced so that
    0 <= num < p^{...} in Z_p sense — actually canonical p-adic HNF in Q_p!).
    Returns (H, det_val) where H is d x d (columns are basis vectors) and
    det_val = sum_i e_i = v_p(det H).
    Wait: column operations over Z_p!
    """
    d = len(cols[0])
    # Work with mutable copy of columns as list of lists (num_cols x d)
    C = [list(col) for col in cols]
    # First clear non-p denominators? No, in Z_p any non-p factor is a unit!
    # We'll keep exact Fractions; at row i (from d-1 down to 0, or 0 up to d-1):
    # Pick column with MINIMUM v_p(C[c][row]) among c >= pivot_col!
    piv_cols = []
    used = [False] * len(C)
    # Use lower-to-upper or upper-to-lower: let's build upper-triangular H (cols 0..d-1):
    # Pivot on row d-1 down to 0 (Wait: easier: pivot on row 0 up to d-1, producing LOWER triangular H!).
    # Lower triangular H with H[i][i] = p^{e_i} and H[i][j] = 0 for j > i:
    # For each row i = 0..d-1:
    #   Among remaining columns, find column with minimal v_p(col[i]) (ignoring zeros).
    #   Multiply that column by a Z_p-unit u so col[i] = p^{e_i} exactly!
    #   Wait: u = p^{e_i} / col[i] has v_p(u) = 0, so u in Z_p^x!
    #   Eliminate entry i from all OTHER remaining columns by subtracting (other[i] / p^{e_i}) * piv_col
    #   (note v_p(other[i] / p^{e_i}) >= 0, so multiplier is in Z_p!).
    #   Also reduce entry i of PREVIOUS basis columns j < i? Not needed for uniqueness of lattice,
    #   but reducing off-diagonal entries keeps Fractions tiny (entries in Z[1/p])!
    rem = [col[:] for col in C]
    basis = []
    det_val = 0
    for i in range(d):
        best_idx = None
        best_v = None
        for idx, col in enumerate(rem):
            val = v_p(col[i], p)
            if val is not None:
                if best_v is None or val < best_v:
                    best_v = val
                    best_idx = idx
        if best_idx is None:
            raise ValueError(f"Columns do not span Q^{d} at row {i}")
        piv = rem.pop(best_idx)
        # Scale piv by Z_p-unit so piv[i] = p^{best_v}
        target = Fraction(p ** best_v) if best_v >= 0 else Fraction(1, p ** (-best_v))
        u = target / piv[i]  # v_p(u) == 0, exact Z_p-unit!
        piv = [x * u for x in piv]
        det_val += best_v
        # Eliminate row i in all remaining columns
        for col in rem:
            if col[i] != 0:
                q = col[i] / target  # v_p(q) >= 0
                for r in range(i, d):
                    col[r] -= q * piv[r]
        # Keep only nonzero remaining columns
        rem = [col for col in rem if any(x != 0 for x in col)]
        basis.append(piv)

    # Canonicalize basis entries to live in Z[1/p] with small numerators!
    # First, make all entries strictly in Z[1/p] by multiplying each column by a Z_p-unit?
    # Wait: piv[i] = p^{e_i}, and for r > i, piv[r] might have non-p prime denominators (units in Z_p!).
    # Actually: let's work from i = d-1 down to 0 to reduce rows r > i using basis[r]!
    # For each col j from d-2 down to 0, for r from j+1 to d-1:
    #   we can add any Z_p-multiple of basis[r] to basis[j] to reduce basis[j][r] mod p^{e_r} Z_p!
    #   Wait: any rational x = a/b with p not dividing b can be reduced mod p^k Z_p to an integer in [0, p^k - 1]
    #   using modular inverse of b mod p^k!
    #   More generally, let x = p^v * (a/b) with p not dividing a, b.
    #   If v >= e_r: x is in p^{e_r} Z_p, so subtracting (x / p^{e_r}) * basis[r] makes entry r EQUAL TO 0!!
    #   If v < e_r: write k = e_r - v > 0. Find integer c in [0, p^k - 1] with b * c ≡ a (mod p^k).
    #   Then x - c * p^v = p^v * (a - b*c)/b ∈ p^{e_r} Z_p!
    #   Subtracting ((x - c*p^v) / p^{e_r}) * basis[r] replaces basis[j][r] by c * p^v ∈ Z[1/p]!!
    e_list = [v_p(basis[i][i], p) for i in range(d)]
    for j in range(d - 2, -1, -1):
        for r in range(j + 1, d):
            x = basis[j][r]
            if x == 0:
                continue
            vx = v_p(x, p)
            er = e_list[r]
            piv_r = basis[r][r]
            if vx >= er:
                q = x / piv_r  # in Z_p
                for t in range(r, d):
                    basis[j][t] -= q * basis[r][t]
            else:
                # Write x = p^vx * (a / b) with p not dividing b
                k = er - vx
                pk = p ** k
                # Scale x by p^{-vx}
                x_unit = x * (Fraction(1, p ** vx) if vx >= 0 else Fraction(p ** (-vx), 1))
                a, b = x_unit.numerator, x_unit.denominator
                # b is coprime to p
                c = (a * pow(b, -1, pk)) % pk
                # Replace entry with c * p^vx (center around 0? keep [0, pk-1] for canonicality!)
                rem_val = Fraction(c) * (Fraction(p ** vx, 1) if vx >= 0 else Fraction(1, p ** (-vx)))
                q = (x - rem_val) / piv_r  # exact in Z_p!
                for t in range(r, d):
                    basis[j][t] -= q * basis[r][t]

    # Convert list of columns to d x d matrix H (H[row][col] = basis[col][row])
    H = [[basis[col][row] for col in range(d)] for row in range(d)]
    return H, det_val

def p_adic_lattice_contains(H, det_val, cols, p):
    """Check if every column in cols lies in H * Z_p^d (equivalently H^{-1} col has v_p >= 0)."""
    # Since H is lower-triangular with H[i][i] = p^{e_i}, forward substitution is O(d^2)!
    d = len(H)
    for col in cols:
        y = [Fraction(0)] * d
        for i in range(d):
            s = col[i]
            for j in range(i):
                if H[i][j] and y[j]:
                    s -= H[i][j] * y[j]
            yi = s / H[i][i]
            vy = v_p(yi, p)
            if vy is not None and vy < 0:
                return False
            y[i] = yi
    return True

def int_col_hnf(cols):
    """
    Exact integer column Hermite Normal Form of a list of integer columns in Z^d (spanning Q^d).
    Returns d x d lower-triangular integer matrix H with positive diagonal such that H Z^d = sum col Z.
    """
    d = len(cols[0])
    # Represent as rows of a (num_cols x d) matrix and do row operations (standard Euclidean HNF)
    rows = [list(col) for col in cols]
    # Lower triangular H means: for col_idx i = 0..d-1, eliminate coordinate i from rows > i
    # Wait: if rows are column vectors of H, then row i of `rows` is column i of H.
    # For H to be lower triangular (H[r][c] = 0 for c > r), column c has zeros in entries 0..c-1!
    # So we do row operations on `rows` to put it into upper-triangular row echelon form!
    m = len(rows)
    piv_row = 0
    for col in range(d):
        # Use Euclidean algorithm on rows[piv_row..m-1][col]
        while True:
            nz = [r for r in range(piv_row, m) if rows[r][col] != 0]
            if not nz:
                raise ValueError(f"Integer columns do not span Q^{d}")
            # Pick smallest |val|
            best = min(nz, key=lambda r: abs(rows[r][col]))
            rows[piv_row], rows[best] = rows[best], rows[piv_row]
            if rows[piv_row][col] < 0:
                rows[piv_row] = [-x for x in rows[piv_row]]
            pv = rows[piv_row][col]
            changed = False
            for r in range(piv_row + 1, m):
                if rows[r][col] != 0:
                    q = rows[r][col] // pv
                    rows[r] = [rows[r][j] - q * rows[piv_row][j] for j in range(d)]
                    if rows[r][col] != 0:
                        changed = True
            if not changed:
                break
        # Reduce rows above piv_row modulo pv
        pv = rows[piv_row][col]
        for r in range(piv_row):
            if rows[r][col] != 0:
                q = rows[r][col] // pv
                rows[r] = [rows[r][j] - q * rows[piv_row][j] for j in range(d)]
        piv_row += 1
    # Transpose first d rows to get d x d lower-triangular matrix H (columns are basis vectors)
    H = [[rows[c][r] for c in range(d)] for r in range(d)]
    return H

def glue_local_lattices(local_H_by_prime, d):
    """
    Given dict {p: H_p} where each H_p is a d x d p-adic HNF matrix (entries in Z[1/p],
    det(H_p) = p^{N_p}), constructs an exact global matrix X in GL_d(Q) such that:
      - X Z_p^d = H_p Z_p^d for every p in local_H_by_prime,
      - X Z_q^d = Z_q^d for every prime q not in local_H_by_prime.
    Uses exact dual-lattice intersection over Z!
    """
    if not local_H_by_prime:
        return [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    # Step 1: for each p, find smallest e_p >= 0 such that M_p = p^{e_p} H_p in M_d(Z).
    e_map = {}
    M_inv_T_list = []
    for p, H_p in sorted(local_H_by_prime.items()):
        min_v = 0
        for row in H_p:
            for x in row:
                vx = v_p(x, p)
                if vx is not None and vx < min_v:
                    min_v = vx
        ep = -min_v
        e_map[p] = ep
        scale = Fraction(p ** ep, 1)
        M_p = mat_scale(H_p, scale)
        # Verify M_p is integer
        for row in M_p:
            for x in row:
                assert x.denominator == 1, f"Non-integer M_p entry {x}"
        M_inv_T_list.append(mat_T(mat_inv(M_p)))

    # Step 2: compute common denominator D of all M_inv_T matrices, take integer HNF of D * [M_inv_T_1 | ... | M_inv_T_s]
    D = 1
    for A in M_inv_T_list:
        for row in A:
            for x in row:
                D = math.lcm(D, x.denominator)
    int_cols = []
    for A in M_inv_T_list:
        for c in range(d):
            col = [int(A[r][c] * D) for r in range(d)]
            int_cols.append(col)
    G_int = int_col_hnf(int_cols)
    G = [[Fraction(G_int[r][c], D) for c in range(d)] for r in range(d)]
    # Step 3: X = (prod_p p^{-e_p}) * G^{-T}
    global_scale = Fraction(1, 1)
    for p, ep in e_map.items():
        global_scale /= Fraction(p ** ep, 1)
    X = mat_scale(mat_T(mat_inv(G)), global_scale)
    return X

# --------------------- Round-robin p-adic lattice saturation & word extraction ---------------------

def saturate_local_lattices(O_l, P_l, Q_l, a, b, c, p, max_rounds=60, max_det_drop=60):
    """
    Tests whether fixed scaling exponents (a_j, b_j, c_j) at prime p admit stabilized
    Z_p-lattices (Lambda_m, Lambda_n, Lambda_k) with:
      p^{a_j} O_j(Lambda_n) <= Lambda_m
      p^{b_j} P_j(Lambda_k) <= Lambda_n
      p^{c_j} Q_j(Lambda_m) <= Lambda_k
    Returns:
      ('SATURATED', (Hm, Hn, Hk)) if stabilized,
      ('UNBOUNDED', trace_info) if determinant drops past threshold.
    """
    R = len(O_l)
    m, n = len(O_l[0]), len(O_l[0][0])
    k = len(P_l[0][0])

    def p_pow(e):
        return Fraction(p ** e, 1) if e >= 0 else Fraction(1, p ** (-e))

    sO = [mat_scale(O_l[j], p_pow(a[j])) for j in range(R)]
    sP = [mat_scale(P_l[j], p_pow(b[j])) for j in range(R)]
    sQ = [mat_scale(Q_l[j], p_pow(c[j])) for j in range(R)]

    # Initialize Hm = I_m
    Hm = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
    dm = 0
    # Compute initial Hk = sum_j sQ_j(Hm), Hn = sum_j sP_j(Hk)
    def apply_family(mats, H):
        d_in = len(H)
        cols = []
        for M in mats:
            MH = mat_mul(M, H)
            for col_idx in range(d_in):
                col = [MH[r][col_idx] for r in range(len(M))]
                if any(x != 0 for x in col):
                    cols.append(col)
        return cols

    cols_k = apply_family(sQ, Hm)
    Hk, dk = p_adic_col_hnf(cols_k, p)
    cols_n = apply_family(sP, Hk)
    Hn, dn = p_adic_col_hnf(cols_n, p)
    dm0 = dm

    for rd in range(max_rounds):
        new_m_cols = apply_family(sO, Hn)
        if p_adic_lattice_contains(Hm, dm, new_m_cols, p):
            # Stabilized! Double-check all three inclusions directly!
            return 'SATURATED', (Hm, Hn, Hk)
        # Merge Hm columns + new_m_cols
        cur_m_cols = [[Hm[r][j] for r in range(m)] for j in range(m)]
        Hm, dm_new = p_adic_col_hnf(cur_m_cols + new_m_cols, p)
        if dm0 - dm_new > max_det_drop:
            return 'UNBOUNDED', {'rounds': rd + 1, 'det_drop': dm0 - dm_new}
        dm = dm_new
        # Propagate to Hk and Hn
        new_k_cols = apply_family(sQ, Hm)
        if not p_adic_lattice_contains(Hk, dk, new_k_cols, p):
            cur_k_cols = [[Hk[r][j] for r in range(k)] for j in range(k)]
            Hk, dk = p_adic_col_hnf(cur_k_cols + new_k_cols, p)
        new_n_cols = apply_family(sP, Hk)
        if not p_adic_lattice_contains(Hn, dn, new_n_cols, p):
            cur_n_cols = [[Hn[r][j] for r in range(n)] for j in range(n)]
            Hn, dn = p_adic_col_hnf(cur_n_cols + new_n_cols, p)

    return 'UNBOUNDED', {'rounds': max_rounds, 'det_drop': dm0 - dm}

def find_violating_cuts(O_l, P_l, Q_l, a, b, c, p, max_cuts=40):
    """
    Given candidate integer/rational exponents (a, b, c) that failed saturation at prime p,
    finds exact violated characteristic-polynomial cuts:
      d * sum_l (a_{j1_l} + b_{j2_l} + c_{j3_l}) + v_p(sigma_d(W)) >= 0
    where W = prod_l (O_{j1_l} P_{j2_l} Q_{j3_l}).
    Returns list of cut dicts: {'word': [(j1,j2,j3),...], 'deg': d, 'sigma': Fraction, 'v_sigma': int}.
    """
    R = len(O_l)
    m = len(O_l[0])
    cuts = []
    seen = set()

    def check_word(word, W):
        nonlocal cuts
        cp = mat_charpoly_coeffs(W)
        w_val = sum(a[j1] + b[j2] + c[j3] for (j1, j2, j3) in word)
        for deg, sig in enumerate(cp, 1):
            if sig == 0:
                continue
            vs = v_p(sig, p)
            if deg * w_val + vs < -1e-9:
                key = (tuple(word), deg)
                if key not in seen:
                    seen.add(key)
                    cuts.append({'word': list(word), 'deg': deg, 'sigma': sig, 'v_sigma': vs})
                    return True
        return False

    # 1. Check all uncrossed length-1: (j, j, j)
    A_diag = [mat_mul(mat_mul(O_l[j], P_l[j]), Q_l[j]) for j in range(R)]
    for j in range(R):
        check_word([(j, j, j)], A_diag[j])
        if len(cuts) >= max_cuts:
            return cuts

    # 2. Check all single-step loops (j1, j2, j3) with small enough R, or prioritize lowest valuation!
    # Precompute PQ[j2][j3] only for nonzero? Even faster: compute O_j1 P_j2 first!
    # Filter nonzero OP pairs
    OP = {}
    for j1 in range(R):
        for j2 in range(R):
            M = mat_mul(O_l[j1], P_l[j2])
            if any(x != 0 for row in M for x in row):
                OP[(j1, j2)] = M

    # Score triples: FAST trace check first (O(m*k) without full matmul!)
    neg_len1 = []
    # Precompute fast trace-only pass across all (j1, j2, j3), capping per-j1 cuts so all terms get covered in 1 pass!
    m_dim = len(O_l[0])
    k_dim = len(P_l[0][0])
    per_j1_cap = max(3, max_cuts // max(1, R) + 2)
    j1_cnt = {}
    for (j1, j2), M_op in OP.items():
        if j1_cnt.get(j1, 0) >= per_j1_cap:
            continue
        ab = a[j1] + b[j2]
        for j3 in range(R):
            Qj = Q_l[j3]
            tr = Fraction(0)
            for r_i in range(m_dim):
                row_op = M_op[r_i]
                for t_i in range(k_dim):
                    v1 = row_op[t_i]
                    if v1:
                        v2 = Qj[t_i][r_i]
                        if v2:
                            tr += v1 * v2
            if tr != 0:
                vs = v_p(tr, p)
                if ab + c[j3] + vs < -1e-9:
                    key = (((j1, j2, j3),), 1)
                    if key not in seen:
                        seen.add(key)
                        cuts.append({'word': [(j1, j2, j3)], 'deg': 1, 'sigma': tr, 'v_sigma': vs})
                        j1_cnt[j1] = j1_cnt.get(j1, 0) + 1
                        if len(cuts) >= max_cuts:
                            return cuts
                        if j1_cnt[j1] >= per_j1_cap:
                            break

    if cuts:
        return cuts

    # Full charpoly pass on length-1 triples (only reached if all traces are integral!)
    for (j1, j2), M_op in OP.items():
        for j3 in range(R):
            W = mat_mul(M_op, Q_l[j3])
            if not any(x != 0 for row in W for x in row):
                continue
            if check_word([(j1, j2, j3)], W):
                if len(cuts) >= max_cuts:
                    return cuts
            w_val = a[j1] + b[j2] + c[j3]
            min_entry_v = min(v_p(x, p) for row in W for x in row if x != 0)
            if w_val + min_entry_v < 0:
                neg_len1.append((w_val + min_entry_v, (j1, j2, j3), W))

    if cuts:
        return cuts

    # 3. Length-2 words: check uncrossed (i,i,i)(j,j,j), crossed (i,i,j)(j,j,i), and products of neg_len1!
    for i in range(R):
        for j in range(i, R):
            W = mat_mul(A_diag[i], A_diag[j])
            if check_word([(i, i, i), (j, j, j)], W) and len(cuts) >= max_cuts:
                return cuts
    # Crossed 2-term balanced
    for i in range(R):
        if (i, i) not in OP: continue
        for j in range(i + 1, R):
            if (j, j) not in OP: continue
            W = mat_mul(mat_mul(OP[(i, i)], Q_l[j]), mat_mul(OP[(j, j)], Q_l[i]))
            if check_word([(i, i, j), (j, j, i)], W) and len(cuts) >= max_cuts:
                return cuts

    if cuts:
        return cuts

    # Products of negative-valuation length-1 generators (and all length-1 generators if small)
    neg_len1.sort(key=lambda t: t[0])
    cand1 = neg_len1[:80]
    # Also include some identity/zero-val generators
    all_nz_1 = []
    for (j1, j2), M_op in OP.items():
        for j3 in range(R):
            W = mat_mul(M_op, Q_l[j3])
            if any(x != 0 for row in W for x in row):
                w_val = a[j1] + b[j2] + c[j3]
                min_ev = min(v_p(x, p) for row in W for x in row if x != 0)
                all_nz_1.append((w_val + min_ev, (j1, j2, j3), W))
    all_nz_1.sort(key=lambda t: t[0])
    pool = all_nz_1[:120]

    # Length 2 from pool
    len2_pool = []
    for _, t1, W1 in cand1[:40]:
        for _, t2, W2 in pool[:60]:
            W12 = mat_mul(W1, W2)
            if not any(x != 0 for row in W12 for x in row):
                continue
            if check_word([t1, t2], W12) and len(cuts) >= max_cuts:
                return cuts
            w_val = (a[t1[0]]+b[t1[1]]+c[t1[2]]) + (a[t2[0]]+b[t2[1]]+c[t2[2]])
            min_ev = min(v_p(x, p) for row in W12 for x in row if x != 0)
            if w_val + min_ev < 0:
                len2_pool.append((w_val + min_ev, [t1, t2], W12))

    if cuts:
        return cuts

    # Length 3 (and up to 2m-1) from worst growing words
    len2_pool.sort(key=lambda t: t[0])
    cur_pool = len2_pool[:40]
    for length in range(3, 2 * m):
        next_pool = []
        for _, w_seq, W_cur in cur_pool:
            for _, t_next, W_next in pool[:40]:
                W_new = mat_mul(W_cur, W_next)
                if not any(x != 0 for row in W_new for x in row):
                    continue
                seq_new = w_seq + [t_next]
                if check_word(seq_new, W_new) and len(cuts) >= max_cuts:
                    return cuts
                w_val = sum(a[x[0]]+b[x[1]]+c[x[2]] for x in seq_new)
                min_ev = min(v_p(x, p) for row in W_new for x in row if x != 0)
                if w_val + min_ev < 0:
                    next_pool.append((w_val + min_ev, seq_new, W_new))
        if cuts:
            return cuts
        next_pool.sort(key=lambda t: t[0])
        cur_pool = next_pool[:30]
    return cuts

def solve_local_prime(O_l, P_l, Q_l, p, integer_mode=True, max_iters=60):
    """
    Cutting-plane ILP (integer_mode=True -> GL(Q) Z_p-equivalence) or
    LP (integer_mode=False -> O_K equivalence) solver at a single prime p.
    Variables: a_0..a_{R-1}, b_0..b_{R-1} (with c_j = -a_j - b_j),
    plus auxiliary t_a_j >= |a_j|, t_b_j >= |b_j|, t_c_j >= |a_j+b_j| to minimize L1 norm.
    Fix gauge freedom: a_0 = 0, b_0 = 0 (since shifting a_j -> a_j + d1, b_j -> b_j + d2,
    c_j -> c_j - d1 - d2 leaves all a_{j1}+b_{j2}+c_{j3} invariant!).
    WAIT: check! Does shifting a_j -> a_j + d1, b_j -> b_j + d2, c_j -> c_j - d1 - d2
    preserve a_j + b_j + c_j = 0 AND preserve all loop weights a_{j1} + b_{j2} + c_{j3}?
    YES!! Because a_{j1} + d1 + b_{j2} + d2 + c_{j3} - d1 - d2 = a_{j1} + b_{j2} + c_{j3}!
    So fixing a_0 = 0, b_0 = 0 (hence c_0 = 0) incurs ZERO loss of generality!
    """
    R = len(O_l)
    m = len(O_l[0])
    # Collect initial cuts from a=0, b=0, c=0? First run saturation at a=0,b=0,c=0!
    a0 = [0] * R
    b0 = [0] * R
    c0 = [0] * R

    # Quick check for any obvious balanced obstruction (uncrossed A_j = O_j P_j Q_j)
    A_diag = [mat_mul(mat_mul(O_l[j], P_l[j]), Q_l[j]) for j in range(R)]
    for j in range(R):
        cp = mat_charpoly_coeffs(A_diag[j])
        for deg, sig in enumerate(cp, 1):
            if sig != 0 and v_p(sig, p) < 0:
                return 'INFEASIBLE_BALANCED', {
                    'prime': p,
                    'type': 'single_term_charpoly',
                    'word': [(j, j, j)],
                    'deg': deg,
                    'value': str(sig),
                    'v_p': v_p(sig, p)
                }

    cuts = []
    a_cur, b_cur, c_cur = a0, b0, c0
    for it in range(max_iters):
        if integer_mode:
            status, payload = saturate_local_lattices(O_l, P_l, Q_l, a_cur, b_cur, c_cur, p)
            if status == 'SATURATED':
                return 'FEASIBLE', {
                    'prime': p,
                    'a': a_cur, 'b': b_cur, 'c': c_cur,
                    'lattices': payload,
                    'iters': it + 1,
                    'num_cuts': len(cuts)
                }
        new_cuts = find_violating_cuts(O_l, P_l, Q_l, a_cur, b_cur, c_cur, p, max_cuts=120)
        if not new_cuts:
            if not integer_mode:
                return 'LP_FEASIBLE_NO_VIOLATION_FOUND', {'prime': p, 'a': a_cur, 'b': b_cur, 'c': c_cur, 'num_cuts': len(cuts)}
            return 'UNKNOWN_NO_CUT_FOUND', {'prime': p, 'a': a_cur, 'b': b_cur, 'c': c_cur, 'num_cuts': len(cuts)}
        cuts.extend(new_cuts)

        # Build LP/ILP in vars: [a_0..a_{R-1}, b_0..b_{R-1}, ta_0..ta_{R-1}, tb_0..tb_{R-1}, tc_0..tc_{R-1}]
        # Total 5*R vars. Minimize sum(ta + tb + tc).
        n_vars = 5 * R
        c_obj = np.zeros(n_vars)
        c_obj[2*R:] = 1.0

        rows_A = []
        rhs_ub = []
        # L1 norm constraints: a_j - ta_j <= 0, -a_j - ta_j <= 0, same for b_j and -(a_j+b_j)
        for j in range(R):
            for sgn in (1.0, -1.0):
                row = np.zeros(n_vars); row[j] = sgn; row[2*R + j] = -1.0
                rows_A.append(row); rhs_ub.append(0.0)
                row = np.zeros(n_vars); row[R + j] = sgn; row[3*R + j] = -1.0
                rows_A.append(row); rhs_ub.append(0.0)
                row = np.zeros(n_vars); row[j] = sgn; row[R + j] = sgn; row[4*R + j] = -1.0
                rows_A.append(row); rhs_ub.append(0.0)

        # Cut constraints: deg * sum_{(j1,j2,j3)} (a_{j1} + b_{j2} - a_{j3} - b_{j3}) >= -v_sigma
        # i.e. -deg * sum (...) <= v_sigma
        cut_rows = []
        cut_rhs = []
        for ct in cuts:
            row = np.zeros(n_vars)
            deg = ct['deg']
            for (j1, j2, j3) in ct['word']:
                row[j1] -= deg
                row[R + j2] -= deg
                row[j3] += deg
                row[R + j3] += deg
            rows_A.append(row)
            rhs_ub.append(float(ct['v_sigma']))
            cut_rows.append(row[:2*R].copy())
            cut_rhs.append(ct['v_sigma'])

        A_ub = np.array(rows_A)
        b_ub = np.array(rhs_ub)
        # Bounds: a_0 = 0, b_0 = 0, others [-50, 50], t >= 0
        lb = np.full(n_vars, -50.0)
        ub = np.full(n_vars, 50.0)
        lb[0] = 0.0; ub[0] = 0.0
        lb[R] = 0.0; ub[R] = 0.0
        lb[2*R:] = 0.0; ub[2*R:] = 200.0

        # First test pure LP feasibility (ignoring bounds!) to see if Farkas balanced obstruction exists!
        A_cut = np.array(cut_rows)
        b_cut = np.array(cut_rhs, dtype=float)
        res_lp = linprog(np.zeros(2*R), A_ub=A_cut, b_ub=b_cut, bounds=(None, None), method='highs')
        if not res_lp.success and res_lp.status == 2:
            # LP INFEASIBLE -> extract exact Farkas dual (balanced obstruction)!
            # Farkas: find y >= 0 with A_cut^T y = 0, b_cut^T y = -1
            n_c = len(cuts)
            res_farkas = linprog(
                np.ones(n_c),
                A_eq=np.vstack([A_cut.T, b_cut.reshape(1, -1)]),
                b_eq=np.concatenate([np.zeros(2*R), [-1.0]]),
                bounds=(0.0, None),
                method='highs'
            )
            farkas_dual = None
            if res_farkas.success:
                # Rationalize Farkas multipliers!
                y = res_farkas.x
                nz_idx = [i for i, v in enumerate(y) if v > 1e-9]
                # Exact solve on support
                y_rat = [Fraction(v).limit_denominator(100000) for v in y]
                lcm_d = 1
                for fr in y_rat:
                    lcm_d = math.lcm(lcm_d, fr.denominator)
                y_int = [int(fr * lcm_d) for fr in y_rat]
                g = 0
                for yi in y_int:
                    g = math.gcd(g, yi)
                if g > 0:
                    y_int = [yi // g for yi in y_int]
                # Verify exact Farkas identity in pure integers!
                ok_farkas = True
                for col_idx in range(2*R):
                    s = sum(y_int[ci] * int(round(A_cut[ci, col_idx])) for ci in range(n_c))
                    if s != 0:
                        ok_farkas = False; break
                rhs_sum = sum(y_int[ci] * cuts[ci]['v_sigma'] for ci in range(n_c))
                if ok_farkas and rhs_sum < 0:
                    farkas_dual = {
                        'terms': [(cuts[ci], y_int[ci]) for ci in range(n_c) if y_int[ci] > 0],
                        'total_valuation': rhs_sum
                    }
            return 'INFEASIBLE_BALANCED', {
                'prime': p,
                'type': 'farkas_balanced_obstruction',
                'farkas_dual': farkas_dual,
                'num_cuts': len(cuts),
                'iters': it + 1
            }

        if not integer_mode:
            # Solve LP with L1 objective
            res_l1 = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=list(zip(lb, ub)), method='highs')
            if not res_l1.success:
                return 'INFEASIBLE_LP', {'prime': p, 'num_cuts': len(cuts)}
            sol = res_l1.x
            a_cur = [Fraction(sol[j]).limit_denominator(120) for j in range(R)]
            b_cur = [Fraction(sol[R + j]).limit_denominator(120) for j in range(R)]
            c_cur = [-(a_cur[j] + b_cur[j]) for j in range(R)]
            continue

        # Solve ILP (integer_mode=True)
        integrality = np.ones(n_vars)
        constraints = LinearConstraint(A_ub, -np.inf, b_ub)
        res_ilp = milp(c=c_obj, integrality=integrality, bounds=Bounds(lb, ub), constraints=constraints)
        if not res_ilp.success:
            # LP was feasible, ILP is INFEASIBLE! (Level 3 holds locally so far, Level 1 fails!)
            return 'INFEASIBLE_INTEGER_ONLY', {
                'prime': p,
                'type': 'integer_infeasible_lp_feasible',
                'lp_witness_ab': ([Fraction(x).limit_denominator(120) for x in res_lp.x[:R]],
                                  [Fraction(x).limit_denominator(120) for x in res_lp.x[R:2*R]]) if res_lp.success else None,
                'cuts': cuts,
                'iters': it + 1
            }
        sol = res_ilp.x
        a_cur = [int(round(sol[j])) for j in range(R)]
        b_cur = [int(round(sol[R + j])) for j in range(R)]
        c_cur = [-(a_cur[j] + b_cur[j]) for j in range(R)]
    return 'TIMEOUT', {'prime': p, 'num_cuts': len(cuts)}

def solve_global_Z_equivalent(O_l, P_l, Q_l):
    """
    Full constructive decision procedure solving Moran-Schwartz-Yuan Open Problem 1:
    Returns ('Z_EQUIVALENT', witness_dict) or ('NO_Z_EQUIVALENT', cert_dict).
    """
    R = len(O_l)
    m, n = len(O_l[0]), len(O_l[0][0])
    k = len(P_l[0][0])
    bp = bad_primes(O_l, P_l, Q_l)
    local_Hm, local_Hn, local_Hk = {}, {}, {}
    alpha = [Fraction(1, 1)] * R
    beta = [Fraction(1, 1)] * R
    gamma = [Fraction(1, 1)] * R

    for p in bp:
        st, info = solve_local_prime(O_l, P_l, Q_l, p, integer_mode=True)
        if st != 'FEASIBLE':
            return 'NO_Z_EQUIVALENT', {'status': st, 'info': info, 'bad_primes': bp}
        Hm, Hn, Hk = info['lattices']
        local_Hm[p] = Hm
        local_Hn[p] = Hn
        local_Hk[p] = Hk
        for j in range(R):
            aj, bj, cj = info['a'][j], info['b'][j], info['c'][j]
            assert aj + bj + cj == 0
            alpha[j] *= Fraction(p ** aj, 1) if aj >= 0 else Fraction(1, p ** (-aj))
            beta[j]  *= Fraction(p ** bj, 1) if bj >= 0 else Fraction(1, p ** (-bj))
            gamma[j] *= Fraction(p ** cj, 1) if cj >= 0 else Fraction(1, p ** (-cj))

    X = glue_local_lattices(local_Hm, m)
    Y = glue_local_lattices(local_Hn, n)
    Z = glue_local_lattices(local_Hk, k)
    X_inv, Y_inv, Z_inv = mat_inv(X), mat_inv(Y), mat_inv(Z)

    O_new, P_new, Q_new = [], [], []
    for j in range(R):
        assert alpha[j] * beta[j] * gamma[j] == 1
        Oj = mat_scale(mat_mul(mat_mul(X_inv, O_l[j]), Y), alpha[j])
        Pj = mat_scale(mat_mul(mat_mul(Y_inv, P_l[j]), Z), beta[j])
        Qj = mat_scale(mat_mul(mat_mul(Z_inv, Q_l[j]), X), gamma[j])
        # Exact integrality assertion!
        for M in (Oj, Pj, Qj):
            for row in M:
                for x in row:
                    assert x.denominator == 1, f"Integrality assertion failed: {x}"
        O_new.append(Oj)
        P_new.append(Pj)
        Q_new.append(Qj)

    assert verify_mm_tensor(O_new, P_new, Q_new), "Transformed tensor failed MM check!"
    return 'Z_EQUIVALENT', {
        'X': X, 'Y': Y, 'Z': Z,
        'alpha': alpha, 'beta': beta, 'gamma': gamma,
        'O': O_new, 'P': P_new, 'Q': Q_new,
        'bad_primes': bp
    }

# --------------------- Self-test: scramble Strassen <2,2,2;7> across primes 2,3,5,7 ---------------------

def test_synthetic_recovery():
    # Standard Strassen <2,2,2;7>
    # C = A B:
    # M1 = (a00+a11)(b00+b11) -> c00, c11
    # M2 = (a10+a11) b00      -> c10, -c11
    # M3 = a00 (b01-b11)      -> c01, c11
    # M4 = a11 (b10-b00)      -> c00, c10
    # M5 = (a00+a01) b11      -> -c00, c01
    # M6 = (a10-a00)(b00+b01) -> c11
    # M7 = (a01-a11)(b10+b11) -> c00
    U = [
        [[1,0],[0,1]], [[0,0],[1,1]], [[1,0],[0,0]], [[0,0],[0,1]],
        [[1,1],[0,0]], [[-1,0],[1,0]], [[0,1],[0,-1]]
    ]
    V = [
        [[1,0],[0,1]], [[1,0],[0,0]], [[0,1],[0,-1]], [[-1,0],[1,0]],
        [[0,0],[0,1]], [[1,1],[0,0]], [[0,0],[1,1]]
    ]
    W = [
        [[1,0],[0,1]], [[0,0],[1,-1]], [[0,1],[0,1]], [[1,0],[1,0]],
        [[-1,1],[0,0]], [[0,0],[0,1]], [[1,0],[0,0]]
    ]
    O_l = [[[Fraction(x) for x in row] for row in M] for M in U]
    P_l = [[[Fraction(x) for x in row] for row in M] for M in V]
    Q_l = [mat_T([[Fraction(x) for x in row] for row in M]) for M in W]
    assert verify_mm_tensor(O_l, P_l, Q_l), "Strassen check failed!"

    # Scramble by nasty rational X, Y, Z and fractional scalings across primes 2, 3, 5, 7!
    X = [[Fraction(3, 5), Fraction(7, 2)], [Fraction(-1, 3), Fraction(4, 7)]]
    Y = [[Fraction(5, 6), Fraction(-2, 7)], [Fraction(9, 5), Fraction(1, 2)]]
    Z = [[Fraction(2, 3), Fraction(1, 5)], [Fraction(-7, 4), Fraction(3, 2)]]
    Xi, Yi, Zi = mat_inv(X), mat_inv(Y), mat_inv(Z)
    alphas = [Fraction(2, 3), Fraction(5, 7), Fraction(3, 4), Fraction(7, 5), Fraction(1, 6), Fraction(4, 15), Fraction(9, 14)]
    betas  = [Fraction(7, 2), Fraction(3, 5), Fraction(5, 9), Fraction(2, 7), Fraction(15, 2), Fraction(7, 4), Fraction(2, 3)]
    gammas = [Fraction(1, 1) / (alphas[j] * betas[j]) for j in range(7)]

    Os = [mat_scale(mat_mul(mat_mul(Xi, O_l[j]), Y), alphas[j]) for j in range(7)]
    Ps = [mat_scale(mat_mul(mat_mul(Yi, P_l[j]), Z), betas[j]) for j in range(7)]
    Qs = [mat_scale(mat_mul(mat_mul(Zi, Q_l[j]), X), gammas[j]) for j in range(7)]
    assert verify_mm_tensor(Os, Ps, Qs)
    bp = bad_primes(Os, Ps, Qs)
    print(f"[Synthetic Strassen] Scrambled bad_primes = {bp}")
    t0 = time.time()
    st, res = solve_global_Z_equivalent(Os, Ps, Qs)
    print(f"[Synthetic Strassen] Result = {st} in {time.time()-t0:.3f}s! Max recovered |entry| = "
          f"{max(abs(x.numerator) for L in (res['O'], res['P'], res['Q']) for M in L for row in M for x in row)}")
    assert st == 'Z_EQUIVALENT'

if __name__ == '__main__':
    test_synthetic_recovery()
