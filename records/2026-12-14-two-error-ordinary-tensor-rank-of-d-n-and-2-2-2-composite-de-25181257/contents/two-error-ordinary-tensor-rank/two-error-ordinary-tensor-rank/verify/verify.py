#!/usr/bin/env python3
"""Exact zero-float verifier for:
  - Theorem 1A: Exact rank-1 two-error thresholds for D_h(2) (monomial 1/h vs general 1/2
                via Chebyshev-Pell witnesses, plus finite-precision error lower bound for h=3).
  - Theorem 1B: Two-error ordinary tensor rank bounds and exact regimes for D_h(n) and <2,2,2>.
  - Theorem 2:  Composite-denominator simultaneous cut classification:
                2A (all p = 2^e * r in {0, +-1} via Euclidean TU + Grassmann duality),
                2B (all p = 2^e * 3^f and p = 2^e * 3 * 5 in Z via R_r factorization).
  - Theorem 3:  Dedekind-domain O_K multi-prime rank, local-to-global DVR+CRT witnesses
                on Z[sqrt(-5)], Steinitz product dichotomy (primitive vs free + p3bar content),
                Z[i] vs Z[sqrt(-5)] separation at b=q=1, and coprime multi-prime witnesses.
  - Theorem 4:  Fixed-point Ring-MPC over Z/2^m Z (exact fractional compression + factorization
                entry-magnitude lower bound) and quantized modulo-ADC single-fold aliasing.

Standard library only (Python 3.9+). Zero floating-point arithmetic.
Refuses to run under -O (assertions disabled).
"""

if not __debug__:
    raise RuntimeError("verify.py refuses to run with assertions disabled (-O).")

from fractions import Fraction
import math
import sys
import time


# ==============================================================================
# 0. Exact Zero-Float Linear Algebra & Polynomial Primitives
# ==============================================================================

def rank_int(mat):
    """Exact rank over Q of an integer matrix via fraction-free Bareiss with full pivoting."""
    m = len(mat)
    if m == 0:
        return 0
    n = len(mat[0])
    A = [list(row) for row in mat]
    r = 0
    prev_piv = 1
    limit = m if m < n else n
    for k in range(limit):
        # Find any nonzero pivot in A[k:][k:]
        pi = pj = -1
        for i in range(k, m):
            row_i = A[i]
            for j in range(k, n):
                if row_i[j] != 0:
                    pi, pj = i, j
                    break
            if pi != -1:
                break
        if pi == -1:
            break
        if pi != k:
            A[k], A[pi] = A[pi], A[k]
        if pj != k:
            for i in range(m):
                A[i][k], A[i][pj] = A[i][pj], A[i][k]
        piv = A[k][k]
        for i in range(k + 1, m):
            aik = A[i][k]
            row_i = A[i]
            row_k = A[k]
            for j in range(k + 1, n):
                num = piv * row_i[j] - aik * row_k[j]
                assert num % prev_piv == 0
                row_i[j] = num // prev_piv
            row_i[k] = 0
        prev_piv = piv
        r += 1
    return r


def det_int(mat):
    """Exact determinant of a square integer matrix via Bareiss elimination."""
    n = len(mat)
    if n == 0:
        return 1
    A = [list(row) for row in mat]
    sign = 1
    prev_piv = 1
    for k in range(n):
        pi = -1
        for i in range(k, n):
            if A[i][k] != 0:
                pi = i
                break
        if pi == -1:
            return 0
        if pi != k:
            A[k], A[pi] = A[pi], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, n):
                num = piv * A[i][j] - aik * A[k][j]
                assert num % prev_piv == 0
                A[i][j] = num // prev_piv
            A[i][k] = 0
        prev_piv = piv
    return sign * A[n - 1][n - 1]


def inv_unimodular_int(mat):
    """Exact inverse of a square unimodular integer matrix (det in {+1, -1})."""
    n = len(mat)
    d = det_int(mat)
    assert d in (-1, 1), f"Matrix not unimodular: det={d}"
    # Gauss-Jordan over Fraction, assert integral result
    aug = [[Fraction(mat[i][j]) for j in range(n)] +
           [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for row in range(col, n):
            if aug[row][col] != 0:
                piv = row
                break
        assert piv != -1
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for row in range(n):
            if row != col and aug[row][col] != 0:
                f = aug[row][col]
                aug[row] = [aug[row][j] - f * aug[col][j] for j in range(2 * n)]
    inv_m = []
    for i in range(n):
        row = []
        for j in range(n, 2 * n):
            val = aug[i][j]
            assert val.denominator == 1
            row.append(val.numerator)
        inv_m.append(row)
    return inv_m


def centered_mod_int(x, M):
    """Centered remainder of integer x modulo positive integer M, in (-M/2, M/2]."""
    r = x % M
    if 2 * r > M:
        r -= M
    return r


def round_div_int(num, den):
    """Exact nearest integer to num / den (den > 0), breaking ties away from 0."""
    assert den > 0
    if num >= 0:
        return (num + den // 2) // den
    return -((-num + den // 2) // den)


def iroot_int(val, n):
    """Exact floor(val^(1/n)) for nonnegative integer val and positive integer n."""
    assert val >= 0 and n >= 1
    if val < 2:
        return val
    lo, hi = 1, 1
    while hi ** n <= val:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** n <= val:
            lo = mid
        else:
            hi = mid
    return lo


# Integer polynomial arithmetic over Z[X]: list of ints [c0, c1, ...], trimmed.
def p_trim(a):
    res = list(a)
    while res and res[-1] == 0:
        res.pop()
    return res


def p_deg(a):
    a = p_trim(a)
    return len(a) - 1  # -1 for zero polynomial


def p_add(a, b):
    n = max(len(a), len(b))
    res = [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
    return p_trim(res)


def p_sub(a, b):
    n = max(len(a), len(b))
    res = [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)]
    return p_trim(res)


def p_neg(a):
    return [-c for c in a]


def p_mul(a, b):
    a, b = p_trim(a), p_trim(b)
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                res[i + j] += ca * cb
    return p_trim(res)


def p_exact_div(a, b):
    """Exact division a / b in Z[X] where b has leading coefficient +-1."""
    a = p_trim(a)
    b = p_trim(b)
    assert b and b[-1] in (-1, 1)
    db = len(b) - 1
    lc = b[-1]
    rem = list(a)
    if len(rem) < len(b):
        assert not rem
        return []
    q = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        c = rem[i] * lc
        q[i - db] = c
        if c:
            for j in range(db + 1):
                rem[i - db + j] -= c * b[j]
    assert not p_trim(rem), f"Nonzero remainder in exact Z[X] division: {rem}"
    return p_trim(q)


def p_eval(a, x):
    val = 0
    for c in reversed(a):
        val = val * x + c
    return val


def pmat_mul(A, B):
    r = len(A)
    C = [[[] for _ in range(r)] for _ in range(r)]
    for i in range(r):
        for j in range(r):
            acc = []
            for k in range(r):
                if A[i][k] and B[k][j]:
                    acc = p_add(acc, p_mul(A[i][k], B[k][j]))
            C[i][j] = acc
    return C


def pmat_det(M):
    """Exact determinant of a small r x r matrix over Z[X] (r <= 5)."""
    r = len(M)
    if r == 0:
        return [1]
    if r == 1:
        return p_trim(M[0][0])
    if r == 2:
        return p_sub(p_mul(M[0][0], M[1][1]), p_mul(M[0][1], M[1][0]))
    acc = []
    for j in range(r):
        if not M[0][j]:
            continue
        sub = [[M[i][c] for c in range(r) if c != j] for i in range(1, r)]
        term = p_mul(M[0][j], pmat_det(sub))
        acc = p_add(acc, term) if (j % 2 == 0) else p_sub(acc, term)
    return acc


def pmat_adj(M):
    """Exact classical adjugate matrix over Z[X]."""
    r = len(M)
    adj = [[[] for _ in range(r)] for _ in range(r)]
    for i in range(r):
        for j in range(r):
            sub = [[M[u][v] for v in range(r) if v != j] for u in range(r) if u != i]
            cof = pmat_det(sub)
            if (i + j) % 2 == 1:
                cof = p_neg(cof)
            adj[j][i] = cof
    return adj


# ==============================================================================
# 1. Theorem 1A: Exact Rank-1 Two-Error Thresholds for D_h(2)
# ==============================================================================

def verify_monomial_dh2_factors(h, b, q, u1, u_other, expected_rsq=None):
    """Verify a monomial rank-1 witness for D_h(2) given factor vectors u1, u_other."""
    D = 1 << b
    Q = 1 << q
    err_sq = Fraction(0)
    for mask in range(1 << h):
        b0 = mask & 1
        prod = u1[b0]
        for k in range(1, h):
            prod *= u_other[(mask >> k) & 1]
        assert (prod * D).denominator == 1
        target = 1 if (mask == 0 or mask == (1 << h) - 1) else 0
        diff = target - prod
        num = (diff * D).numerator
        assert (diff * D).denominator == 1
        rem_int = centered_mod_int(num, D * Q)
        err_sq += Fraction(rem_int * rem_int, D * D)
    rel_err_sq = err_sq / 2
    if expected_rsq is not None:
        assert rel_err_sq == expected_rsq
    return rel_err_sq


def verify_monomial_dh2(h, q):
    """Verify optimal signed-power-of-2 rank-1 witness for D_h(2) at b = (h-1)*q."""
    b = (h - 1) * q
    D = 1 << b
    Q = 1 << q
    u1 = [Fraction(1), Fraction(1, D)]
    u_other = [Fraction(1), Fraction(Q)]
    expected = Fraction((1 + Fraction(1, 4 ** q)) ** (h - 1) - 1, 2)
    return verify_monomial_dh2_factors(h, b, q, u1, u_other, expected_rsq=expected)


def verify_cp_dh2_witness(h, b, q, W, alpha, max_rsq=Fraction(1, 10000), check_full_h3=False):
    """Verify a Chebyshev-Pell rank-1 witness (b, q, W, alpha) for D_h(2)."""
    assert h >= 3 and b > q > 0 and len(W) == h + 1
    m = b + q
    M = 1 << m
    D = 1 << b
    assert W[0] % 2 == 1
    # Verify exact Cassini identity W_{r-1}*W_{r+1} - W_r^2 == 2^m
    for r in range(1, h):
        assert W[r - 1] * W[r + 1] - W[r] * W[r] == M
    # Verify exact rank-1 congruence mod M = 2^(b+q)
    for r in range(h + 1):
        assert (W[r] - W[0] * pow(alpha, r, M)) % M == 0
    err_sq = Fraction(W[0] - D, D) ** 2 + Fraction(W[h] - D, D) ** 2
    for r in range(1, h):
        err_sq += math.comb(h, r) * (Fraction(W[r], D) ** 2)
    rel_err_sq = err_sq / 2
    if max_rsq is not None:
        assert rel_err_sq < max_rsq, f"h={h}: rel_err_sq={rel_err_sq} >= {max_rsq}"
    if check_full_h3 and h == 3:
        rhs = Fraction(1, 1 << (b - q))
        s = 2 * rel_err_sq
        assert (rhs - 2 * s <= 0) or (s >= (rhs - 2 * s) ** 2)
        u = [Fraction(1), Fraction(alpha)]
        full_err_sq = Fraction(0)
        for i0 in range(2):
            for i1 in range(2):
                for i2 in range(2):
                    z_val = Fraction(W[0], D) * u[i0] * u[i1] * u[i2]
                    assert (z_val * D).denominator == 1
                    y_val = 1 if (i0 == i1 == i2) else 0
                    diff_int = (y_val - z_val) * D
                    assert diff_int.denominator == 1
                    rem = centered_mod_int(diff_int.numerator, M)
                    full_err_sq += Fraction(rem * rem, D * D)
        assert full_err_sq / 2 == rel_err_sq
    return rel_err_sq


def chebyshev_pell_dh2(h, t, k_half, j_odd):
    """Construct exact Chebyshev-Pell rank-1 witness for D_h(2) with parameter t >= 3.
    Uses L = Q(sqrt(d)), d = 2^(2t-2) + 1, K = 2^(2t) + 2,
    eps_unit = 2^(t-1) + sqrt(d) (norm -1), pi_0 = ((2^(t-1)+1) + sqrt(d))/2 (norm 2^(t-2)).
    Computes z = 2 * pi_0^(2*k_half) * eps_unit^(j_odd) = a + y*sqrt(d) in exact integers.
    """
    assert h >= 3 and t >= 3 and k_half >= 1 and (j_odd % 2 == 1)
    d = (1 << (2 * t - 2)) + 1
    K = (1 << (2 * t)) + 2

    def mul_qd(x, y):
        return (x[0] * y[0] + d * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def pow_qd(base, exp):
        res = (Fraction(1), Fraction(0))
        b_cur = base
        e = exp
        while e > 0:
            if e & 1:
                res = mul_qd(res, b_cur)
            b_cur = mul_qd(b_cur, b_cur)
            e >>= 1
        return res

    pi0 = (Fraction((1 << (t - 1)) + 1, 2), Fraction(1, 2))
    eps_u = (Fraction(1 << (t - 1)), Fraction(1))
    eps_u_inv = (Fraction(-(1 << (t - 1)), 1), Fraction(1))  # since N(eps_u) = -1

    z = pow_qd(pi0, 2 * k_half)
    if j_odd > 0:
        z = mul_qd(z, pow_qd(eps_u, j_odd))
    else:
        z = mul_qd(z, pow_qd(eps_u_inv, -j_odd))
    z2 = (2 * z[0], 2 * z[1])
    assert z2[0].denominator == 1 and z2[1].denominator == 1
    a = z2[0].numerator
    y = z2[1].numerator
    if y < 0:
        a, y = -a, -y
    E = 2 * k_half * (t - 2) + 2
    assert a * a - d * y * y == -(1 << E)
    assert (a % 2 == 1) and (y % 2 == 1)

    m = E + 2 * t
    assert m % 2 == 0
    M = 1 << m
    b = m // 2 + (h - 2) * t
    q = m // 2 - (h - 2) * t
    assert b > q > 0

    W = [0] * (h + 1)
    W[0] = y
    num_w1 = K * y - (1 << (t + 1)) * a
    assert num_w1 % 2 == 0
    W[1] = num_w1 // 2
    for r in range(1, h):
        W[r + 1] = K * W[r] - W[r - 1]
    alpha = (W[1] * pow(W[0], -1, M)) % M
    rel_err_sq = verify_cp_dh2_witness(h, b, q, W, alpha, max_rsq=None, check_full_h3=False)
    return b, q, W, alpha, rel_err_sq


def check_theorem1a():
    # (i) Monomial optimal witnesses for h = 2..8
    monomial_errs = {}
    for h in range(2, 9):
        monomial_errs[h] = verify_monomial_dh2(h, q=4)
    # (ii) Chebyshev-Pell general rank-1 witnesses at t=5 for h=3..8 (all rho > 0.455, eps < 1/100)
    cp_specs = [
        (3, 222, -223),
        (4, 111, -109),
        (5, 222, -221),
        (6, 111, -107),
        (7, 222, -219),
        (8, 111, -105),
    ]
    best_cp = {}
    for h, k_half, j_odd in cp_specs:
        b, q, W, alpha, _ = chebyshev_pell_dh2(h, 5, k_half, j_odd)
        assert 20 * q > 9 * (b + q), f"h={h}: rho={q}/{b+q} too small"
        rsq = verify_cp_dh2_witness(h, b, q, W, alpha, max_rsq=Fraction(1, 10000), check_full_h3=(h == 3))
        best_cp[h] = (b, q, j_odd, rsq)

    # (iii) Smaller concrete h=3 witness with rho > 1/3 (t=3, K=66, d=17)
    b_s, q_s, W_s, alpha_s, _ = chebyshev_pell_dh2(3, 3, 34, -35)
    assert 3 * q_s > (b_s + q_s)  # rho > 1/3 strictly!
    rsq_s = verify_cp_dh2_witness(3, b_s, q_s, W_s, alpha_s, max_rsq=Fraction(1, 16), check_full_h3=True)
    best_s = (b_s, q_s, W_s, alpha_s, rsq_s)

    return monomial_errs, best_cp, best_s


# ==============================================================================
# 2. Theorem 1B: Two-Error Ordinary Tensor Rank Bounds and Exact Regimes for D_h(n) and <2,2,2>
# ==============================================================================

def verify_mm222_witness(b, q, factors):
    """Exact verification of all 64 entries of a rank-r tensor approximation to <2,2,2>."""
    D = 1 << b
    Q = 1 << q
    M = D * Q
    err_sq = Fraction(0)
    for a in range(4):
        i, j = divmod(a, 2)
        for c in range(4):
            jp, k = divmod(c, 2)
            for e in range(4):
                kp, ip = divmod(e, 2)
                y = 1 if (j == jp and k == kp and i == ip) else 0
                z = Fraction(0)
                for u, v, w in factors:
                    z += u[a] * v[c] * w[e]
                dz = z * D
                assert dz.denominator == 1
                diff_int = y * D - dz.numerator
                rem = centered_mod_int(diff_int, M)
                err_sq += Fraction(rem * rem, D * D)
    return err_sq / 8  # ||<2,2,2>||_F^2 = 8


def build_mm222_staircase(t):
    """Build exact rank-1 (rho=1/8), rank-2 (rho=1/4), rank-4 (rho=1/2), rank-6 (rho=3/4)
    witnesses for 2x2 matrix multiplication <2,2,2>.
    """
    def wire_r1(exp_a):
        return ([Fraction(1), Fraction(1 << exp_a)], [Fraction(1), Fraction(1, 1 << exp_a)])

    # (a) rho = 1/8 (b=7t, q=t), rank 1
    u12, v12 = wire_r1(4 * t)
    u23, v23 = wire_r1(2 * t)
    u31, v31 = wire_r1(t)
    f1 = (
        [v31[i] * u12[j] for i in range(2) for j in range(2)],
        [v12[jp] * u23[k] for jp in range(2) for k in range(2)],
        [v23[kp] * u31[ip] for kp in range(2) for ip in range(2)],
    )
    rsq_1 = verify_mm222_witness(7 * t, t, [f1])
    exp_1 = Fraction(sum((8 - k) * Fraction(1, 4 ** (k * t)) for k in range(1, 8)), 8)
    assert rsq_1 == exp_1

    # (b) rho = 1/4 (b=3t, q=t), EXACT rank 2 (lower bound >= 2 from simultaneous saturation)
    u12, v12 = wire_r1(2 * t)
    u23, v23 = wire_r1(t)
    factors_2 = []
    for idx in range(2):
        u = [(1 if i == idx else 0) * u12[j] for i in range(2) for j in range(2)]
        v = [v12[jp] * u23[k] for jp in range(2) for k in range(2)]
        w = [v23[kp] * (1 if ip == idx else 0) for kp in range(2) for ip in range(2)]
        factors_2.append((u, v, w))
    rsq_2 = verify_mm222_witness(3 * t, t, factors_2)
    exp_2 = Fraction(3 * Fraction(1, 4 ** t) + 2 * Fraction(1, 4 ** (2 * t)) + Fraction(1, 4 ** (3 * t)), 4)
    assert rsq_2 == exp_2

    # (c) rho = 1/2 (b=t, q=t), rank 4 (lower bound >= 3)
    u12, v12 = wire_r1(t)
    factors_4 = []
    for idx_k in range(2):
        for idx_i in range(2):
            u = [(1 if i == idx_i else 0) * u12[j] for i in range(2) for j in range(2)]
            v = [v12[jp] * (1 if k == idx_k else 0) for jp in range(2) for k in range(2)]
            w = [Fraction(1 if (kp == idx_k and ip == idx_i) else 0) for kp in range(2) for ip in range(2)]
            factors_4.append((u, v, w))
    rsq_4 = verify_mm222_witness(t, t, factors_4)
    assert rsq_4 == Fraction(1, 2 * (4 ** t))

    # (d) rho = 3/4 (b=t, q=3t), rank 6 < 7 (lower bound >= 4; strictly below ordinary & border rank 7)
    x = Fraction(1, 1 << t)
    invx = Fraction(1 << t)
    Z4 = [
        [Fraction(1), Fraction(0), Fraction(0), -(invx ** 3)],
        [-x, Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), -x, Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), -x, Fraction(1)],
    ]
    # Rank-1 basis M1, M2, M3 of the 3-dim row space of Z4 (reshaped to 2x2):
    M1_a, M1_b = [Fraction(1), Fraction(0)], [-x, Fraction(1)]
    M2_a, M2_b = [Fraction(1), -(invx ** 2)], [Fraction(1), Fraction(0)]
    M3_a, M3_b = [Fraction(1), -(invx ** 2)], [Fraction(0), Fraction(1)]
    u1, u2, u3 = [], [], []
    for row in Z4:
        c2 = -(x * x) * row[2]
        c3 = -(x * x) * row[3]
        c1 = row[1] - c3
        assert c1 * (-x) + c2 == row[0]
        u1.append(c1)
        u2.append(c2)
        u3.append(c3)
    factors_6 = []
    for u_vec, a_vec, b_vec in [(u1, M1_a, M1_b), (u2, M2_a, M2_b), (u3, M3_a, M3_b)]:
        for idx_k in range(2):
            f_v = [b_vec[jp] * (1 if k == idx_k else 0) for jp in range(2) for k in range(2)]
            f_w = [(1 if kp == idx_k else 0) * a_vec[ip] for kp in range(2) for ip in range(2)]
            factors_6.append((u_vec, f_v, f_w))
    rsq_6 = verify_mm222_witness(t, 3 * t, factors_6)
    assert rsq_6 == Fraction(3, 4 * (4 ** t))

    # Window upper bound for <2,2,2> is (1 / (8*sqrt(2)))^2 = 1/128
    win_sq = Fraction(1, 128)
    if t >= 4:
        assert rsq_1 <= win_sq
        assert rsq_2 <= win_sq
        assert rsq_4 <= win_sq
        assert rsq_6 <= win_sq
    return rsq_1, rsq_2, rsq_4, rsq_6


def check_theorem1b(cp_h3_tuple):
    # (i) D_3(n) for n=2,3,4,5 via floor(n/2) Chebyshev-Pell pairs + (n%2) singleton
    b3, q3, j3, rsq3 = cp_h3_tuple
    dhn_errs = {}
    for n in (2, 3, 4, 5):
        pairs = n // 2
        rank_upper = (n + 1) // 2
        # Total squared error = pairs * (2 * rsq3), divided by ||D_3(n)||_F^2 = n:
        rel_sq = Fraction(2 * pairs, n) * rsq3
        assert rel_sq < Fraction(1, 10000)
        dhn_errs[n] = (rank_upper, rel_sq)
    # (ii) <2,2,2> staircase at t=4 (minimal window t) and t=5
    errs_t4 = build_mm222_staircase(4)
    errs_t5 = build_mm222_staircase(5)
    return dhn_errs, errs_t4, errs_t5


# ==============================================================================
# 3. Theorem 2: Composite-Denominator Simultaneous Cut Classification
# ==============================================================================

def tu_cyclic_V(k, r):
    """Recursive Euclidean TU + Grassmann-duality construction of a k x r totally
    unimodular matrix V in {0, +-1}^{k x r} whose every cyclically contiguous
    k x k submatrix has determinant +-1.
    """
    assert 1 <= k <= r
    if k == r:
        return [[1 if i == j else 0 for j in range(k)] for i in range(k)]
    s = r - k
    if s >= k:
        V_small = tu_cyclic_V(k, r - k)
        return [row + row[:k] for row in V_small]
    # 1 <= s < k: Grassmann dual of W = tu_cyclic_V(s, r)
    W = tu_cyclic_V(s, r)
    W0 = [row[:s] for row in W]
    W0_inv = inv_unimodular_int(W0)
    # A = W0_inv * W[:, s:] (size s x k)
    A = [
        [sum(W0_inv[i][t] * W[t][s + j] for t in range(s)) for j in range(k)]
        for i in range(s)
    ]
    V = [[-A[j][i] for j in range(s)] + [1 if j == i else 0 for j in range(k)] for i in range(k)]
    return V


def verify_tu_cyclic_V(V, k, r):
    """Verify k x r matrix V has entries in {0, +-1} and all r cyclic k x k minors in {+-1}."""
    assert len(V) == k and all(len(row) == r for row in V)
    for row in V:
        for val in row:
            assert val in (-1, 0, 1)
    for j in range(r):
        Ij = [(j - k + t) % r for t in range(k)]
        V_Ij = [[V[row_i][col_idx] for col_idx in Ij] for row_i in range(k)]
        assert det_int(V_Ij) in (-1, 1)


def build_C1_tu(k, r):
    """Build C_1(X) = U_0 + X * L in R_r(k) with all entries in {0, +-1} and
    Smith normal form (1^(r-k), (1-X)^k).
    """
    assert 0 <= k <= r
    if k == 0:
        return [[[1] if i == j else [] for j in range(r)] for i in range(r)]
    if k == r:
        return [[[1, -1] if i == j else [] for j in range(r)] for i in range(r)]
    V = tu_cyclic_V(k, r)
    verify_tu_cyclic_V(V, k, r)
    C = [[[] for _ in range(r)] for _ in range(r)]
    for j in range(r):
        C[j][j] = [1]
        Ij = [(j - k + t) % r for t in range(k)]
        V_Ij = [[V[row_i][col_idx] for col_idx in Ij] for row_i in range(k)]
        V_Ij_inv = inv_unimodular_int(V_Ij)
        # sol = - V_Ij_inv * V[:, j]
        sol = [-sum(V_Ij_inv[i][t] * V[t][j] for t in range(k)) for i in range(k)]
        for idx, u in enumerate(Ij):
            val = sol[idx]
            assert val in (-1, 0, 1)
            if val != 0:
                if u < j:
                    C[u][j] = [val]
                else:
                    C[u][j] = [0, val]
    return C


def build_single_factor(r, Q):
    """Build A(X) in R_r(deg Q) with det(A) == Q(X) for prime r and Q in Z[X]
    satisfying Q(0) = 1, LC(Q) in {+1, -1}, deg(Q) >= 1.
    """
    Q = p_trim(Q)
    d = p_deg(Q)
    assert d >= 1 and Q[0] == 1 and Q[-1] in (-1, 1)
    A = [[[] for _ in range(r)] for _ in range(r)]
    q0, t0 = divmod(d, r)
    if t0 != 0:
        # Hamiltonian prime-cycle companion matrix along u_{m+1} = (u_m + t0) mod r
        assert math.gcd(t0, r) == 1
        order = [(m * t0) % r for m in range(r)]
        # Diagonal = 1
        for i in range(r):
            A[i][i] = [1]
        # Edges u_m -> u_{m+1}: put -X^(e_m) where e_m = (d + u_m - u_{m+1}) // r?
        # Wait: exact cycle product is (-1)^(r-1) * prod A[u_{m+1}, u_m]!
        # Check degree bound of A[u, v]: deg <= floor((d + u - v) / r).
        # For u = u_{m+1}, v = u_m: u - v = t0 (if u > v) or t0 - r (if u < v):
        # Wait: if u = (v + t0) mod r:
        #   if v + t0 < r: u - v = t0, so floor((d + t0)/r) = floor((q0*r + 2*t0)/r).
        #   Better: walk backwards! v = (u + t0) mod r => u - v = -t0 (if u+t0 < r) or r - t0 (if u+t0 >= r).
        #   Then (d + u - v) = q0*r + t0 + (-t0) = q0*r (exact multiple of r!) if u+t0 < r,
        #   and (d + u - v) = (q0 + 1)*r (exact multiple of r!) if u+t0 >= r!!
        # Sum of those r exact exponents = q0*(r - t0) + (q0 + 1)*t0 = q0*r + t0 = d!!
        # Check! Each edge (u, v) with v = (u + t0) mod r has exact exponent e(u) = (d + u - v) // r!
        # Put on edges along the Hamiltonian cycle starting at u_0 = 0, ending at u_{r-1} -> u_0:
        #   For m = 0..r-2: A[u_m, u_{m+1}] = -X^{e(u_m)} (Wait: u_{m+1} = (u_m + t0) mod r).
        #   At the closing edge (u_{r-1}, u_0): put polynomial S(X) so det A = 1 + ... = Q(X)!
        #   Let us check exact minors! Better: use exact polynomial expansion of det along the cycle!
        #   Along the cycle u_0 -> u_1 -> ... -> u_{r-1} -> u_0 (where u_{m+1} = (u_m + t0) mod r):
        #   Set A[u_m, u_{m+1}] = X^{e_m} (m = 0..r-2), and we also put intermediate chord entries
        #   from u_{r-1} to EVERY u_m (m = 0..r-1) to build all powers of Q(X)!!
        #   Check degree bound for A[u_{r-1}, u_m]:
        #   For each m in 0..r-1, the path from u_m to u_{r-1} has exponent sum E_m = sum_{s=m}^{r-2} e_s!
        #   Look at E_m + floor((d + u_{r-1} - u_m)/r):
        #     Wait: sum_{s=m}^{r-2} (d + u_s - u_{s+1}) = (r - 1 - m)*d + u_m - u_{r-1},
        #     so E_m = ((r - 1 - m)*d + u_m - u_{r-1}) // r = ... EXACTLY!
        #     Wait: e_s = (d + u_s - u_{s+1}) / r is an INTEGER for every s!
        #     So E_m = sum_{s=m}^{r-2} e_s = ((r - 1 - m)*d + u_m - u_{r-1}) / r!
        #     Therefore E_m + (d + u_{r-1} - u_m) / r = (r - m) * d / r? NO, check:
        #     For the cycle u_m -> u_{m+1} -> ... -> u_{r-1} -> u_m (length r - m):
        #     Its exponent sum is E_m + deg(A[u_{r-1}, u_m]) <= E_m + floor((d + u_{r-1} - u_m)/r)
        #       = floor( ((r-m)*d) / r )!!
        #     As m runs from r-1 down to 0, E_m runs through 0 = E_{r-1} < E_{r-2} < ... < E_0 < d,
        #     and for each term c_k X^k of Q(X) - 1 (1 <= k <= d):
        #     Pick the LARGEST m such that k >= E_m (no, pick the unique m where E_m <= k <= E_m + max_deg_m)!
        #     Check! Since e_m >= q0 and for m=0: E_0 + e_{r-1} = d (exact!),
        #     every k in [1, d] lies in [E_m, E_m + max_deg_m] for some m!
        u_seq = [(m * t0) % r for m in range(r)]
        e_edge = []
        for m in range(r):
            u = u_seq[m]
            v = u_seq[(m + 1) % r]
            num = d + u - v
            assert num % r == 0
            e_edge.append(num // r)
        assert sum(e_edge) == d
        # Set sub-cycle edges A[u_m, u_{m+1}] = -X^{e_m} for m = 0..r-2 (Wait: check constant term!)
        # If e_m == 0 (happens when q0 == 0 and u_m + t0 < r): then u_m < u_{m+1}, so it is STRICTLY UPPER TRIANGULAR -> allowed in C(0)!!
        # If e_m >= 1: constant term is 0 -> allowed anywhere!
        for m in range(r - 1):
            em = e_edge[m]
            A[u_seq[m]][u_seq[m + 1]] = [0] * em + [-1]
        # Compute E_m = sum_{s=m}^{r-2} e_edge[s] (exponent along path u_m -> ... -> u_{r-1})
        E_path = [0] * r
        for m in range(r - 2, -1, -1):
            E_path[m] = E_path[m + 1] + e_edge[m]
        # Note: With A[u_m, u_{m+1}] = -X^{e_m} and diagonal 1, expanding det along row u_{r-1}:
        # The cofactor of A[u_{r-1}, u_m] is EXACTLY +X^{E_path[m]}!!
        # Check sign: cycle u_m -> u_{m+1} -> ... -> u_{r-1} -> u_m has length L = r - m,
        # permutation sign (-1)^{L-1}, product of (L-1) entries (-X^{e_s}) has sign (-1)^{L-1},
        # product of signs = (-1)^{2(L-1)} = +1 IDENTICALLY!!
        # So det(A) = 1 + sum_{m=0}^{r-1} (A[u_{r-1}, u_m] - delta_{m,r-1}) * X^{E_path[m]}!!
        # Wait: for m = r-1, diagonal entry A[u_{r-1}, u_{r-1}] = 1 + R_{r-1}(X) (constant term 1!).
        # For each k in 1..d with Q[k] != 0, assign Q[k] * X^{k - E_path[m]} to A[u_{r-1}, u_m]
        # for an m satisfying:
        #   (1) k >= E_path[m],
        #   (2) k - E_path[m] <= (d + u_{r-1} - u_m) // r,
        #   (3) if k == E_path[m] (constant term!), then u_{r-1} < u_m (strictly upper triangular!).
        u_last = u_seq[r - 1]
        for k in range(1, d + 1):
            ck = Q[k]
            if ck == 0:
                continue
            placed = False
            for m in range(r - 1, -1, -1):
                deg_needed = k - E_path[m]
                if deg_needed < 0:
                    continue
                max_deg = (d + u_last - u_seq[m]) // r
                if deg_needed > max_deg:
                    continue
                if deg_needed == 0 and u_last >= u_seq[m]:
                    continue
                term = [0] * deg_needed + [ck]
                A[u_last][u_seq[m]] = p_add(A[u_last][u_seq[m]], term)
                placed = True
                break
            assert placed, f"Could not place term X^{k} for r={r}, d={d}"
    else:
        # r | d: d = q0 * r (q0 >= 1). Exact mod-X^{q0} decomposition!
        # Put subdiagonal A[i, i-1] = -X^{q0} (i=1..r-1), diagonal A[i, i] = 1 + X^{q0} (i=1..r-1),
        # and expand Q(X) in base (1 + X^{q0})? Even simpler:
        # Set A[i, i] = 1 (i=1..r-1), A[i, i+1] = -X^{q0} (i=0..r-2), and last row A[r-1, j] for j=0..r-1!
        # Check degree bound for A[i, i+1]: floor((q0*r - 1)/r) = q0 - 1 (OOPS! Cannot put X^{q0} above diagonal!).
        # Instead put A[i+1, i] = -X^{q0} (BELOW diagonal! floor((q0*r + 1)/r) = q0 -> ALLOWED!!).
        # And put entries in ROW 0: A[0, j] has max degree floor((q0*r - j)/r) = q0 (j=0) or q0 - 1 (j >= 1)!
        # WAIT: expand det along row 0!
        # Path from col j down subdiagonal to row 0? No, subdiagonal goes (i+1, i) i.e. col i -> row i+1!
        # So col 0 -> row 1 -> col 1 -> ... -> row j -> col j (length j+1) closes with A[0, j]!!
        # Its cofactor is (+1) * (X^{q0})^j = X^{j * q0}!!
        # Check allowed degree for A[0, j] * X^{j * q0}:
        #   j = 0: deg(A[0,0]) <= q0 -> covers X^0..X^{q0} (wait: constant term is 1!)
        #   j = 1: deg(A[0,1]) <= q0 - 1 -> covers X^{q0} .. X^{2*q0 - 1}
        #   ...
        #   j = r - 1: deg(A[0, r-1]) <= q0 - 1 -> covers X^{(r-1)*q0} .. X^{r*q0 - 1}!
        # WAIT: What about the top term X^{r*q0} = X^d?!
        # To get X^{r*q0}, put 1 + X^{q0} on diagonal A[i, i] (i=1..r-1), and X^{q0} on A[0, 0] with LC(Q)!!
        # Check! With A[i, i] = 1 + X^{q0} (i=1..r-1), A[i+1, i] = -X^{q0} (i=0..r-2):
        # The cofactor of A[0, j] is X^{j * q0} * (1 + X^{q0})^{r - 1 - j}!!
        # Since { X^{j*q0} (1 + X^{q0})^{r-1-j} }_{j=0}^{r-1} is a UNIMODULAR basis of span{1, X^{q0}, ..., X^{(r-1)q0}},
        # writing Q(X) = LC(Q) * X^{q0} * (1 + X^{q0})^{r-1} + R(X) leaves deg(R) <= r*q0 - 1!!
        # Then write R(X) = sum_{j=0}^{r-1} c_j(X) * X^{j*q0} (deg c_j <= q0 - 1, c_0(0) = 1),
        # and convert from basis {X^{j*q0}} to {X^{j*q0} (1 + X^{q0})^{r-1-j}} via exact upper-triangular
        # binomial inversion (pure integers, preserving deg <= q0 - 1)!!
        # CHECK A[0, 0]: c_0(X) + LC(Q)*X^{q0} has constant term 1 and deg <= q0!
        # CHECK A[0, j] (j >= 1): deg <= q0 - 1!
        # CHECK A[i, i] (i >= 1): 1 + X^{q0} has constant term 1 and deg = q0 <= floor((q0*r)/r)!
        # CHECK A[i+1, i]: -X^{q0} has constant term 0 and deg = q0 <= floor((q0*r + 1)/r)!
        lc = Q[-1]
        # Build (1 + X^{q0})^m
        one_plus = [1] + [0] * (q0 - 1) + [1]
        pows = [[1]]
        for _ in range(r - 1):
            pows.append(p_mul(pows[-1], one_plus))
        # Subtract lc * X^{q0} * (1 + X^{q0})^{r-1} from Q(X):
        lead_term = p_mul([0] * q0 + [lc], pows[r - 1])
        R = p_sub(Q, lead_term)
        assert p_deg(R) <= d - 1
        # Split R(X) = sum_{j=0}^{r-1} g_j(X) * X^{j*q0} with deg(g_j) <= q0 - 1:
        # Express R(X) = sum_{j=0}^{r-1} h_j(X) * X^{j*q0} * (1 + X^{q0})^{r-1-j}
        # working from j = 0 up to j = r - 1!
        rem = list(R)
        h = []
        for j in range(r):
            # Take terms of rem in degrees [j*q0, (j+1)*q0 - 1]:
            lo_d = j * q0
            hi_d = (j + 1) * q0
            hj = p_trim([rem[k] if k < len(rem) else 0 for k in range(lo_d, hi_d)])
            h.append(hj)
            # Subtract hj * X^{j*q0} * (1 + X^{q0})^{r-1-j}:
            sub_term = p_mul(p_mul(hj, [0] * lo_d + [1]), pows[r - 1 - j])
            rem = p_sub(rem, sub_term)
        assert not p_trim(rem)
        A[0][0] = p_add(h[0], [0] * q0 + [lc])
        for j in range(1, r):
            A[0][j] = h[j]
        for i in range(1, r):
            A[i][i] = one_plus
            A[i][i - 1] = [0] * q0 + [-1]

    # Verify membership in R_r(d) and exact det(A) == Q(X)
    for u in range(r):
        for v in range(r):
            p = A[u][v]
            if u == v:
                assert p and p[0] == 1
            elif u > v:
                assert (not p) or p[0] == 0
            assert p_deg(p) <= (d + u - v) // r
    assert pmat_det(A) == Q
    return A


def build_block_circulant_matrix(C_poly, P, r):
    """Expand r x r polynomial matrix C_poly(X) mod (X^P - 1) into a (P*r) x (P*r) integer matrix."""
    p = P * r
    blocks = [[[0] * r for _ in range(r)] for _ in range(P)]
    for u in range(r):
        for v in range(r):
            for deg_k, coeff in enumerate(C_poly[u][v]):
                if coeff != 0:
                    blocks[deg_k % P][u][v] += coeff
    B = [[0] * p for _ in range(p)]
    for a_blk in range(P):
        for b_blk in range(P):
            blk = blocks[(b_blk - a_blk) % P]
            for u in range(r):
                row_i = a_blk * r + u
                for v in range(r):
                    B[row_i][b_blk * r + v] = blk[u][v]
    return B


def partial_transpose_digits(B, radices, subset_mask):
    """Apply partial transpose on the digits indicated by subset_mask (bit d = digit d)."""
    p = len(B)
    k = len(radices)
    # Precompute mixed-radix digits for 0..p-1
    digits = []
    for x in range(p):
        ds = []
        tmp = x
        for rad in reversed(radices):
            ds.append(tmp % rad)
            tmp //= rad
        ds.reverse()
        digits.append(ds)
    # Place values
    weights = [1] * k
    for d_idx in range(k - 2, -1, -1):
        weights[d_idx] = weights[d_idx + 1] * radices[d_idx + 1]
    BT = [[0] * p for _ in range(p)]
    for i in range(p):
        di = digits[i]
        for j in range(p):
            dj = digits[j]
            ni = nj = 0
            for d_idx in range(k):
                if (subset_mask >> d_idx) & 1:
                    ni += dj[d_idx] * weights[d_idx]
                    nj += di[d_idx] * weights[d_idx]
                else:
                    ni += di[d_idx] * weights[d_idx]
                    nj += dj[d_idx] * weights[d_idx]
            BT[ni][nj] = B[i][j]
    return BT


def verify_composite_matrix(B, p, a, radices, require_signed_01=False, check_all_pt=True):
    """Verify band condition, diagonal=1, entry range, and exact rank a of all partial transposes."""
    assert len(B) == p and all(len(row) == p for row in B)
    max_upper = 0
    for i in range(p):
        assert B[i][i] == 1
        for j in range(p):
            val = B[i][j]
            if require_signed_01:
                assert val in (-1, 0, 1), f"Entry {val} outside {{-1,0,1}} at p={p}, a={a}"
            if (j - i) % p > p - a:
                assert val == 0, f"Band violated at p={p}, a={a}, ({i},{j}): {val}"
            if j > i and abs(val) > max_upper:
                max_upper = abs(val)
    if check_all_pt:
        k = len(radices)
        for mask in range(1 << k):
            BT = partial_transpose_digits(B, radices, mask)
            rk = rank_int(BT)
            assert rk == a, f"PT mask {mask} failed at p={p}, a={a}: rank={rk} != {a}"
    else:
        assert rank_int(B) == a
    return max_upper


def build_2a_matrix(e, r, a):
    """Theorem 2A closed-form {0, +-1} matrix for p = 2^e * r (prime r), coprime a."""
    P = 1 << e
    p = P * r
    assert 1 <= a < p and math.gcd(a, p) == 1
    N = p - a
    q_prime, k = divmod(N, r)
    assert 1 <= k <= r - 1
    C1 = build_C1_tu(k, r)
    # Scalar factor P_S(X) = prod_{bit j of q_prime == 1} (1 + X^{2^j})
    PS = [1]
    for j in range(e):
        if (q_prime >> j) & 1:
            PS = p_mul(PS, [1] + [0] * ((1 << j) - 1) + [1])
    C = [[p_mul(PS, C1[u][v]) for v in range(r)] for u in range(r)]
    return build_block_circulant_matrix(C, P, r)


def build_3smooth_matrix(e, f, a):
    """Theorem 2B closed-form integral matrix for p = 2^e * 3^f (f >= 1), coprime a."""
    r = 3
    P3 = 3 ** (f - 1)
    P = (1 << e) * P3
    p = P * 3
    assert 1 <= a < p and math.gcd(a, p) == 1
    N = p - a
    # Split off binary part in multiples of 3^f:
    q_bin, rem3 = divmod(N, 3 ** f)
    # Represent rem3 in [0, 3^f - 1] using k_c in {0, 1, 2, 3} with weights d_0=1, d_c = 2*3^{c-1}:
    weights = [1] + [2 * (3 ** (c - 1)) for c in range(1, f)]
    # Greedy from largest weight down works because sum_{i<c} 3*d_i = 3^c >= d_c!
    ks = [0] * f
    cur = rem3
    for c in range(f - 1, -1, -1):
        w = weights[c]
        cap_below = 3 ** c if c > 0 else 0
        # Choose k_c in {0,1,2,3} such that cur - k_c * w in [0, cap_below]
        chosen = -1
        for kc in range(4):
            if 0 <= cur - kc * w <= cap_below:
                chosen = kc
                break
        assert chosen != -1
        ks[c] = chosen
        cur -= chosen * w
    assert cur == 0
    # Multiply factors in R_3:
    C = build_C1_tu(ks[0], 3)
    for c in range(1, f):
        kc = ks[c]
        if kc == 0:
            continue
        # Phi_{3^c}(X) = 1 + X^{3^{c-1}} + X^{2*3^{c-1}}
        step = 3 ** (c - 1)
        Q = [0] * (2 * step + 1)
        Q[0] = 1
        Q[step] = 1
        Q[2 * step] = 1
        if kc == 3:
            F = [[Q if i == j else [] for j in range(3)] for i in range(3)]
        elif kc == 1:
            F = build_single_factor(3, Q)
        else:
            # kc == 2: normalized adjugate of A with det = Q
            A = build_single_factor(3, Q)
            F = pmat_adj(A)
        C = pmat_mul(C, F)
    # Multiply by scalar binary factors prod_{bit j of q_bin == 1} (1 + X^{2^j * 3^{f-1}})
    PS = [1]
    for j in range(e):
        if (q_bin >> j) & 1:
            deg_j = (1 << j) * P3
            PS = p_mul(PS, [1] + [0] * (deg_j - 1) + [1])
    C = [[p_mul(PS, C[u][v]) for v in range(3)] for u in range(3)]
    return build_block_circulant_matrix(C, P, 3)


def build_2e_3_5_matrix(e, a):
    """Theorem 2B closed-form integral matrix for p = 2^e * 3 * 5, coprime a."""
    r = 5
    P = 3 * (1 << e)
    p = 15 * (1 << e)
    assert 1 <= a < p and math.gcd(a, p) == 1
    N = p - a
    q_bin, rem15 = divmod(N, 15)
    # Represent rem15 in [0, 14] as k0 + 2*k1 with k0 in {0..5}, k1 in {0, 1, 4, 5}:
    chosen = None
    for k1 in (0, 1, 4, 5):
        k0 = rem15 - 2 * k1
        if 0 <= k0 <= 5:
            chosen = (k0, k1)
            break
    assert chosen is not None
    k0, k1 = chosen
    C = build_C1_tu(k0, 5)
    Q = [1, 1, 1]  # Phi_3(X) = 1 + X + X^2
    if k1 == 1:
        F = build_single_factor(5, Q)
    elif k1 == 4:
        F = pmat_adj(build_single_factor(5, Q))
    elif k1 == 5:
        F = [[Q if i == j else [] for j in range(5)] for i in range(5)]
    else:
        F = [[[1] if i == j else [] for j in range(5)] for i in range(5)]
    C = pmat_mul(C, F)
    PS = [1]
    for j in range(e):
        if (q_bin >> j) & 1:
            deg_j = 3 * (1 << j)
            PS = p_mul(PS, [1] + [0] * (deg_j - 1) + [1])
    C = [[p_mul(PS, C[u][v]) for v in range(5)] for u in range(5)]
    return build_block_circulant_matrix(C, P, 5)


def check_theorem2():
    # (i) Verify TU construction C_1(X) in {0, +-1} for all 2 <= r <= 19, 1 <= k < r (171 pairs)
    tu_pairs = 0
    for r in range(2, 20):
        for k in range(1, r):
            C1 = build_C1_tu(k, r)
            C1_at_1 = [[p_eval(C1[i][j], 1) for j in range(r)] for i in range(r)]
            assert rank_int(C1_at_1) == r - k
            tu_pairs += 1

    # (ii) Theorem 2A: All coprime a for p = 2^e * r in {10, 12, 14, 20, 22, 24, 26, 28}
    # checking ALL 2^{e+1} partial transposes + {0, +-1} entries!
    t2a_specs = [
        (1, 5, [2, 5]),
        (2, 3, [2, 2, 3]),
        (1, 7, [2, 7]),
        (2, 5, [2, 2, 5]),
        (1, 11, [2, 11]),
        (3, 3, [2, 2, 2, 3]),
        (1, 13, [2, 13]),
        (2, 7, [2, 2, 7]),
    ]
    t2a_cases = 0
    t2a_pts = 0
    for e, r, radices in t2a_specs:
        p = (1 << e) * r
        for a in range(1, p):
            if math.gcd(a, p) != 1:
                continue
            B = build_2a_matrix(e, r, a)
            m_up = verify_composite_matrix(B, p, a, radices, require_signed_01=True, check_all_pt=True)
            assert m_up <= 1
            t2a_cases += 1
            t2a_pts += (1 << len(radices))
    # Plus two larger Theorem 2A witnesses: p = 44 = 4*11 (a=15) and p = 56 = 8*7 (a=19)
    for (e, r, radices, a) in [(2, 11, [2, 2, 11], 15), (3, 7, [2, 2, 2, 7], 19)]:
        B = build_2a_matrix(e, r, a)
        m_up = verify_composite_matrix(B, (1 << e) * r, a, radices, require_signed_01=True, check_all_pt=False)
        assert m_up <= 1
        t2a_cases += 1

    # (iii) Theorem 2B: All coprime a for 3-smooth p in {9, 18, 27, 36} and p in {15, 30}
    # checking ALL 2^k partial transposes!
    t2b_cases = 0
    t2b_pts = 0
    t2b_max_MB = {}
    for e, f, radices in [(0, 2, [3, 3]), (1, 2, [2, 3, 3]), (0, 3, [3, 3, 3]), (2, 2, [2, 2, 3, 3])]:
        p = (1 << e) * (3 ** f)
        worst_mb = 0
        for a in range(1, p):
            if math.gcd(a, p) != 1:
                continue
            B = build_3smooth_matrix(e, f, a)
            # For p=36 (16 PTs), check all 16 PTs for first 4 coprime a and 4 representative PTs for rest?
            # Wait: Bareiss on 36x36 is fast (~1ms), let us check ALL 16 PTs for ALL 12 coprime a!
            m_up = verify_composite_matrix(B, p, a, radices, require_signed_01=False, check_all_pt=True)
            if m_up > worst_mb:
                worst_mb = m_up
            t2b_cases += 1
            t2b_pts += (1 << len(radices))
        t2b_max_MB[p] = worst_mb

    for e, radices in [(0, [3, 5]), (1, [2, 3, 5])]:
        p = 15 * (1 << e)
        worst_mb = 0
        for a in range(1, p):
            if math.gcd(a, p) != 1:
                continue
            B = build_2e_3_5_matrix(e, a)
            m_up = verify_composite_matrix(B, p, a, radices, require_signed_01=False, check_all_pt=True)
            if m_up > worst_mb:
                worst_mb = m_up
            t2b_cases += 1
            t2b_pts += (1 << len(radices))
        t2b_max_MB[p] = worst_mb

    # Plus larger 3-smooth witness p = 54 = 2*3^3 (a=19) and p = 81 = 3^4 (a=28)
    B54 = build_3smooth_matrix(1, 3, 19)
    t2b_max_MB[54] = verify_composite_matrix(B54, 54, 19, [2, 3, 3, 3], require_signed_01=False, check_all_pt=False)
    B81 = build_3smooth_matrix(0, 4, 28)
    t2b_max_MB[81] = verify_composite_matrix(B81, 81, 28, [3, 3, 3, 3], require_signed_01=False, check_all_pt=False)
    t2b_cases += 2

    # Explicitly verify full scaled two-error witnesses H_{ij} = 2^{d(i-j)} B_{ij} for p=14,15,18,27,28
    scaled_specs = [
        (build_2a_matrix(1, 7, 5), 14, 5, 4),
        (build_2e_3_5_matrix(0, 7), 15, 7, 4),
        (build_3smooth_matrix(1, 2, 7), 18, 7, 4),
        (build_3smooth_matrix(0, 3, 11), 27, 11, 5),
        (build_2a_matrix(2, 7, 11), 28, 11, 4),
    ]
    for B_sc, p_sc, a_sc, d_sc in scaled_specs:
        b_sc = d_sc * (p_sc - a_sc)
        q_sc = d_sc * a_sc
        D_sc = 1 << b_sc
        Q_sc = 1 << q_sc
        err_sq = Fraction(0)
        max_up = 0
        for i in range(p_sc):
            for j in range(p_sc):
                val = B_sc[i][j]
                if val == 0:
                    continue
                exp = d_sc * (i - j)
                h_ij = Fraction(val << exp, 1) if exp >= 0 else Fraction(val, 1 << (-exp))
                assert (h_ij * D_sc).denominator == 1
                if i > j:
                    assert h_ij.denominator == 1 and (h_ij.numerator % Q_sc == 0)
                elif j > i:
                    err_sq += h_ij * h_ij
                    if abs(val) > max_up:
                        max_up = abs(val)
        assert err_sq < Fraction(max_up * max_up * p_sc, (4 ** d_sc) - 1)

    return tu_pairs, t2a_cases, t2a_pts, t2b_cases, t2b_pts, t2b_max_MB


# ==============================================================================
# 4. Theorem 3: Dedekind Domain O_K, Cl(O_K) Dichotomy, Coprime Multi-Prime
# ==============================================================================

class Q5:
    """Exact element a + b*sqrt(-5) in Q(sqrt(-5)) with Fraction coordinates."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        return Q5(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return Q5(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return Q5(-self.a, -self.b)

    def __mul__(self, o):
        return Q5(self.a * o.a - 5 * self.b * o.b, self.a * o.b + self.b * o.a)

    def norm(self):
        return self.a * self.a + 5 * self.b * self.b

    def inv(self):
        n = self.norm()
        assert n != 0
        return Q5(self.a / n, -self.b / n)

    def __truediv__(self, o):
        return self * o.inv()

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def __eq__(self, o):
        return isinstance(o, Q5) and self.a == o.a and self.b == o.b

    def vp2_and_no_other_poles(self):
        """Assert element has NO poles outside p2 = (2, 1+sqrt(-5)), and return exact v_{p2}.
        Since O_K = Z[sqrt(-5)], an element has no poles outside p2 iff 2^k * self in Z[sqrt(-5)]
        for some k >= 0. Since (2) = p2^2 with N(p2) = 2, for nonzero x in Z[sqrt(-5)],
        v_{p2}(x) = v_2(N(x)) exactly!
        """
        if self.is_zero():
            return 10 ** 9
        # Check denominators of a and b are pure powers of 2
        da, db = self.a.denominator, self.b.denominator
        assert (da & (da - 1)) == 0 and (db & (db - 1)) == 0, f"Extra pole outside p2: {self.a}, {self.b}"
        scale = da if da >= db else db
        # v_{p2}(scale) = 2 * log2(scale)
        k2 = scale.bit_length() - 1
        ai = (self.a * scale).numerator
        bi = (self.b * scale).numerator
        nm = ai * ai + 5 * bi * bi
        v2 = 0
        while nm % 2 == 0:
            nm //= 2
            v2 += 1
        return v2 - 2 * k2


def rank_q5(mat):
    """Exact rank over K = Q(sqrt(-5)) via Gaussian elimination."""
    m = len(mat)
    n = len(mat[0])
    A = [[mat[i][j] for j in range(n)] for i in range(m)]
    r = 0
    for col in range(n):
        piv = -1
        for row in range(r, m):
            if not A[row][col].is_zero():
                piv = row
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_p = A[r][col].inv()
        A[r] = [x * inv_p for x in A[r]]
        for row in range(r + 1, m):
            if not A[row][col].is_zero():
                f = A[row][col]
                A[row] = [A[row][j] - f * A[r][j] for j in range(n)]
        r += 1
    return r


def lift_z5_mod_p2m(x, m_val):
    """Lift an element x in O_{K, p2} (odd denominators) to an element y in Z[sqrt(-5)]
    such that v_{p2}(x - y) >= m_val.
    Works since O_K / p2^m has size 2^m and Z[sqrt(-5)] / (2^k) covers it (2^k = p2^{2k}).
    """
    k = (m_val + 1) // 2
    mod = 1 << k
    # x.a and x.b must have odd denominators
    assert x.a.denominator % 2 == 1 and x.b.denominator % 2 == 1
    a_lift = (x.a.numerator * pow(x.a.denominator, -1, mod)) % mod
    b_lift = (x.b.numerator * pow(x.b.denominator, -1, mod)) % mod
    y = Q5(a_lift, b_lift)
    diff = x - y
    # Verify v_{p2}(diff) >= m_val: write diff with common odd denominator
    d_odd = math.lcm(diff.a.denominator, diff.b.denominator)
    assert d_odd % 2 == 1
    ai = (diff.a * d_odd).numerator
    bi = (diff.b * d_odd).numerator
    if ai != 0 or bi != 0:
        nm = ai * ai + 5 * bi * bi
        v2 = 0
        while nm % 2 == 0:
            nm //= 2
            v2 += 1
        assert v2 >= m_val
    return y


def build_q5_dvr_crt_witness(n, b, q):
    """Semilocal PID + CRT construction over non-PID Z[sqrt(-5)] for p2 = (2, 1+sqrt(-5))."""
    d = math.gcd(b, q)
    bp, qp = b // d, q // d
    mp = bp + qp
    k = (n * bp) // mp
    r = n - k
    # Choose eta in p2^{-d} with v_{p2}(eta) = -d and NO extra poles:
    if d % 2 == 0:
        eta = Q5(Fraction(1, 1 << (d // 2)), 0)
    else:
        t_h = d // 2
        eta = Q5(Fraction(1, 1 << (t_h + 1)), Fraction(1, 1 << (t_h + 1)))
    assert eta.vp2_and_no_other_poles() == -d
    assert eta.norm() < 1, f"Need |eta| < 1 (holds for all d >= 2), got d={d}"
    pi = eta.inv()  # uniformizer power in O_{K, p2}: v_{p2}(pi) = +d

    def q5_pow(base, exp):
        res = Q5(1, 0)
        for _ in range(exp):
            res = res * base
        return res

    # Run Section 3.1 over the local DVR O_{K, p2} with base pi:
    g = 0
    a_exp = mp
    u = [Q5(0, 0) for _ in range(n)]
    A_norm = [[Q5(0, 0) for _ in range(n)] for _ in range(n)]  # A_loc / pi^{bp}
    X = [[Q5(0, 0) for _ in range(k)] for _ in range(n)]
    P = []
    for i in range(n):
        if a_exp >= bp:
            if g < k:
                X[i][g] = q5_pow(pi, a_exp - bp)
            # Row i of A_norm = e_i - eta^{bp} * u
            eta_bp = q5_pow(eta, bp)
            for j in range(n):
                A_norm[i][j] = -(eta_bp * u[j])
            A_norm[i][i] = Q5(1, 0)
            if a_exp > bp:
                a_exp -= bp
                u = [Q5(0, 0) for _ in range(n)]
                u[i] = Q5(1, 0)
            else:
                P.append(i)
                g += 1
                a_exp = mp
                u = [Q5(0, 0) for _ in range(n)]
        else:
            X[i][g] = Q5(1, 0)
            if g + 1 < k:
                X[i][g + 1] = q5_pow(pi, qp)
            eta_a = q5_pow(eta, a_exp)
            for j in range(n):
                A_norm[i][j] = -(eta_a * u[j])
            A_norm[i][i] = Q5(1, 0)
            P.append(i)
            new_u = [-c for c in u]
            new_u[i] = q5_pow(pi, a_exp)
            g += 1
            a_exp += qp
            u = new_u
    assert len(P) == k
    Pc = [i for i in range(n) if i not in P]

    # Invert unit upper-triangular X_P over K (still in O_{K, p2}!)
    XP = [[X[P[i]][j] for j in range(k)] for i in range(k)]
    XP_inv = [[Q5(0, 0) for _ in range(k)] for _ in range(k)]
    for col in range(k):
        for row in range(k - 1, -1, -1):
            s = Q5(1, 0) if row == col else Q5(0, 0)
            for t_i in range(row + 1, k):
                s = s - XP[row][t_i] * XP_inv[t_i][col]
            XP_inv[row][col] = s
    # Y_loc = - X_{Pc} * XP_inv in O_{K, p2}^{r x k}; lift entrywise to Y in Z[sqrt(-5)]^{r x k}!
    Y = [[Q5(0, 0) for _ in range(k)] for _ in range(r)]
    for i in range(r):
        for j in range(k):
            s = Q5(0, 0)
            for t_i in range(k):
                s = s + X[Pc[i]][t_i] * XP_inv[t_i][j]
            Y[i][j] = lift_z5_mod_p2m(-s, b + q)

    # Assemble Z of rank r: Z[:, Pc] = A_norm[:, Pc], Z[:, P] = Z[:, Pc] * Y
    Z = [[Q5(0, 0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j_idx, col_c in enumerate(Pc):
            Z[i][col_c] = A_norm[i][col_c]
        for j_idx, col_p in enumerate(P):
            acc = Q5(0, 0)
            for s_idx, col_c in enumerate(Pc):
                acc = acc + Z[i][col_c] * Y[s_idx][j_idx]
            Z[i][col_p] = acc

    # Verify global arithmetic conditions: Z in p2^{-b}, G = A_norm - Z in p2^q, E = I_n - A_norm
    err_sq = Fraction(0)
    for i in range(n):
        for j in range(n):
            assert Z[i][j].vp2_and_no_other_poles() >= -b
            G_ij = A_norm[i][j] - Z[i][j]
            assert G_ij.vp2_and_no_other_poles() >= q
            E_ij = (Q5(1, 0) if i == j else Q5(0, 0)) - A_norm[i][j]
            err_sq += E_ij.norm()
    rel_err_sq = err_sq / n
    assert rank_q5(Z) == r
    assert rel_err_sq <= Fraction(1, (Fraction(1) / eta.norm()) - 1)
    return r, rel_err_sq


def build_coprime_rank1(n, D, Q):
    """Exact closed-form rank-1 witness for arbitrary integers D, Q >= 2 with Q^{n-1} < D."""
    assert Q ** (n - 1) < D
    u = [Q ** i for i in range(n)]
    v = [round_div_int(D, Q ** j) for j in range(n)]
    M = D * Q
    err_sq = Fraction(0)
    for i in range(n):
        for j in range(n):
            wij = u[i] * v[j]
            diff = wij - (D if i == j else 0)
            rem = centered_mod_int(diff, M)
            err_sq += Fraction(rem * rem, D * D)
    return err_sq / n


def ideal_hnf_z5(gens):
    """Compute exact 2D Hermite Normal Form of the Z[sqrt(-5)]-ideal generated by integral Q5 list gens.
    Returns (a, b, d) representing the Z-lattice Z*(a, 0) + Z*(b, d) in Z + Z*sqrt(-5),
    with a > 0, d > 0, 0 <= b < a, and ideal norm N(I) = a * d.
    """
    vecs = []
    for g in gens:
        assert g.a.denominator == 1 and g.b.denominator == 1
        ga, gb = g.a.numerator, g.b.numerator
        if ga != 0 or gb != 0:
            vecs.append((ga, gb))
            # Multiply by sqrt(-5): (ga + gb*s)*s = -5*gb + ga*s
            vecs.append((-5 * gb, ga))
    assert vecs
    # Reduce 2D integer lattice to HNF [(a, 0), (b, d)] via Euclidean steps on second coordinate:
    # Step 1: d = gcd of all second coordinates, find combination (b0, d)
    cur_b, cur_d = 0, 0
    pure_first = 0
    for x, y in vecs:
        if y == 0:
            pure_first = math.gcd(pure_first, abs(x))
            continue
        if y < 0:
            x, y = -x, -y
        if cur_d == 0:
            cur_b, cur_d = x, y
        else:
            # Extended gcd on (cur_d, y)
            a0, b0 = cur_b, cur_d
            a1, b1 = x, y
            while b1 != 0:
                q_div = b0 // b1
                a0, a1 = a1, a0 - q_div * a1
                b0, b1 = b1, b0 - q_div * b1
            cur_b, cur_d = a0, b0
            pure_first = math.gcd(pure_first, abs(a1))
    assert cur_d > 0 and pure_first > 0
    return (pure_first, cur_b % pure_first, cur_d)


def verify_zfree_witness(t, c, Z, w, v):
    """Verify free-module Z_free witness on Z[sqrt(-5)] at n=2, b=q=2t+1, including
    c % 3 != 0, valuations, explicit Bezout unit-ideal identity in O_K for both M_Z and N_Z,
    exact ideal A(Z) == p3bar = (3, 1 - sqrt(-5)), exact err^2 = 27/4^(t+1), and (1+eps)^4 < 2 (t>=4).
    """
    b = q = 2 * t + 1
    den = 1 << (t + 1)
    assert c % 3 != 0, f"3 divides c={c}; M_Z and N_Z fail to be free!"
    assert (3 * c - 1) % (1 << q) == 0
    assert rank_q5(Z) == 1
    assert (Z[0][0] - Q5(1, 0)).vp2_and_no_other_poles() >= q
    assert (Z[1][1] - Q5(1, 0)).vp2_and_no_other_poles() >= q
    assert Z[1][0].vp2_and_no_other_poles() >= q
    assert Z[0][1].vp2_and_no_other_poles() == -b

    # Generators of p2^{2t+1} are g1 = 2^{t+1}, g2 = 2^t * (1 + sqrt(-5))
    g1 = Q5(den, 0)
    g2 = Q5(1 << t, 1 << t)
    m0 = Q5(c * den, 0)
    m1 = Q5(c * (1 << t), c * (1 << t))
    m2 = Q5(1, 1)
    m3 = Q5(-2, 1)
    # Verify M_Z = p2^b Z(O_K^2) == (m0, m1, m2, m3) * w:
    for col_idx, g_elt, mult in [(0, g1, m0), (0, g2, m1), (1, g1, m2), (1, g2, m3)]:
        for row_idx in range(2):
            assert g_elt * Z[row_idx][col_idx] == mult * w[row_idx]
    # Verify N_Z = p2^b Z^T(O_K^2) == (m2, m3, m0, m1) * v:
    for row_idx, g_elt, mult in [(0, g1, m2), (0, g2, m3), (1, g1, m0), (1, g2, m1)]:
        for col_idx in range(2):
            assert g_elt * Z[row_idx][col_idx] == mult * v[col_idx]
    # Explicit Bezout identity in O_K proving (m0, m1, m2, m3) == O_K:
    # m2 - m3 = 3 and m0 = c * den with gcd(3, c * den) == 1!
    assert m2 - m3 == Q5(3, 0)
    g_cd = math.gcd(3, c * den)
    assert g_cd == 1
    y_bez = pow(c * den, -1, 3)
    x_bez = (1 - (c * den) * y_bez) // 3
    assert Q5(x_bez, 0) * (m2 - m3) + Q5(y_bez, 0) * m0 == Q5(1, 0)
    # Independently confirm ideal_hnf_z5([m0, m1, m2, m3]) == (1, 0, 1) (unit ideal O_K):
    assert ideal_hnf_z5([m0, m1, m2, m3]) == (1, 0, 1)

    # Verify exact off-p2 minor content ideal A(Z) = p2^b * J_1(Z) == p3bar = (3, 1 - sqrt(-5)):
    # HNF of p3bar = 3*Z + (1 - sqrt(-5))*Z = 3*Z + (2 + sqrt(-5))*Z is (3, 2, 1)!
    a_gens = [g_elt * Z[i][j] for g_elt in (g1, g2) for i in range(2) for j in range(2)]
    assert ideal_hnf_z5(a_gens) == ideal_hnf_z5([Q5(3, 0), Q5(1, -1)]) == (3, 2, 1)

    # Verify exact squared relative error = 27 / 4^{t+1} and (1 + eps)^4 < 2 for t >= 4:
    rel_sq = Z[0][1].norm() / 2
    assert rel_sq == Fraction(27, 4 ** (t + 1))
    if t >= 4:
        # 27 / 4^{t+1} <= 27 / 1024 < (1/6)^2 = 1/36, and (1 + 1/6)^4 = 2401/1296 < 2!
        eps_up = Fraction(1, 6)
        assert rel_sq < eps_up * eps_up
        assert (1 + eps_up) ** 4 < 2
    return rel_sq


class Qi:
    """Exact element a + b*i in Q(i) with Fraction coordinates."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        return Qi(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return Qi(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        return Qi(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a)

    def norm(self):
        return self.a * self.a + self.b * self.b

    def is_z_int(self):
        return self.a.denominator == 1 and self.b.denominator == 1

    def is_div_by_1_plus_i(self):
        return self.is_z_int() and ((self.a.numerator + self.b.numerator) % 2 == 0)


def verify_coprime_rank_n_minus_1_witness(n, D, Q, c, W):
    """Verify coprime rank-(n-1) witness (c, W): c^T W == 0, exact rank n-1, exact rel err^2."""
    assert len(c) == n and len(W) == n and all(len(row) == n for row in W)
    for j in range(n):
        assert sum(c[i] * W[i][j] for i in range(n)) == 0
    assert rank_int(W) == n - 1
    M = D * Q
    err_sq = Fraction(0)
    for i in range(n):
        for j in range(n):
            diff = W[i][j] - (D if i == j else 0)
            rem_e = centered_mod_int(diff, M)
            err_sq += Fraction(rem_e * rem_e, D * D)
    return err_sq / n


def build_coprime_rank_n_minus_1(n, D, Q):
    """Exact closed-form rank-(n-1) witness for arbitrary integers D, Q >= 2 with Q < D^{n-1}."""
    assert n >= 2 and Q < D ** (n - 1)
    s = max(2, iroot_int(Q, n - 1))
    if abs((s + 1) ** (n - 1) - Q) < abs(s ** (n - 1) - Q):
        s += 1
    c = [Q] + [s ** (n - 2 - k) for k in range(n - 1)]
    W = [[0] * n for _ in range(n)]
    W[0][0] = D
    W[n - 1][0] = -D * Q
    w0 = -round_div_int(c[1] * D, Q)
    W[0][1] = w0
    W[1][1] = D
    rem = c[0] * w0 + c[1] * D
    target = -rem
    for k in range(1, n):
        ck = c[k]
        dk = round_div_int(target, ck)
        W[k][1] += dk
        target -= dk * ck
    assert target == 0
    a_div = round_div_int(D, s)
    r_rem = D - a_div * s
    for j in range(2, n):
        W[j - 1][j] = -a_div
        W[j][j] = D - r_rem
    return c, W, verify_coprime_rank_n_minus_1_witness(n, D, Q, c, W)


def check_theorem3():
    # (i) 24 cases of DVR+CRT over non-PID Z[sqrt(-5)], all strictly inside exact determinant window
    q5_cases = 0
    for n in (2, 3, 4, 5):
        for b, q in ((5, 5), (5, 10), (5, 15), (10, 15), (7, 7), (4, 8)):
            r, rel_sq = build_q5_dvr_crt_witness(n, b, q)
            d = math.gcd(b, q)
            expected_r = (n * q + (b + q) - 1) // (b + q)
            assert r == expected_r
            assert rel_sq < Fraction(1, n)
            eps_up = Fraction(7, 27) if d == 4 else Fraction(1, 3)
            assert rel_sq < eps_up * eps_up
            assert (1 + eps_up) ** (2 * n) < (1 << d)
            q5_cases += 1

    # (ii) Exact Steinitz free-module witness Z_free with forced p3bar content on Z[sqrt(-5)]
    free_errs = {}
    for t in (2, 3, 4, 5):
        mod = 1 << (2 * t + 1)
        c = pow(3, -1, mod)
        if c % 3 == 0:
            c += mod  # CRT shift ensuring 3 does not divide c while c == 3^{-1} (mod 2^{2t+1})!
        den = 1 << (t + 1)
        u = [Q5(1, 1), Q5(c * den, 0)]
        v = [Q5(c * (1 << t), -c * (1 << t)), Q5(3, 0)]
        w = [Q5(3, 0), Q5(c * (1 << t), -c * (1 << t))]
        Z = [[(u[i] * v[j]) * Q5(Fraction(1, den), 0) for j in range(2)] for i in range(2)]
        free_errs[t] = verify_zfree_witness(t, c, Z, w, v)

    # (iii) Exact Z[i] vs Z[sqrt(-5)] rank separation at n=2, b=q=1 (computed explicitly in Q(i)!)
    # Z_qi = [[1, (1-i)/2], [1+i, 1]] (since 1/(1+i) = (1-i)/2)
    Z_qi = [[Qi(1, 0), Qi(Fraction(1, 2), Fraction(-1, 2))], [Qi(1, 1), Qi(1, 0)]]
    G_qi = [[Qi(0, 0), Qi(0, 0)], [Qi(-1, -1), Qi(0, 0)]]
    pi_qi = Qi(1, 1)
    # Assert det(Z_qi) == 0 (rank 1), Z_qi != 0, (1+i)*Z_qi in Z[i]^{2x2}, G_qi in (1+i)*Z[i]^{2x2}
    det_qi = Z_qi[0][0] * Z_qi[1][1] - Z_qi[0][1] * Z_qi[1][0]
    assert det_qi.a == 0 and det_qi.b == 0
    err_sq_qi = Fraction(0)
    for i in range(2):
        for j in range(2):
            assert (pi_qi * Z_qi[i][j]).is_z_int()
            assert G_qi[i][j].is_div_by_1_plus_i()
            e_ij = (Qi(1, 0) if i == j else Qi(0, 0)) - Z_qi[i][j] - G_qi[i][j]
            err_sq_qi += e_ij.norm()
    zi_rel_err_sq = err_sq_qi / 2
    assert zi_rel_err_sq == Fraction(1, 4)

    min_norm_sq = min(
        Fraction((2 * a + 1) ** 2 + 5 * (2 * b + 1) ** 2, 4)
        for a in range(-3, 4) for b in range(-3, 4)
    )
    assert min_norm_sq == Fraction(3, 2)

    # (iv) Coprime multi-prime exact witnesses over Z (including non-perfect-power Q for r=n-1!):
    coprime_errs = {}
    for n, D, Q in [(3, 5 ** 16, 2 ** 16), (4, 3 ** 30, 2 ** 15)]:
        rsq = build_coprime_rank1(n, D, Q)
        assert rsq < Fraction(1, 100)
        coprime_errs[("r=1", n, D, Q)] = rsq
    for n, D, Q in [(3, 2 ** 12, 3 ** 12), (4, 2 ** 12, 3 ** 11), (5, 2 ** 12, 3 ** 11)]:
        _, _, rsq = build_coprime_rank_n_minus_1(n, D, Q)
        assert rsq < Fraction(1, 100)
        coprime_errs[("r=n-1", n, D, Q)] = rsq

    return q5_cases, free_errs, zi_rel_err_sq, min_norm_sq, coprime_errs


# ==============================================================================
# 5. Theorem 4: Fixed-Point Ring-MPC and Quantized Modulo-ADC
# ==============================================================================

def build_sec31_uv(n, b, q):
    """Build exact triangular witness A, factors U (n x r), V (r x n), B = U*V == A (mod 2^{b+q})."""
    m = b + q
    D = 1 << b
    Q = 1 << q
    M = 1 << m
    k = (n * b) // m
    r = n - k
    g = 0
    a_exp = m
    u = [0] * n
    A = [[0] * n for _ in range(n)]
    X = [[0] * k for _ in range(n)]
    P = []
    for i in range(n):
        if a_exp >= b:
            if g < k:
                X[i][g] = (1 << (a_exp - b)) % M
            for j in range(n):
                A[i][j] = -u[j]
            A[i][i] = D
            if a_exp > b:
                a_exp -= b
                u = [0] * n
                u[i] = 1
            else:
                P.append(i)
                g += 1
                a_exp = m
                u = [0] * n
        else:
            X[i][g] = 1
            if g + 1 < k:
                X[i][g + 1] = Q % M
            scale = 1 << (b - a_exp)
            for j in range(n):
                A[i][j] = -scale * u[j]
            A[i][i] = D
            P.append(i)
            new_u = [-c for c in u]
            new_u[i] = 1 << a_exp
            g += 1
            a_exp += q
            u = new_u
    assert len(P) == k
    Pc = [i for i in range(n) if i not in P]
    XP = [[X[P[i]][j] % M for j in range(k)] for i in range(k)]
    XP_inv = [[0] * k for _ in range(k)]
    for col in range(k):
        for row in range(k - 1, -1, -1):
            s = 1 if row == col else 0
            for t_i in range(row + 1, k):
                s = (s - XP[row][t_i] * XP_inv[t_i][col]) % M
            XP_inv[row][col] = s % M
    Y = [[0] * k for _ in range(r)]
    for i in range(r):
        for j in range(k):
            s = sum(X[Pc[i]][t_i] * XP_inv[t_i][j] for t_i in range(k)) % M
            Y[i][j] = centered_mod_int(-s, M)
    U = [[A[i][Pc[j]] for j in range(r)] for i in range(n)]
    V = [[0] * n for _ in range(r)]
    for j in range(r):
        V[j][Pc[j]] = 1
    for idx_p, col_p in enumerate(P):
        for j in range(r):
            V[j][col_p] = Y[j][idx_p]
    B = [[sum(U[i][t_i] * V[t_i][j] for t_i in range(r)) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            assert (B[i][j] - A[i][j]) % M == 0
    err_sq = Fraction(0)
    for i in range(n):
        for j in range(n):
            e_ij = Fraction((D if i == j else 0) - A[i][j], D)
            err_sq += e_ij * e_ij
    return U, V, A, B, err_sq / n


def verify_ring_mpc_factors(n, b, q, U, V, A):
    """Verify Ring-MPC factorization U (n x r), V (r x n) against target A mod 2^(b+q),
    entry-magnitude lower bound, and 2-party additive secret-sharing simulation.
    """
    M = 1 << (b + q)
    D = 1 << b
    d = math.gcd(b, q)
    r = len(V)
    assert r == (n * q + (b + q) - 1) // (b + q)
    B = [[sum(U[i][t_i] * V[t_i][j] for t_i in range(r)) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            assert (B[i][j] - A[i][j]) % M == 0
    err_sq = Fraction(0)
    for i in range(n):
        for j in range(n):
            e_ij = Fraction((D if i == j else 0) - A[i][j], D)
            err_sq += e_ij * e_ij
    rel_sq = err_sq / n
    assert rel_sq <= Fraction(1, (4 ** d) - 1)
    max_B = max(abs(B[i][j]) for i in range(n) for j in range(n))
    assert max_B >= M - (2 * D)
    # 2-party additive secret-sharing simulation over Z/M Z
    A_in = [[((i + 1) * (j + 2) * 17 - 31) % M for j in range(n)] for i in range(3)]
    X_in = [[((i + 3) * (j + 1) * 13 - 23) % M for j in range(3)] for i in range(n)]
    A0 = [[((i * 7 + j * 11 + 5) * 997) % M for j in range(n)] for i in range(3)]
    A1 = [[(A_in[i][j] - A0[i][j]) % M for j in range(n)] for i in range(3)]
    X0 = [[((i * 13 + j * 5 + 3) * 1009) % M for j in range(3)] for i in range(n)]
    X1 = [[(X_in[i][j] - X0[i][j]) % M for j in range(3)] for i in range(n)]
    A0U = [[sum(A0[i][t] * U[t][s] for t in range(n)) % M for s in range(r)] for i in range(3)]
    A1U = [[sum(A1[i][t] * U[t][s] for t in range(n)) % M for s in range(r)] for i in range(3)]
    VX0 = [[sum(V[s][t] * X0[t][j] for t in range(n)) % M for j in range(3)] for s in range(r)]
    VX1 = [[sum(V[s][t] * X1[t][j] for t in range(n)) % M for j in range(3)] for s in range(r)]
    AU = [[(A0U[i][s] + A1U[i][s]) % M for s in range(r)] for i in range(3)]
    VX = [[(VX0[s][j] + VX1[s][j]) % M for j in range(3)] for s in range(r)]
    prod_comp = [[sum(AU[i][s] * VX[s][j] for s in range(r)) % M for j in range(3)] for i in range(3)]
    AA = [[sum(A_in[i][t] * A[t][k2] for t in range(n)) % M for k2 in range(n)] for i in range(3)]
    prod_target = [[sum(AA[i][k2] * X_in[k2][j] for k2 in range(n)) % M for j in range(3)] for i in range(3)]
    assert prod_comp == prod_target
    return r, rel_sq, max_B


def verify_single_fold_adc_witness(n, b, p_ratio, Z, G):
    """Verify a single-fold modulo-ADC aliasing witness (Z, G) at q = (p_ratio - 1)*b."""
    assert p_ratio >= 2 and b >= 1
    q = (p_ratio - 1) * b
    D = 1 << b
    Q = 1 << q
    c_blocks = n // p_ratio
    B_int = [[(Z[i][j] * D).numerator for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            assert (Z[i][j] * D).denominator == 1
            assert G[i][j] % Q == 0
    rk = rank_int(B_int)
    expected_rk = (n * q + (b + q) - 1) // (b + q)
    assert rk == expected_rk
    max_z = max(abs(Z[i][j]) for i in range(n) for j in range(n))
    max_g = max(abs(G[i][j]) for i in range(n) for j in range(n))
    nonzero_g = sum(1 for i in range(n) for j in range(n) if G[i][j] != 0)
    if c_blocks >= 1:
        assert max_z == Fraction(Q)
        assert max_g == Q
        assert nonzero_g == c_blocks
    err_sq = Fraction(0)
    for i in range(n):
        for j in range(n):
            e_ij = (Fraction(1) if i == j else Fraction(0)) - Z[i][j] - Fraction(G[i][j])
            err_sq += e_ij * e_ij
    rel_err_sq = err_sq / n
    assert rel_err_sq == Fraction(c_blocks * (p_ratio - 1), n * (4 ** b))
    return rk, rel_err_sq, nonzero_g


def build_single_fold_adc(n, b, p_ratio):
    """Build exact single-fold modulo-ADC aliasing witness for q = (p_ratio - 1) * b,
    achieving rank = ceil(n*q/(b+q)), ||Z||_inf = 2^q = lambda, ||G||_inf = 2^q = lambda.
    """
    assert p_ratio >= 2 and b >= 1
    q = (p_ratio - 1) * b
    D = 1 << b
    Q = 1 << q
    c_blocks, rem = divmod(n, p_ratio)
    Z = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    G = [[0 for _ in range(n)] for _ in range(n)]
    for blk in range(c_blocks):
        off = blk * p_ratio
        for i in range(p_ratio):
            Z[off + i][off + i] = Fraction(1)
            if i >= 1:
                Z[off + i][off + i - 1] = Fraction(-1, D)
        Z[off][off + p_ratio - 1] = Fraction(-Q)
        G[off][off + p_ratio - 1] = Q
    for i in range(rem):
        idx = c_blocks * p_ratio + i
        Z[idx][idx] = Fraction(1)
    rk, rel_err_sq, nonzero_g = verify_single_fold_adc_witness(n, b, p_ratio, Z, G)
    return Z, G, rk, rel_err_sq, nonzero_g


def check_theorem4():
    # (i) Fixed-point Ring-MPC over Z/2^m Z with exact additive secret sharing simulation
    mpc_results = []
    for (n, b, q) in [(5, 12, 18), (8, 24, 40), (4, 16, 16), (6, 20, 44)]:
        U, V, A, _, _ = build_sec31_uv(n, b, q)
        r, rel_sq, max_B = verify_ring_mpc_factors(n, b, q, U, V, A)
        mpc_results.append((n, b, q, r, rel_sq, max_B))

    # (ii) Quantized modulo-ADC single-fold aliasing witnesses (||Z||_inf = ||G||_inf = 2^q)
    adc_results = []
    for (n, b, p_ratio) in [(2, 8, 2), (4, 8, 2), (6, 8, 2), (8, 8, 2), (3, 4, 3), (6, 4, 3), (8, 4, 4)]:
        _, _, rk, rel_sq, n_folds = build_single_fold_adc(n, b, p_ratio)
        adc_results.append((n, b, (p_ratio - 1) * b, rk, rel_sq, n_folds))

    return mpc_results, adc_results


# ==============================================================================
# Main Entry Point
# ==============================================================================

def main():
    t0 = time.monotonic()

    monomial_errs, best_cp, small_cp = check_theorem1a()
    print(f"Theorem 1A: monomial optimal witnesses verified for h=2..8 (h=3 q=4 err^2={monomial_errs[3]})")
    for h in range(3, 9):
        b, q, j_b, rsq = best_cp[h]
        print(f"  Chebyshev-Pell h={h} (t=5): b={b}, q={q}, rho={q}/{b+q}, j={j_b}, eps^2 < 1/{rsq.denominator // rsq.numerator}")
    print(f"  Small h=3 (t=3): b={small_cp[0]}, q={small_cp[1]}, rho={small_cp[1]}/{small_cp[0]+small_cp[1]} > 1/3")

    dhn_errs, errs_t4, errs_t5 = check_theorem1b(best_cp[3])
    print(f"Theorem 1B: D_3(n) pairs verified for n=2..5; <2,2,2> staircase verified at t=4,5")
    print(f"  <2,2,2> t=5: r=1 err^2={errs_t5[0]}")
    print(f"  <2,2,2> t=5: r=2 (exact) err^2={errs_t5[1]}")
    print(f"  <2,2,2> t=5: r=4 err^2={errs_t5[2]}, r=6 (<7) err^2={errs_t5[3]}")

    tu_pairs, t2a_cases, t2a_pts, t2b_cases, t2b_pts, t2b_mb = check_theorem2()
    print(f"Theorem 2A: {tu_pairs} TU C_1(X) pairs (2<=r<=19); {t2a_cases} composite {{0,+-1}} witnesses ({t2a_pts} partial transposes)")
    print(f"Theorem 2B: {t2b_cases} composite integral witnesses ({t2b_pts} partial transposes); max |B_upper|={t2b_mb}")

    q5_cases, free_errs, zi_rsq, z5_min, coprime_errs = check_theorem3()
    print(f"Theorem 3: {q5_cases} Z[sqrt(-5)] DVR+CRT witnesses; 4 free+p3bar witnesses (t=5 err^2={free_errs[5]})")
    print(f"  b=q=1 separation: Z[i] err^2={zi_rsq} vs Z[sqrt(-5)] min |z|^2={z5_min}; {len(coprime_errs)} coprime multi-prime witnesses")

    mpc_results, adc_results = check_theorem4()
    print(f"Theorem 4: {len(mpc_results)} Ring-MPC mod-2^m simulations (n=8,m=64 -> r=5/8, err^2={mpc_results[1][4]}); "
          f"{len(adc_results)} single-fold modulo-ADC witnesses (||Z||_inf = ||G||_inf = 2^q)")

    dt = time.monotonic() - t0
    print(f"ALL VERIFICATION CHECKS SUCCEEDED ({dt:.2f} s)")


if __name__ == "__main__":
    main()
