#!/usr/bin/env python3
"""
Independent Pure-Stdlib Exact Rational Lattice Geometry Primitives.
ZERO third-party dependencies — runs strictly under /usr/bin/python3.
Never imports anything from core/, covering/, quantizer/, or chi/.
"""

from fractions import Fraction
from decimal import Decimal, getcontext
import math


def lcm(a, b):
    a, b = abs(a), abs(b)
    if a == 0 or b == 0:
        return 0
    return a // math.gcd(a, b) * b


def lcm_list(vals):
    res = 1
    for v in vals:
        if v != 0:
            res = lcm(res, v)
    return res


# ---------- Exact Matrix & Vector Operations ----------

def to_frac_mat(M_num, M_den=1):
    d = int(M_den)
    if d <= 0:
        raise ValueError(f"Denominator must be positive, got {d}")
    return [[Fraction(int(x), d) for x in row] for row in M_num]


def parse_gram_and_basis(data):
    """
    Parse B_num/B_den and/or G_num/G_den into exact Fraction matrices.
    If both are provided, strictly verifies B^T B == G in exact arithmetic!
    Returns (G, B_or_None, n).
    """
    has_B = "B_num" in data and data["B_num"] is not None
    has_G = "G_num" in data and data["G_num"] is not None
    if not has_B and not has_G:
        raise ValueError("Candidate must provide B_num/B_den and/or G_num/G_den")

    B = None
    G = None
    if has_B:
        B_den = data.get("B_den", 1)
        B = to_frac_mat(data["B_num"], B_den)
        n = len(B)
        if any(len(row) != n for row in B):
            raise ValueError("B_num must be square n x n")
        G_from_B = mat_mul(mat_T(B), B)
    if has_G:
        G_den = data.get("G_den", 1)
        G = to_frac_mat(data["G_num"], G_den)
        n = len(G)
        if any(len(row) != n for row in G):
            raise ValueError("G_num must be square n x n")
        for i in range(n):
            for j in range(n):
                if G[i][j] != G[j][i]:
                    raise ValueError(f"G is not symmetric at ({i},{j}): {G[i][j]} != {G[j][i]}")
    if has_B and has_G:
        if len(B) != len(G):
            raise ValueError("Dimension mismatch between B and G")
        for i in range(n):
            for j in range(n):
                if G_from_B[i][j] != G[i][j]:
                    raise ValueError(
                        f"Inconsistent B and G at ({i},{j}): (B^T B)={G_from_B[i][j]} != G={G[i][j]}"
                    )
    elif has_B:
        G = G_from_B
    return G, B, len(G)


def mat_T(A):
    if not A:
        return []
    r, c = len(A), len(A[0])
    return [[A[i][j] for i in range(r)] for j in range(c)]


def mat_mul(A, B):
    r = len(A)
    k = len(A[0])
    c = len(B[0])
    BT = mat_T(B)
    return [[sum(A[i][m] * BT[j][m] for m in range(k)) for j in range(c)] for i in range(r)]


def mat_vec(A, x):
    return [sum(row[j] * x[j] for j in range(len(x))) for row in A]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def quad_form(G, v):
    n = len(v)
    total = Fraction(0)
    for i in range(n):
        vi = v[i]
        if vi == 0:
            continue
        row = G[i]
        total += vi * vi * row[i]
        for j in range(i + 1, n):
            vj = v[j]
            if vj != 0:
                total += 2 * vi * vj * row[j]
    return total


def det_int_bareiss(M):
    """Exact integer determinant via Bareiss fraction-free elimination."""
    n = len(M)
    if n == 0:
        return 1
    A = [[int(x) for x in row] for row in M]
    sign = 1
    prev_pivot = 1
    for k in range(n):
        pivot = None
        for i in range(k, n):
            if A[i][k] != 0:
                pivot = i
                break
        if pivot is None:
            return 0
        if pivot != k:
            A[k], A[pivot] = A[pivot], A[k]
            sign = -sign
        pk = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * pk - aik * A[k][j]) // prev_pivot
            A[i][k] = 0
        prev_pivot = pk
    return sign * A[n - 1][n - 1]


def solve_exact(A, b):
    """Exact Fraction Gaussian elimination solving A x = b."""
    n = len(A)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            raise ValueError("Singular matrix in solve_exact")
        if pivot != col:
            M[col], M[pivot] = M[pivot], M[col]
        pv = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= pv
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= f * M[col][j]
    return [M[i][n] for i in range(n)]


def inv_exact(A):
    """Exact Fraction matrix inverse."""
    n = len(A)
    M = [list(A[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            raise ValueError("Singular matrix in inv_exact")
        if pivot != col:
            M[col], M[pivot] = M[pivot], M[col]
        pv = M[col][col]
        for j in range(col, 2 * n):
            M[col][j] /= pv
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                for j in range(col, 2 * n):
                    M[r][j] -= f * M[col][j]
    return [row[n:] for row in M]


def inv_int_unimodular(T):
    """Exact integer inverse of a unimodular integer matrix T (verifies det(T)=+-1 and T*Tinv=I)."""
    n = len(T)
    d = det_int_bareiss(T)
    if abs(d) != 1:
        raise ValueError(f"Matrix is not unimodular: det = {d}")
    Tf = [[Fraction(int(x)) for x in row] for row in T]
    invf = inv_exact(Tf)
    inv_int = []
    for row in invf:
        r = []
        for v in row:
            if v.denominator != 1:
                raise ValueError("Unimodular inverse has non-integer entry")
            r.append(v.numerator)
        inv_int.append(r)
    # Double-check T * inv_int == I
    for i in range(n):
        for j in range(n):
            s = sum(T[i][k] * inv_int[k][j] for k in range(n))
            if s != (1 if i == j else 0):
                raise ValueError("Unimodular inverse check failed")
    return inv_int


def utdu_exact(G):
    """
    Verify G is symmetric positive definite and compute exact U^T D U = G,
    where U is unit upper-triangular and D is positive diagonal (both exact Fraction).
    Returns (U, D, det_G).
    """
    n = len(G)
    for i in range(n):
        for j in range(n):
            if G[i][j] != G[j][i]:
                raise ValueError(f"G not symmetric at ({i},{j})")
    A = [list(row) for row in G]
    U = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    det_G = Fraction(1)
    for i in range(n):
        di = A[i][i]
        if di <= 0:
            raise ValueError(f"G is NOT positive definite: pivot D[{i}] = {di} <= 0")
        D[i] = di
        det_G *= di
        for j in range(i + 1, n):
            U[i][j] = A[i][j] / di
        for r in range(i + 1, n):
            uir = U[i][r]
            if uir == 0:
                continue
            duir = di * uir
            for c in range(r, n):
                uic = U[i][c]
                if uic != 0:
                    val = A[r][c] - duir * uic
                    A[r][c] = val
                    A[c][r] = val
    return U, D, det_G


# ---------- Exact Unimodular LLL Preconditioner ----------

def lll_unimodular_transform(G, delta=0.99):
    """
    Compute a unimodular integer matrix T (|det T| == 1) reducing G via float LLL,
    then STRICTLY verify |det(T)| == 1 in exact integers and return (T, T_inv, G_red).
    If anything goes wrong in float LLL, safely falls back to T = I_n.
    """
    n = len(G)
    I_n = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    try:
        # Float Gram matrix
        Gf = [[float(G[i][j]) for j in range(n)] for i in range(n)]
        T = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

        def compute_gso(Gcur):
            mu = [[0.0] * n for _ in range(n)]
            Bnorm = [0.0] * n
            for i in range(n):
                for j in range(i):
                    s = Gcur[i][j]
                    for m in range(j):
                        s -= mu[i][m] * mu[j][m] * Bnorm[m]
                    if Bnorm[j] <= 1e-18:
                        return None, None
                    mu[i][j] = s / Bnorm[j]
                bn = Gcur[i][i]
                for m in range(i):
                    bn -= mu[i][m] * mu[i][m] * Bnorm[m]
                if bn <= 1e-18:
                    return None, None
                Bnorm[i] = bn
            return mu, Bnorm

        Gcur = [list(row) for row in Gf]
        mu, Bnorm = compute_gso(Gcur)
        if mu is None:
            return I_n, I_n, G

        k = 1
        iters = 0
        max_iters = 2000 * n * n
        while k < n and iters < max_iters:
            iters += 1
            for j in range(k - 1, -1, -1):
                q = int(round(mu[k][j]))
                if q != 0:
                    # col k <- col k - q * col j in T
                    for r in range(n):
                        T[r][k] -= q * T[r][j]
                    # update Gcur symmetrically: row/col k -= q * row/col j
                    for r in range(n):
                        Gcur[k][r] -= q * Gcur[j][r]
                    for r in range(n):
                        Gcur[r][k] -= q * Gcur[r][j]
                    for m in range(j):
                        mu[k][m] -= q * mu[j][m]
                    mu[k][j] -= q
            if Bnorm[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * Bnorm[k - 1]:
                k += 1
            else:
                # swap cols k and k-1 in T and Gcur
                for r in range(n):
                    T[r][k], T[r][k - 1] = T[r][k - 1], T[r][k]
                Gcur[k], Gcur[k - 1] = Gcur[k - 1], Gcur[k]
                for r in range(n):
                    Gcur[r][k], Gcur[r][k - 1] = Gcur[r][k - 1], Gcur[r][k]
                mu, Bnorm = compute_gso(Gcur)
                if mu is None:
                    return I_n, I_n, G
                k = max(k - 1, 1)

        # Strictly verify unimodularity in exact integers!
        T_inv = inv_int_unimodular(T)
        Tf = [[Fraction(x) for x in row] for row in T]
        G_red = mat_mul(mat_T(Tf), mat_mul(G, Tf))
        return T, T_inv, G_red
    except Exception:
        return I_n, I_n, G


# ---------- 100% Exact Integer-Arithmetic Fincke-Pohst Enumeration ----------

class ExactFinckePohst:
    """
    100% exact pure-integer Fincke-Pohst enumerator on an LLL-preconditioned
    unimodularly equivalent Gram matrix G_red = T^T G T.
    Zero floating-point operations in the enumeration or pruning!
    """

    def __init__(self, G):
        self.n = len(G)
        self.G = G
        self.T, self.T_inv, self.G_red = lll_unimodular_transform(G)
        self.U, self.D, self.det_G = utdu_exact(self.G_red)
        # Pre-extract row denominators for U
        self.U_den = []
        self.U_num = []
        for i in range(self.n):
            d_i = lcm_list([self.U[i][j].denominator for j in range(i + 1, self.n)])
            self.U_den.append(d_i)
            self.U_num.append([
                (self.U[i][j] * d_i).numerator if j > i else (d_i if j == i else 0)
                for j in range(self.n)
            ])
        # Verify det(G_red) == det(G) implicitly since |det(T)| == 1

    def enumerate_shifted(self, center_orig_q, radius_sq_q, strict=False, exclude_zero=False, limit=None):
        """
        Enumerate ALL p in Z^n (in ORIGINAL coordinates) satisfying:
            ||p - center_orig_q||_G^2 < radius_sq_q   (if strict=True)
            ||p - center_orig_q||_G^2 <= radius_sq_q  (if strict=False)
        If exclude_zero=True, excludes p == (0,...,0).
        If limit is an int, stops as soon as `limit` points are found (useful for empty-sphere proof: limit=1).
        Returns list of tuples (p_tuple_int, dist_sq_Fraction).
        """
        n = self.n
        R2 = Fraction(radius_sq_q)
        if R2 < 0 or (strict and R2 == 0):
            return []

        # Transform center into reduced basis: c' = T_inv * center_orig_q
        c_red = [
            sum(Fraction(self.T_inv[i][j]) * center_orig_q[j] for j in range(n))
            for i in range(n)
        ]

        # Common denominator of c_red
        C_den = lcm_list([x.denominator for x in c_red])
        c_num = [(x * C_den).numerator for x in c_red]

        # Precompute integer scaling per level i:
        # shift_i = S_i / Q_i where Q_i = C_den * U_den[i]
        Q = [C_den * self.U_den[i] for i in range(n)]
        # Common integer multiplier M so K_i = M * D_i / Q_i^2 is an exact positive integer
        # and M * R2 is an exact integer
        denoms = [R2.denominator] + [self.D[i].denominator * Q[i] * Q[i] for i in range(n)]
        M = lcm_list(denoms)
        rem0 = (R2 * M).numerator
        K = [(self.D[i] * M // (Q[i] * Q[i])).numerator for i in range(n)]
        # Sanity check exactness of K[i]
        for i in range(n):
            assert self.D[i] * M == Fraction(K[i] * Q[i] * Q[i])

        U_num = self.U_num
        U_den = self.U_den
        T = self.T
        results = []
        x = [0] * n

        def recurse(level, rem_int):
            if limit is not None and len(results) >= limit:
                return
            # Compute S_i = -c_num[i]*U_den[i] + sum_{j>i} U_num[i][j]*(C_den*x[j] - c_num[j])
            Si = -c_num[level] * U_den[level]
            u_row = U_num[level]
            for j in range(level + 1, n):
                uij = u_row[j]
                if uij != 0:
                    Si += uij * (C_den * x[j] - c_num[j])

            Ki = K[level]
            Qi = Q[level]
            if strict:
                if rem_int <= 0:
                    return
                max_y2 = (rem_int - 1) // Ki
            else:
                if rem_int < 0:
                    return
                max_y2 = rem_int // Ki

            B = math.isqrt(max_y2)
            # Need -B <= Qi * xi + Si <= B
            x_min = (-B - Si + Qi - 1) // Qi
            x_max = (B - Si) // Qi
            if x_min > x_max:
                return

            if level == 0:
                for xi in range(x_min, x_max + 1):
                    yi = Qi * xi + Si
                    new_rem = rem_int - Ki * yi * yi
                    if (strict and new_rem > 0) or (not strict and new_rem >= 0):
                        x[0] = xi
                        # Transform back to original integer coords p = T * x
                        p = tuple(sum(T[r][c] * x[c] for c in range(n)) for r in range(n))
                        if exclude_zero and all(v == 0 for v in p):
                            continue
                        dist_sq = R2 - Fraction(new_rem, M)
                        results.append((p, dist_sq))
                        if limit is not None and len(results) >= limit:
                            return
            else:
                # For limit=1 (witness search), check nearest integer first for fast hit
                if limit is not None:
                    x0 = (-Si + Qi // 2) // Qi
                    if x0 < x_min:
                        x0 = x_min
                    elif x0 > x_max:
                        x0 = x_max
                    # zigzag order around x0
                    order = [x0]
                    step = 1
                    while x0 - step >= x_min or x0 + step <= x_max:
                        if x0 + step <= x_max:
                            order.append(x0 + step)
                        if x0 - step >= x_min:
                            order.append(x0 - step)
                        step += 1
                else:
                    order = range(x_min, x_max + 1)

                for xi in order:
                    yi = Qi * xi + Si
                    new_rem = rem_int - Ki * yi * yi
                    if (strict and new_rem > 0) or (not strict and new_rem >= 0):
                        x[level] = xi
                        recurse(level - 1, new_rem)
                        if limit is not None and len(results) >= limit:
                            return

        recurse(n - 1, rem0)
        return results

    def shortest_vectors(self):
        """
        Compute exact lambda_1^2 and all shortest nonzero lattice vectors via exact Fincke-Pohst.
        Uses progressive bound tightening starting from min reduced diagonal G_red[i][i].
        Returns (lambda1_sq_Fraction, list_of_shortest_p_tuples).
        """
        n = self.n
        zero = [Fraction(0)] * n
        upper = min(self.G_red[i][i] for i in range(n))
        # Fast tightening loop: if any strictly shorter vector exists, shrink upper!
        while True:
            hit = self.enumerate_shifted(zero, upper, strict=True, exclude_zero=True, limit=1)
            if not hit:
                break
            upper = hit[0][1]
        # Now enumerate all vectors with norm^2 == upper (using non-strict upper; none are < upper)
        all_min = self.enumerate_shifted(zero, upper, strict=False, exclude_zero=True)
        # Double-check none is strictly shorter
        for p, d2 in all_min:
            assert d2 == upper
        return upper, [p for p, _ in all_min]


# ---------- High-Precision (60-digit) Decimal Math ----------

def decimal_pi(prec=65):
    """Gauss-Legendre AGM for pi to `prec` decimal digits (pure stdlib)."""
    getcontext().prec = prec + 10
    a = Decimal(1)
    b = Decimal(1) / Decimal(2).sqrt()
    t = Decimal(1) / Decimal(4)
    p = Decimal(1)
    for _ in range(10):
        an = (a + b) / Decimal(2)
        b = (a * b).sqrt()
        diff = a - an
        t -= p * diff * diff
        a = an
        p *= Decimal(2)
    res = (a + b) * (a + b) / (Decimal(4) * t)
    getcontext().prec = prec
    return +res


def frac_to_decimal(f, prec=60):
    getcontext().prec = prec + 10
    res = Decimal(f.numerator) / Decimal(f.denominator)
    getcontext().prec = prec
    return +res


def decimal_nth_root(x, n, prec=60):
    """Compute x^(1/n) to `prec` digits via Newton's method."""
    getcontext().prec = prec + 15
    x = Decimal(x)
    if x <= 0:
        raise ValueError("nth root requires positive input")
    # Initial guess via float
    y = Decimal(str(float(x) ** (1.0 / n)))
    dn = Decimal(n)
    nm1 = n - 1
    for _ in range(30):
        yp = y ** nm1
        yn = ((dn - 1) * y + x / yp) / dn
        if abs(yn - y) <= Decimal(10) ** (-(prec + 8)):
            y = yn
            break
        y = yn
    getcontext().prec = prec
    return +y


def decimal_unit_ball_volume(n, prec=60):
    """Exact V_n = pi^(n/2) / Gamma(n/2 + 1) to `prec` digits."""
    getcontext().prec = prec + 15
    pi = decimal_pi(prec + 15)
    if n % 2 == 0:
        k = n // 2
        val = (pi ** k) / Decimal(math.factorial(k))
    else:
        # Gamma(n/2 + 1) = (n!! / 2^((n+1)/2)) * sqrt(pi)
        # V_n = pi^((n-1)/2) * 2^((n+1)/2) / n!!
        k = (n - 1) // 2
        dfact = 1
        for m in range(1, n + 1, 2):
            dfact *= m
        val = (pi ** k) * (Decimal(2) ** (k + 1)) / Decimal(dfact)
    getcontext().prec = prec
    return +val


def compute_certified_theta_gamma(n, R_cov2, lambda1_2, det_G, digits=35):
    """Compute certified high-precision Decimal Theta and gamma."""
    prec = digits + 25
    getcontext().prec = prec
    Vn = decimal_unit_ball_volume(n, prec)
    R2_d = frac_to_decimal(R_cov2, prec)
    l1_2_d = frac_to_decimal(lambda1_2, prec)
    detG_d = frac_to_decimal(det_G, prec)

    # Theta = V_n * (R^2)^(n/2) / sqrt(det_G)
    R_n = (R2_d ** (n // 2)) * (R2_d.sqrt() if n % 2 == 1 else Decimal(1))
    theta = Vn * R_n / detG_d.sqrt()
    gamma = Decimal(2) * (R2_d / l1_2_d).sqrt()

    fmt = f"{{:.{digits}f}}"
    return fmt.format(theta), fmt.format(gamma)
