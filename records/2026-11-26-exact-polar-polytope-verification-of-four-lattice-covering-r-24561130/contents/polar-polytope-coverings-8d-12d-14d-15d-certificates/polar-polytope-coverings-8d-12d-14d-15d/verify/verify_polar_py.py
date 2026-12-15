#!/usr/bin/env python3
"""
INDEPENDENT PURE-STDLIB EXACT-Q POLAR-POLYTOPE FACET-ORBIT VERIFIER (Python 3 stdlib ONLY).

Zero third-party libraries (no numpy, no scipy).
Zero floating-point arithmetic in ANY proof decision (100% exact int / fractions.Fraction).
Decimal(prec=60) is used ONLY after the entire proof passes to format Theta and gamma.

Supports BOTH certificate types:
  - "delaunay_polar_orbit" : 1-fold Delaunay polytope orbits (covering Theta_d & packing-covering gamma_d)
  - "kfold_polar_orbit"    : order-k Delaunay cell orbits (k-fold covering Theta_d^(k))

Mathematical proof verified (ZERO primal simplex triangulation):
  1. Exact symmetry & strict positive-definiteness of G = G_num / G_den via exact Bareiss-Sylvester LDL^T,
     with exact unimodular LLL preconditioning (verified |det T| == 1 and T * T^-1 == I).
  2. Exact Fincke-Pohst shortest vector enumeration -> exact lambda_1^2 and kissing number.
  3. For every orbit m:
     - Exact rational circumcenter c_m and R_m^2 from an affine basis of V_m (1-fold) or S_eq (order-k).
     - Complete exact Fincke-Pohst closed-ball enumeration on B_G(c_m, R_m^2):
         * 1-fold: strict interior == empty, boundary == V_m (no duplicates).
         * order-k: strict interior == S_in (|S_in| <= k-1), boundary == S_eq (|S_in|+|S_eq| >= k+1),
                    and independently generates exact scaled vertex set V_m = {sum(S_in U A)}.
     - Explicit verification of every lattice symmetry (U, t) in aut_P (|det U|==1, U^T M U == M,
       preserving V_m, and for order-k also preserving S_in and S_eq).
     - Polar interior point p_0 = (1/|V_m|) sum V_m check & polar vertex check y_f = a_f / (b_f - a_f.p_0) in P^o.
     - Exact Polar-Polytope Facet-Completeness Proof via Recursive Ridge Closure (5 modes:
       dim1, simplex, pyramid, auto_complete, equivariant) proving O_H(P_m) == F_all(P_m)
       by Balinski's theorem (connectedness of the 1-skeleton of P^o) + Diamond Property.
     - Exact facet-to-facet lattice tiling closure across every facet-orbit rep F of P_m:
       explicit unimodular lattice isometry (U, t) mapping neighbor orbit m' strictly onto the
       opposite side of H_F with exact facet vertex match (and exact order-k face split).
  4. Connectedness of the orbit adjacency graph from orbit 0.
"""

import itertools
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 60


# ===========================================================================
# 1. Exact Integer & Rational Linear Algebra (ZERO floats!)
# ===========================================================================

def gcd_list(vals):
    g = 0
    for v in vals:
        g = math.gcd(g, abs(v))
    return g


def lcm2(a, b):
    return abs(a * b) // math.gcd(a, b)


def exact_nearest_int(fr):
    """Exact nearest integer to Fraction fr (ties round away/up consistently, zero float)."""
    num = fr.numerator
    den = fr.denominator
    # floor(fr + 1/2) = floor((2*num + den) / (2*den))
    return (2 * num + den) // (2 * den)


def bareiss_det_int(mat):
    """Exact determinant of an n x n integer matrix via fraction-free Bareiss algorithm."""
    n = len(mat)
    if n == 0:
        return 1
    A = [list(row) for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n):
        if A[k][k] == 0:
            swap_row = -1
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    swap_row = r
                    break
            if swap_row == -1:
                return 0
            A[k], A[swap_row] = A[swap_row], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, n):
                num = A[i][j] * piv - aik * A[k][j]
                if num % prev_pivot != 0:
                    raise RuntimeError("Bareiss exact division failed")
                A[i][j] = num // prev_pivot
            A[i][k] = 0
        prev_pivot = piv
    return sign * A[n - 1][n - 1]


def solve_linear_fraction(A_in, b_in):
    """Exact Gaussian elimination over Fraction for square n x n system A x = b."""
    n = len(A_in)
    A = [[Fraction(x) for x in row] for row in A_in]
    b = [Fraction(x) for x in b_in]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv == -1:
            raise ValueError("Singular matrix in exact linear solve")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            b[col], b[piv] = b[piv], b[col]
        pv = A[col][col]
        for j in range(col, n):
            A[col][j] /= pv
        b[col] /= pv
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                for j in range(col, n):
                    A[r][j] -= f * A[col][j]
                b[r] -= f * b[col]
    return b


def invert_unimodular_int(T):
    """Exact integer inverse of unimodular integer matrix T (verified |det T| == 1)."""
    n = len(T)
    det = bareiss_det_int(T)
    if abs(det) != 1:
        raise ValueError(f"Matrix is not unimodular: det = {det}")
    # Solve T * X = I via augmented Fraction Gauss-Jordan
    aug = [
        [Fraction(T[r][c]) for c in range(n)]
        + [Fraction(1 if r == c else 0) for c in range(n)]
        for r in range(n)
    ]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv == -1:
            raise ValueError("Singular unimodular matrix")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][j] - f * aug[col][j] for j in range(2 * n)]
    Tinv = []
    for r in range(n):
        row = []
        for c in range(n):
            val = aug[r][n + c]
            if val.denominator != 1:
                raise RuntimeError("Inverse of unimodular matrix is not integral")
            row.append(val.numerator)
        Tinv.append(row)
    # Explicit identity check T * Tinv == I
    for i in range(n):
        for j in range(n):
            s = sum(T[i][k] * Tinv[k][j] for k in range(n))
            if s != (1 if i == j else 0):
                raise RuntimeError("T * Tinv != I")
    return Tinv


def mat_mul_int(A, B):
    m = len(A)
    k_len = len(B)
    n = len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(k_len)) for j in range(n)] for i in range(m)]


def mat_transpose(A):
    return [list(col) for col in zip(*A)]


def quad_form_int(M, v):
    n = len(v)
    s = 0
    for i in range(n):
        vi = v[i]
        if vi == 0:
            continue
        row = M[i]
        s += vi * vi * row[i]
        for j in range(i + 1, n):
            vj = v[j]
            if vj != 0:
                s += 2 * vi * vj * row[j]
    return s


def exact_affine_rank_int(pts, d):
    """Exact affine dimension of a sequence of integer points in Z^d via exact integer-cleared elimination."""
    m = len(pts)
    if m <= 1:
        return 0
    p0 = pts[0]
    # Maintain echelon basis rows as exact integer rows (primitive), with pivot column and pivot value
    # Row reduction: v <- p_r * v - v[pc] * row  (zero Fraction overhead!)
    basis_rows = []
    piv_cols = []
    piv_vals = []
    for idx in range(1, m):
        pk = pts[idx]
        v = [pk[c] - p0[c] for c in range(d)]
        for row, pc, pv in zip(basis_rows, piv_cols, piv_vals):
            vc = v[pc]
            if vc != 0:
                g = math.gcd(abs(vc), abs(pv))
                a = pv // g
                b = vc // g
                for c in range(d):
                    v[c] = a * v[c] - b * row[c]
        pc = -1
        for c in range(d):
            if v[c] != 0:
                pc = c
                break
        if pc != -1:
            g = gcd_list(v[pc:])
            if g > 1:
                v = [x // g for x in v]
            if v[pc] < 0:
                v = [-x for x in v]
            basis_rows.append(v)
            piv_cols.append(pc)
            piv_vals.append(v[pc])
            if len(piv_cols) == d:
                return d
    return len(piv_cols)


# ===========================================================================
# 2. Exact Rational Gram-LLL Preconditioning (ZERO floats!) & Bareiss LDL^T
# ===========================================================================

def exact_lll_unimodular(M, max_steps=1500):
    """
    Exact Fraction Gram-based LLL preconditioning (delta = 3/4 or 99/100, ZERO floats!).
    Produces unimodular integer T (verified |det T| == 1 and T * T^-1 == I) so T Z^n == Z^n.
    """
    n = len(M)
    G = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    T = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    delta = Fraction(99, 100)

    def compute_gso():
        mu = [[Fraction(0)] * n for _ in range(n)]
        B = [Fraction(0)] * n
        for i in range(n):
            for j in range(i):
                s = G[i][j]
                for k in range(j):
                    s -= mu[i][k] * mu[j][k] * B[k]
                if B[j] <= 0:
                    raise ValueError(f"Gram matrix not positive definite during LLL (B[{j}]={B[j]})")
                mu[i][j] = s / B[j]
            s = G[i][i]
            for k in range(i):
                s -= mu[i][k] * mu[i][k] * B[k]
            if s <= 0:
                raise ValueError(f"Gram matrix not positive definite during LLL (B[{i}]={s})")
            B[i] = s
        return mu, B

    mu, B = compute_gso()
    k = 1
    steps = 0
    while k < n and steps < max_steps:
        steps += 1
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = exact_nearest_int(mu[k][j])
                if q != 0:
                    for r in range(n):
                        T[r][k] -= q * T[r][j]
                    Gkk = G[k][k] - 2 * q * G[k][j] + q * q * G[j][j]
                    for r in range(n):
                        if r != k:
                            G[r][k] -= q * G[r][j]
                            G[k][r] = G[r][k]
                    G[k][k] = Gkk
                    mu, B = compute_gso()
        if B[k] < (delta - mu[k][k - 1] * mu[k][k - 1]) * B[k - 1]:
            for r in range(n):
                T[r][k], T[r][k - 1] = T[r][k - 1], T[r][k]
            G[k], G[k - 1] = G[k - 1], G[k]
            for r in range(n):
                G[r][k], G[r][k - 1] = G[r][k - 1], G[r][k]
            mu, B = compute_gso()
            k = max(k - 1, 1)
        else:
            k += 1

    Tinv = invert_unimodular_int(T)
    M_red = mat_mul_int(mat_mul_int(mat_transpose(T), M), T)
    return T, Tinv, M_red


def exact_bareiss_ldl_int(M):
    """
    Exact Sylvester-Bareiss factorization of symmetric PD integer matrix M:
      Q_lcm * (x^T M x) = sum_{i=0}^{n-1} mults[i] * (sum_{j=i}^{n-1} R[i][j] x_j)^2
    with leading principal minors deltas[1..n] > 0.
    """
    n = len(M)
    for i in range(n):
        for j in range(n):
            if M[i][j] != M[j][i]:
                raise ValueError(f"Gram matrix not symmetric at ({i},{j})")

    A = [list(row) for row in M]
    deltas = [1]
    R = [[0] * n for _ in range(n)]
    for i in range(n):
        d_prev = deltas[i]
        d_cur = A[i][i]
        if d_cur <= 0:
            raise ValueError(f"Gram matrix not positive definite: leading minor {i+1} = {d_cur} <= 0")
        deltas.append(d_cur)
        for j in range(i, n):
            R[i][j] = A[i][j]
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                num = d_cur * A[r][c] - A[i][r] * A[i][c]
                if num % d_prev != 0:
                    raise RuntimeError("Sylvester-Bareiss exact division failed")
                A[r][c] = num // d_prev

    denoms = [deltas[i] * deltas[i + 1] for i in range(n)]
    Q_lcm = 1
    for d in denoms:
        Q_lcm = lcm2(Q_lcm, d)
    mults = [Q_lcm // d for d in denoms]
    g = gcd_list([Q_lcm] + mults)
    Q_lcm //= g
    mults = [m // g for m in mults]

    # Exact algebraic self-check on all basis vectors e_k and e_k + e_l
    for k in range(n):
        lhs = Q_lcm * M[k][k]
        rhs = sum(mults[i] * (R[i][k] ** 2) for i in range(k + 1))
        if lhs != rhs:
            raise RuntimeError(f"LDL^T identity failed on e_{k}")
    for k in range(n):
        for l in range(k + 1, n):
            lhs = Q_lcm * (M[k][k] + 2 * M[k][l] + M[l][l])
            rhs = sum(mults[i] * ((R[i][k] + R[i][l]) ** 2) for i in range(l + 1))
            if lhs != rhs:
                raise RuntimeError(f"LDL^T identity failed on e_{k}+e_{l}")

    return deltas, R, Q_lcm, mults


# ===========================================================================
# 3. Exact Integer Bareiss-Cholesky Fincke-Pohst Enumerator
# ===========================================================================

class ExactFinckePohst:
    def __init__(self, G_num, G_den):
        if not isinstance(G_den, int) or isinstance(G_den, bool) or G_den <= 0:
            raise ValueError(f"Invalid G_den: {G_den}")
        n = len(G_num)
        if n < 1 or any(len(row) != n for row in G_num):
            raise ValueError("G_num must be non-empty square matrix")
        for row in G_num:
            for x in row:
                if not isinstance(x, int) or isinstance(x, bool):
                    raise ValueError("G_num contains non-integer")
        self.n = n
        g = gcd_list([G_den] + [G_num[i][j] for i in range(n) for j in range(n)])
        self.M = [[G_num[i][j] // g for j in range(n)] for i in range(n)]
        self.D0 = G_den // g

        # Exact symmetry check before LLL
        for i in range(n):
            for j in range(i + 1, n):
                if self.M[i][j] != self.M[j][i]:
                    raise ValueError(f"G_num not symmetric at ({i},{j})")

        self.T, self.Tinv, self.M_red = exact_lll_unimodular(self.M)
        self.deltas, self.R, self.Q_lcm, self.mults = exact_bareiss_ldl_int(self.M_red)
        self.det_M = self.deltas[n]
        if self.det_M != bareiss_det_int(self.M):
            raise RuntimeError("det(M_red) != det(M)")
        self.det_G = Fraction(self.det_M, self.D0 ** n)

    def enumerate_ellipsoid(self, center_frac, r2_frac_G, stop_on_strict_interior=False):
        """
        Enumerate ALL z in Z^n with (z - center)^T G (z - center) <= r2_frac_G.
        Returns (interior_list, boundary_list):
          interior_list: [(z_tuple, dist2_Fraction), ...] with dist2 < r2_frac_G
          boundary_list: [z_tuple, ...] with dist2 == r2_frac_G
        """
        n = self.n
        c_red = [sum(self.Tinv[i][j] * center_frac[j] for j in range(n)) for i in range(n)]
        L = 1
        for x in c_red:
            L = lcm2(L, x.denominator)
        p = [int(x * L) for x in c_red]

        r2_M = r2_frac_G * self.D0
        R_num = r2_M.numerator
        R_den = r2_M.denominator
        rhs_num = self.Q_lcm * (L * L) * R_num
        B_int = rhs_num // R_den
        exact_boundary_possible = (rhs_num % R_den == 0)

        R = self.R
        deltas = self.deltas
        mults = self.mults
        steps = [deltas[i + 1] * L for i in range(n)]
        dp = [deltas[i + 1] * p[i] for i in range(n)]

        interior = []
        boundary = []
        w = [0] * n
        y = [0] * n
        T = self.T
        M_red = self.M_red
        D0_L2 = self.D0 * L * L
        aborted = [False]

        def rec(i, rem):
            if aborted[0]:
                return
            row_i = R[i]
            off = -dp[i]
            for j in range(i + 1, n):
                off += row_i[j] * y[j]
            mi = mults[i]
            h = math.isqrt(rem // mi)
            st = steps[i]
            lo_num = -off - h
            hi_num = -off + h
            z_min = -((-lo_num) // st)
            z_max = hi_num // st

            if i == 0:
                for wi in range(z_min, z_max + 1):
                    val = st * wi + off
                    e_rem = rem - mi * val * val
                    if e_rem < 0:
                        continue
                    w[0] = wi
                    y[0] = L * wi - p[0]
                    z_orig = tuple(sum(T[r][c] * w[c] for c in range(n)) for r in range(n))
                    if e_rem == 0 and exact_boundary_possible:
                        boundary.append(z_orig)
                    else:
                        d2_num = quad_form_int(M_red, y)
                        d2 = Fraction(d2_num, D0_L2)
                        interior.append((z_orig, d2))
                        if stop_on_strict_interior:
                            aborted[0] = True
                            return
            else:
                for wi in range(z_min, z_max + 1):
                    val = st * wi + off
                    new_rem = rem - mi * val * val
                    if new_rem < 0:
                        continue
                    w[i] = wi
                    y[i] = L * wi - p[i]
                    rec(i - 1, new_rem)
                    if aborted[0]:
                        return

        rec(n - 1, B_int)
        return interior, boundary

    def find_exact_shortest_vectors(self):
        n = self.n
        ub_M = min(self.M_red[i][i] for i in range(n))
        ub_G = Fraction(ub_M, self.D0)
        zero_c = [Fraction(0)] * n
        interior, boundary = self.enumerate_ellipsoid(zero_c, ub_G, stop_on_strict_interior=False)

        best_d2 = ub_G
        best_vecs = []
        for z, d2 in interior:
            if all(x == 0 for x in z):
                continue
            if d2 < best_d2:
                best_d2 = d2
                best_vecs = [z]
            elif d2 == best_d2:
                best_vecs.append(z)
        if best_d2 == ub_G:
            for z in boundary:
                if not all(x == 0 for x in z):
                    best_vecs.append(z)
        for z in best_vecs:
            if Fraction(quad_form_int(self.M, z), self.D0) != best_d2:
                raise RuntimeError("SVP verification mismatch")
        return best_d2, len(best_vecs), best_vecs


def exact_circumcenter_polytope(verts, M_int, D0_int):
    """Solve exact rational circumcenter c and R^2 from an affine basis of verts, verifying ALL verts lie on S(c, R)."""
    n = len(M_int)
    if len(verts) < n + 1:
        raise ValueError(f"Too few vertices for circumsphere: {len(verts)} < {n+1}")
    v0 = verts[0]
    basis_idx = [0]
    rows = []
    piv_cols = []
    piv_vals = []
    for idx in range(1, len(verts)):
        vk = verts[idx]
        v = [vk[j] - v0[j] for j in range(n)]
        for row, pc, pv in zip(rows, piv_cols, piv_vals):
            vc = v[pc]
            if vc != 0:
                g = math.gcd(abs(vc), abs(pv))
                a = pv // g
                b = vc // g
                for c in range(n):
                    v[c] = a * v[c] - b * row[c]
        pc = -1
        for c in range(n):
            if v[c] != 0:
                pc = c
                break
        if pc != -1:
            g = gcd_list(v[pc:])
            if g > 1:
                v = [x // g for x in v]
            if v[pc] < 0:
                v = [-x for x in v]
            rows.append(v)
            piv_cols.append(pc)
            piv_vals.append(v[pc])
            basis_idx.append(idx)
            if len(basis_idx) == n + 1:
                break
    if len(basis_idx) != n + 1:
        raise ValueError(f"Sphere point set not full-dimensional: affine rank {len(basis_idx)-1} < {n}")

    q0 = quad_form_int(M_int, v0)
    A = []
    b = []
    for idx in basis_idx[1:]:
        vk = verts[idx]
        diff = [vk[j] - v0[j] for j in range(n)]
        row = [sum(diff[r] * M_int[r][c] for r in range(n)) for c in range(n)]
        A.append(row)
        b.append(Fraction(quad_form_int(M_int, vk) - q0, 2))
    c = solve_linear_fraction(A, b)

    def dist2_to_c(v):
        dc = [Fraction(v[j]) - c[j] for j in range(n)]
        s = Fraction(0)
        for i in range(n):
            dci = dc[i]
            if dci == 0:
                continue
            row = M_int[i]
            s += dci * dci * row[i]
            for j in range(i + 1, n):
                dcj = dc[j]
                if dcj != 0 and row[j] != 0:
                    s += 2 * dci * dcj * row[j]
        return s / D0_int

    r2 = dist2_to_c(v0)
    if r2 <= 0:
        raise ValueError(f"Non-positive circumradius squared: {r2}")
    for idx, vk in enumerate(verts[1:], start=1):
        if dist2_to_c(vk) != r2:
            raise ValueError(f"Vertex {idx} does not lie on exact circumsphere")
    return c, r2


# ===========================================================================
# 4. Exact Polar-Polytope Facet-Completeness Verifier (ZERO triangulation!)
# ===========================================================================

def popcount(x):
    return bin(x).count("1")


def mask_to_indices(mask):
    out = []
    tmp = mask
    while tmp:
        lsb = tmp & -tmp
        out.append(lsb.bit_length() - 1)
        tmp ^= lsb
    return out


def apply_perm_mask(perm, mask):
    """Apply vertex index permutation `perm` to bitmask `mask`."""
    if perm is None:
        return mask
    res = 0
    tmp = mask
    while tmp:
        lsb = tmp & -tmp
        idx = lsb.bit_length() - 1
        res |= (1 << perm[idx])
        tmp ^= lsb
    return res


def validate_int_vec(vec, n, label):
    if not isinstance(vec, list) or len(vec) != n:
        raise ValueError(f"{label} must be list of length {n}")
    for x in vec:
        if not isinstance(x, int) or isinstance(x, bool):
            raise ValueError(f"{label} contains non-integer")
    return tuple(vec)


def verify_auto_complete_masks(V, V_Q_mask, facet_masks, q, d, memo):
    """
    Exact non-equivariant recursive ridge-closure on bitmasks.
    Precondition: EVERY mask in `facet_masks` is ALREADY verified to be a distinct true (q-1)-face of Q = conv(V_Q).
    Proves `facet_masks` == F_all(Q) by Balinski's theorem + Diamond Property.
    """
    r = len(facet_masks)
    if r == 0:
        raise ValueError("Empty facet set in auto_complete")
    key = (V_Q_mask, q)
    fset = frozenset(facet_masks)
    if key in memo:
        if memo[key] != fset:
            raise ValueError(f"Memoized face mismatch at dim {q}: got {len(fset)} facets, expected {len(memo[key])}")
        return

    if q == 1:
        # 1D segment has exactly 2 true endpoints
        if r != 2:
            raise ValueError(f"1D face must have exactly 2 endpoints, got {r}")
        memo[key] = fset
        return

    nv = popcount(V_Q_mask)
    if nv == q + 1:
        # q-simplex has exactly q + 1 facets
        if r != q + 1:
            raise ValueError(f"Simplex of dim {q} must have {q+1} facets, got {r}")
        memo[key] = fset
        return

    if q == 2:
        # Fast exact 2D polygon edge-cycle closure:
        # Extract the 2 extreme endpoints of each 1D edge F_i; in a convex 2D polygon,
        # the 1-skeleton is a single cycle C_m, so a non-empty set of true edges is ALL edges
        # iff every incident corner vertex has degree EXACTLY 2!
        deg = Counter()
        edge_pairs = set()
        for fm in facet_masks:
            idxs = mask_to_indices(fm)
            # Find first coordinate where edge varies
            var_c = -1
            for c in range(d):
                vals = [V[i][c] for i in idxs]
                if min(vals) < max(vals):
                    var_c = c
                    break
            if var_c == -1:
                raise ValueError("Degenerate 1D edge in 2D face")
            u = min(idxs, key=lambda i: V[i][var_c])
            w = max(idxs, key=lambda i: V[i][var_c])
            if u == w:
                raise ValueError("Edge has identical endpoints")
            ep = (u, w) if u < w else (w, u)
            if ep in edge_pairs:
                raise ValueError("Duplicate edge endpoints in 2D face")
            edge_pairs.add(ep)
            deg[u] += 1
            deg[w] += 1
        if len(deg) < 3 or any(cnt != 2 for cnt in deg.values()):
            raise ValueError(f"2D polygon closure failed: vertex degrees = {dict(Counter(deg.values()))}")
        memo[key] = fset
        return

    # Fast path when ALL facets of Q are simplicial (|V_F| == q)
    if all(popcount(fm) == q for fm in facet_masks):
        rcount = Counter()
        for fm in facet_masks:
            tmp = fm
            while tmp:
                lsb = tmp & -tmp
                rcount[fm ^ lsb] += 1
                tmp ^= lsb
        if any(cnt != 2 for cnt in rcount.values()):
            raise ValueError(f"Simplicial ridge closure failed at dim {q}: counts = {dict(Counter(rcount.values()))}")
        memo[key] = fset
        return

    # General case (q >= 3): verify each facet F_i's boundary is closed by ridges F_i & F_j
    for i in range(r):
        fi = facet_masks[i]
        nfi = popcount(fi)
        if nfi == q:
            # Simplicial facet F_i: every (q-1)-subset must appear as fi & fj for some j != i
            needed = set()
            tmp = fi
            while tmp:
                lsb = tmp & -tmp
                needed.add(fi ^ lsb)
                tmp ^= lsb
            found = set()
            for j in range(r):
                if j == i:
                    continue
                inter = fi & facet_masks[j]
                if inter in needed:
                    found.add(inter)
            if found != needed:
                raise ValueError(
                    f"Simplicial facet missing ridges at dim {q}: found {len(found)}/{len(needed)}"
                )
            continue

        # Non-simplicial facet F_i: collect all intersections with >= q - 1 vertices
        cands = set()
        for j in range(r):
            if j == i:
                continue
            inter = fi & facet_masks[j]
            if popcount(inter) >= q - 1:
                cands.add(inter)
        # Filter to inclusion-maximal intersections, then check exact affine rank == q - 2
        cands_sorted = sorted(cands, key=lambda x: -popcount(x))
        ridges = []
        for c_mask in cands_sorted:
            if any((c_mask & rm) == c_mask for rm in ridges):
                continue
            pts = [V[idx] for idx in mask_to_indices(c_mask)]
            if exact_affine_rank_int(pts, d) == q - 2:
                ridges.append(c_mask)
        if not ridges:
            raise ValueError(f"Non-simplicial facet has zero verified ridges at dim {q}")
        verify_auto_complete_masks(V, fi, ridges, q - 1, d, memo)

    memo[key] = fset


def verify_face_node(V, V_Q_mask, q, d, ancestor_masks, aut_perms, node, memo, is_top_level=False):
    """
    Unified 5-mode Exact Polar-Polytope / Equivariant Recursive Ridge-Closure Verifier.
    Returns (facet_masks, total_nodes_checked).
    """
    mode = node.get("proof_mode", "auto_complete")
    facets_json = node.get("facets")
    if not isinstance(facets_json, list) or len(facets_json) == 0:
        raise ValueError(f"Empty or missing facets list at dim {q}")

    Q_indices = mask_to_indices(V_Q_mask)

    # Top-level explicit polar interior point p_0 = (1/|V|) sum V (strictly inside P!)
    if is_top_level:
        N_v = len(V)
        sum_V = [sum(V[i][c] for i in range(N_v)) for c in range(d)]

    # Step 1: Verify EVERY listed facet rep F_i is a distinct genuine true (q-1)-face of Q!
    facet_masks = []
    seen_masks = set()
    for fi_idx, fac in enumerate(facets_json):
        a_int = validate_int_vec(fac["a_int"], d, f"facet {fi_idx} a_int")
        b_int = fac["b_int"]
        if not isinstance(b_int, int) or isinstance(b_int, bool):
            raise ValueError(f"facet {fi_idx} b_int must be integer")
        g = gcd_list(a_int)
        if g == 0:
            raise ValueError(f"facet {fi_idx} has zero normal vector")
        if is_top_level and g != 1:
            raise ValueError(f"top-level facet {fi_idx} normal a_int is not primitive (gcd={g})")

        # Supporting hyperplane check on ALL points of V_Q
        tight_mask = 0
        strict_below = 0
        for idx in Q_indices:
            v = V[idx]
            dot = sum(a_int[c] * v[c] for c in range(d))
            if dot > b_int:
                raise ValueError(
                    f"Facet {fi_idx} at dim {q} VIOLATES supporting inequality: a.v={dot} > b={b_int}"
                )
            elif dot == b_int:
                tight_mask |= (1 << idx)
            else:
                strict_below += 1
        if strict_below == 0 or tight_mask == 0:
            raise ValueError(f"Facet {fi_idx} at dim {q} is not a proper face of Q")

        # Top-level explicit polar vertex check:
        #   p_0 = sum_V / N_v  =>  b_int - a_int . p_0 = (N_v * b_int - a_int . sum_V) / N_v > 0
        #   Polar vertex y_f = a_int / (b_int - a_int . p_0) satisfies (v - p_0) . y_f <= 1 forall v in V,
        #   with equality iff v in V_f!
        if is_top_level:
            denom_num = N_v * b_int - sum(a_int[c] * sum_V[c] for c in range(d))
            if denom_num <= 0:
                raise ValueError(f"Top-level facet {fi_idx} fails polar interior-point check (b - a.p0 <= 0)")

        if tight_mask in seen_masks:
            raise ValueError(f"Duplicate facet tight-set at dim {q}, facet #{fi_idx}")
        seen_masks.add(tight_mask)

        # Verify exact affine dimension == q - 1
        f_pts = [V[idx] for idx in mask_to_indices(tight_mask)]
        rk = exact_affine_rank_int(f_pts, d)
        if rk != q - 1:
            raise ValueError(f"Facet {fi_idx} at dim {q} has affine dim {rk} != {q-1}")
        facet_masks.append(tight_mask)

    r = len(facet_masks)
    nodes_checked = 1

    def check_sym(sym_id):
        if sym_id == -1:
            return None
        if not isinstance(sym_id, int) or isinstance(sym_id, bool) or not (0 <= sym_id < len(aut_perms)):
            raise ValueError(f"Invalid sym_id {sym_id} (aut_P size {len(aut_perms)})")
        perm = aut_perms[sym_id]
        for am in ancestor_masks:
            if apply_perm_mask(perm, am) != am:
                raise ValueError(f"Symmetry {sym_id} does NOT stabilize ancestor face mask")
        return perm

    # Step 2: Mode-specific completeness proof
    if mode == "dim1":
        if q != 1:
            raise ValueError(f"proof_mode='dim1' invalid for q={q}")
        var_c = -1
        for c in range(d):
            vals = [V[i][c] for i in Q_indices]
            if min(vals) < max(vals):
                var_c = c
                break
        if var_c == -1:
            raise ValueError("Degenerate 1D face in dim1 mode")
        i_min = min(Q_indices, key=lambda i: V[i][var_c])
        i_max = max(Q_indices, key=lambda i: V[i][var_c])
        targets = {1 << i_min, 1 << i_max}
        if "endpoint_witnesses" in node:
            wits = node["endpoint_witnesses"]
            covered = set()
            for w in wits:
                rep = w["rep"]
                sym = w.get("sym", -1)
                if not (0 <= rep < r):
                    raise ValueError("dim1 witness rep out of range")
                perm = check_sym(sym)
                covered.add(apply_perm_mask(perm, facet_masks[rep]))
            if not targets.issubset(covered):
                raise ValueError("dim1 endpoint_witnesses do not cover both endpoints")
        else:
            if set(facet_masks) != targets:
                raise ValueError("dim1 facets do not match both endpoints")

    elif mode == "simplex":
        if len(Q_indices) != q + 1:
            raise ValueError(f"proof_mode='simplex' requires |V_Q|={q+1}, got {len(Q_indices)}")
        targets = {V_Q_mask ^ (1 << idx) for idx in Q_indices}
        if "simplex_witnesses" in node:
            covered = set()
            for w in node["simplex_witnesses"]:
                rep = w["rep"]
                sym = w.get("sym", -1)
                if not (0 <= rep < r):
                    raise ValueError("simplex witness rep out of range")
                perm = check_sym(sym)
                covered.add(apply_perm_mask(perm, facet_masks[rep]))
            if not targets.issubset(covered):
                raise ValueError("simplex_witnesses do not cover all q+1 simplex facets")
        else:
            if len(facet_masks) != q + 1 or set(facet_masks) != targets:
                raise ValueError(f"simplex facets incomplete: got {len(facet_masks)}/{q+1}")

    elif mode == "pyramid":
        if q < 2:
            raise ValueError(f"proof_mode='pyramid' invalid for q={q}")
        apex = node["apex"]
        if not isinstance(apex, int) or isinstance(apex, bool) or not ((V_Q_mask >> apex) & 1):
            raise ValueError(f"Invalid pyramid apex {apex}")
        V_base_mask = V_Q_mask ^ (1 << apex)
        base_pts = [V[idx] for idx in mask_to_indices(V_base_mask)]
        if exact_affine_rank_int(base_pts, d) != q - 1:
            raise ValueError("Pyramid base does not have affine dim q-1")
        # Check base facet is covered
        bw = node["base_witness"]
        if not (0 <= bw["rep"] < r):
            raise ValueError("pyramid base_witness rep out of range")
        b_perm = check_sym(bw.get("sym", -1))
        if apply_perm_mask(b_perm, facet_masks[bw["rep"]]) != V_base_mask:
            raise ValueError("pyramid base_witness does not map rep to V_base")
        # Recursively certify base
        base_fmasks, sub_n = verify_face_node(
            V, V_base_mask, q - 1, d,
            ancestor_masks + [V_base_mask], aut_perms, node["base_proof"], memo, is_top_level=False
        )
        nodes_checked += sub_n
        pwits = node["pyr_witnesses"]
        if len(pwits) != len(base_fmasks):
            raise ValueError("pyramid pyr_witnesses count mismatch with base facets")
        for m_idx, (rfm, pw) in enumerate(zip(base_fmasks, pwits)):
            if not (0 <= pw["rep"] < r):
                raise ValueError(f"pyramid witness {m_idx} rep out of range")
            p_perm = check_sym(pw.get("sym", -1))
            expected_mask = rfm | (1 << apex)
            if apply_perm_mask(p_perm, facet_masks[pw["rep"]]) != expected_mask:
                raise ValueError(f"pyramid witness {m_idx} does not match R_m U {{apex}}")

    elif mode == "auto_complete":
        verify_auto_complete_masks(V, V_Q_mask, facet_masks, q, d, memo)

    elif mode == "polar_dd":
        # Exact Incremental Beneath-Beyond / Polar Double Description (Grünbaum Thm 5.2.1 + Fukuda-Prodon Prop 7(c)):
        # Runs in 100% exact integer arithmetic (ZERO floats, ZERO recursion, ZERO triangulation!).
        dd_order = node["dd_order"]
        if not isinstance(dd_order, list) or len(dd_order) != len(Q_indices):
            raise ValueError(f"polar_dd dd_order length mismatch: got {len(dd_order) if isinstance(dd_order, list) else None}, expected {len(Q_indices)}")
        if set(dd_order) != set(Q_indices):
            raise ValueError("polar_dd dd_order is not a permutation of V_Q")
        for idx in dd_order:
            if not isinstance(idx, int) or isinstance(idx, bool):
                raise ValueError("polar_dd dd_order contains non-integer")

        basis_idx = dd_order[: q + 1]
        if exact_affine_rank_int([V[idx] for idx in basis_idx], d) != q:
            raise ValueError("polar_dd initial q+1 vertices are not affinely independent")

        # Build exact initial q+1 supporting hyperplanes of the q-simplex conv(basis_idx) inside aff(Q)
        def solve_simplex_facet_exact(omit_pos):
            f_idx = [basis_idx[k] for k in range(q + 1) if k != omit_pos]
            w_idx = basis_idx[omit_pos]
            u0 = V[f_idx[0]]
            mat = []
            for idx in f_idx[1:]:
                mat.append([Fraction(V[idx][c] - u0[c]) for c in range(d)] + [Fraction(0)])
            mat.append([Fraction(V[w_idx][c] - u0[c]) for c in range(d)] + [Fraction(-1)])
            # Exact RREF
            pcols = []
            rr = 0
            for col in range(d):
                if rr >= q:
                    break
                piv = next((r2 for r2 in range(rr, q) if mat[r2][col] != 0), None)
                if piv is None:
                    continue
                if piv != rr:
                    mat[rr], mat[piv] = mat[piv], mat[rr]
                pv = mat[rr][col]
                mat[rr] = [x / pv for x in mat[rr]]
                for r2 in range(q):
                    if r2 != rr and mat[r2][col] != 0:
                        fac = mat[r2][col]
                        mat[r2] = [mat[r2][c] - fac * mat[rr][c] for c in range(d + 1)]
                pcols.append(col)
                rr += 1
            if len(pcols) != q:
                raise ValueError("polar_dd initial simplex singular")
            aq = [Fraction(0)] * d
            for r_i, pc in enumerate(pcols):
                aq[pc] = mat[r_i][d]
            cd = 1
            for x in aq:
                cd = lcm2(cd, x.denominator)
            a_v = [(x * cd).numerator for x in aq]
            g_v = gcd_list(a_v)
            if g_v == 0:
                raise ValueError("polar_dd zero initial normal")
            a_v = [x // g_v for x in a_v]
            b_v = sum(a_v[c] * u0[c] for c in range(d))
            if sum(a_v[c] * V[w_idx][c] for c in range(d)) >= b_v:
                raise ValueError("polar_dd initial facet orientation error")
            m_v = 0
            for idx in f_idx:
                m_v |= (1 << idx)
            return [a_v, b_v, m_v]

        cur_facs = [solve_simplex_facet_exact(k) for k in range(q + 1)]

        # Incremental beneath-beyond steps for remaining vertices
        for vi in dd_order[q + 1 :]:
            v_pt = V[vi]
            v_bit = 1 << vi
            vals = []
            pos_idx = []
            neg_idx = []
            zero_idx = []
            for fi_i, (af, bf, mf) in enumerate(cur_facs):
                s = sum(af[c] * v_pt[c] for c in range(d)) - bf
                vals.append(s)
                if s > 0:
                    pos_idx.append(fi_i)
                elif s < 0:
                    neg_idx.append(fi_i)
                else:
                    zero_idx.append(fi_i)
            if not pos_idx:
                for fi_i in zero_idx:
                    cur_facs[fi_i][2] |= v_bit
                continue

            all_masks = [f[2] for f in cur_facs]
            nf_cur = len(cur_facs)
            # Precompute inverted vertex->facet bitmasks for O(q) C-speed Fukuda-Prodon Prop 7(c) test:
            # bit k of inc_facets[u] is 1 iff u in all_masks[k].
            inc_facets = {}
            for k_i, mk in enumerate(all_masks):
                k_bit = 1 << k_i
                tmp = mk
                while tmp:
                    lsb = tmp & -tmp
                    u_v = lsb.bit_length() - 1
                    inc_facets[u_v] = inc_facets.get(u_v, 0) | k_bit
                    tmp ^= lsb
            all_f_bits = (1 << nf_cur) - 1

            next_facs = [cur_facs[fi_i] for fi_i in neg_idx]
            for fi_i in zero_idx:
                af, bf, mf = cur_facs[fi_i]
                next_facs.append([af, bf, mf | v_bit])

            for ip in pos_idx:
                mp = all_masks[ip]
                sp = vals[ip]
                ap, bp, _ = cur_facs[ip]
                ip_bit = 1 << ip
                for in_i in neg_idx:
                    R_m = mp & all_masks[in_i]
                    if popcount(R_m) < q - 1:
                        continue
                    # Fukuda-Prodon Prop 7(c): R_m is a ridge iff ONLY ip and in_i contain all vertices of R_m
                    pair_bits = ip_bit | (1 << in_i)
                    common = all_f_bits
                    tmp = R_m
                    while tmp:
                        lsb = tmp & -tmp
                        common &= inc_facets[lsb.bit_length() - 1]
                        if common == pair_bits:
                            break
                        tmp ^= lsb
                    if common != pair_bits:
                        continue
                    sn = -vals[in_i]
                    g_s = math.gcd(sp, sn)
                    cp = sn // g_s
                    cn = sp // g_s
                    an, bn, _ = cur_facs[in_i]
                    a_new = [cp * ap[c] + cn * an[c] for c in range(d)]
                    b_new = cp * bp + cn * bn
                    g_a = gcd_list(a_new)
                    if g_a == 0 or b_new % g_a != 0:
                        raise ValueError("polar_dd degenerate new facet")
                    a_new = [x // g_a for x in a_new]
                    b_new //= g_a
                    next_facs.append([a_new, b_new, R_m | v_bit])
            cur_facs = next_facs

        # Recompute exact tight masks on ALL Q_indices (zero trust!)
        dd_masks = set()
        for af, bf, _ in cur_facs:
            tm = 0
            for idx in Q_indices:
                dot = sum(af[c] * V[idx][c] for c in range(d))
                if dot > bf:
                    raise ValueError("polar_dd final facet violates support")
                if dot == bf:
                    tm |= (1 << idx)
            dd_masks.add(tm)

        if "dd_witnesses" in node:
            covered = set()
            for w in node["dd_witnesses"]:
                rep = w["rep"]
                sym = w.get("sym", -1)
                if not isinstance(rep, int) or isinstance(rep, bool) or not (0 <= rep < r):
                    raise ValueError("polar_dd dd_witness rep out of range")
                perm = check_sym(sym)
                covered.add(apply_perm_mask(perm, facet_masks[rep]))
            if not dd_masks.issubset(covered):
                raise ValueError(f"polar_dd dd_witnesses incomplete: covered {len(dd_masks & covered)}/{len(dd_masks)} facets")
        else:
            if set(facet_masks) != dd_masks:
                raise ValueError(f"polar_dd facet set mismatch: cert has {len(facet_masks)}, exact DD has {len(dd_masks)}")

    elif mode == "equivariant":
        if q < 2:
            raise ValueError(f"proof_mode='equivariant' requires q >= 2, got {q}")
        for fi_idx, (fac, fi_mask) in enumerate(zip(facets_json, facet_masks)):
            if "ridge_proof" in fac:
                rp = fac["ridge_proof"]
                ridge_masks, sub_n = verify_face_node(
                    V, fi_mask, q - 1, d,
                    ancestor_masks + [fi_mask], aut_perms, rp, memo, is_top_level=False
                )
                nodes_checked += sub_n
                # Verify EVERY ridge rep in ridge_proof["facets"] has a valid adjacent facet witness in Q!
                for rm_idx, (rfac, rmask) in enumerate(zip(rp["facets"], ridge_masks)):
                    adj_j = rfac["adj_facet_rep"]
                    adj_g = rfac.get("adj_sym_id", -1)
                    if not isinstance(adj_j, int) or isinstance(adj_j, bool) or not (0 <= adj_j < r):
                        raise ValueError(f"equivariant adj_facet_rep {adj_j} out of range at dim {q}")
                    perm = check_sym(adj_g)
                    img_mask = apply_perm_mask(perm, facet_masks[adj_j])
                    if img_mask == fi_mask:
                        raise ValueError(
                            f"equivariant adj witness maps facet {fi_idx} to itself at dim {q}, ridge {rm_idx}"
                        )
                    if (fi_mask & img_mask) != rmask:
                        raise ValueError(
                            f"equivariant adj witness intersection mismatch at dim {q}, facet {fi_idx}, ridge {rm_idx}"
                        )
            elif "simplex_adj_witnesses" in fac:
                if popcount(fi_mask) != q:
                    raise ValueError(
                        f"simplex_adj_witnesses used on non-simplicial facet {fi_idx} (|V_F|={popcount(fi_mask)} != {q})"
                    )
                swits = fac["simplex_adj_witnesses"]
                needed = {fi_mask ^ (1 << idx) for idx in mask_to_indices(fi_mask)}
                covered = set()
                for sw in swits:
                    adj_j = sw["adj_facet_rep"]
                    adj_g = sw.get("adj_sym_id", -1)
                    if not isinstance(adj_j, int) or isinstance(adj_j, bool) or not (0 <= adj_j < r):
                        raise ValueError("simplex_adj_witnesses adj_facet_rep out of range")
                    perm = check_sym(adj_g)
                    img_mask = apply_perm_mask(perm, facet_masks[adj_j])
                    if img_mask == fi_mask:
                        raise ValueError("simplex_adj_witnesses maps facet to itself")
                    inter = fi_mask & img_mask
                    if inter in needed:
                        covered.add(inter)
                if covered != needed:
                    raise ValueError(
                        f"simplex_adj_witnesses incomplete at dim {q}, facet {fi_idx}: {len(covered)}/{len(needed)}"
                    )
            else:
                raise ValueError(
                    f"equivariant facet {fi_idx} at dim {q} missing both ridge_proof and simplex_adj_witnesses"
                )
    else:
        raise ValueError(f"Unknown proof_mode: {mode}")

    return facet_masks, nodes_checked


# ===========================================================================
# 5. Exact High-Precision Decimal Metrics (50+ digits, run ONLY after PASS)
# ===========================================================================

def compute_exact_decimal_metrics(n, det_G_frac, r2_frac, l1_frac):
    PI = Decimal("3.14159265358979323846264338327950288419716939937510582097494")
    if n % 2 == 0:
        m = n // 2
        Vn = (PI ** m) / Decimal(math.factorial(m))
    else:
        k = (n - 1) // 2
        dbl_fact = 1
        for i in range(1, n + 1, 2):
            dbl_fact *= i
        Vn = (PI ** k) * (Decimal(2) ** (k + 1)) / Decimal(dbl_fact)

    r2_dec = Decimal(r2_frac.numerator) / Decimal(r2_frac.denominator)
    detG_dec = Decimal(det_G_frac.numerator) / Decimal(det_G_frac.denominator)
    R_n = (r2_dec.sqrt()) ** n
    theta = Vn * R_n / detG_dec.sqrt()
    gamma2_frac = Fraction(4, 1) * r2_frac / l1_frac
    gamma = (Decimal(gamma2_frac.numerator) / Decimal(gamma2_frac.denominator)).sqrt()
    # Format to exactly 20 significant decimal digits (or 15 decimal places) cleanly
    theta_s = f"{theta:.15f}"
    gamma_s = f"{gamma:.15f}"
    return theta_s, gamma_s, gamma2_frac


# ===========================================================================
# 6. Top-Level Unified Polar-Orbit Certificate Verifier
# ===========================================================================

def verify_polar_cert(cert_path):
    t0 = time.perf_counter()
    with open(cert_path, "r") as f:
        cert = json.load(f)

    ctype = cert.get("certificate_type")
    if ctype not in ("delaunay_polar_orbit", "kfold_polar_orbit"):
        raise ValueError(f"Unsupported certificate_type: {ctype}")

    n = cert.get("dim")
    if not isinstance(n, int) or isinstance(n, bool) or n < 2:
        raise ValueError(f"Invalid dim: {n}")

    is_kfold = (ctype == "kfold_polar_orbit")
    k_fold = cert.get("k", 1) if is_kfold else 1
    if not isinstance(k_fold, int) or isinstance(k_fold, bool) or k_fold < 1:
        raise ValueError(f"Invalid k: {k_fold}")

    G_num = cert["G_num"]
    G_den = cert["G_den"]
    fp = ExactFinckePohst(G_num, G_den)
    M, D0 = fp.M, fp.D0

    orbits = cert.get("orbits") or cert.get("polytope_orbits") or cert.get("cell_orbits")
    if not isinstance(orbits, list) or len(orbits) == 0:
        raise ValueError("Missing or empty orbits list")
    num_orbits = len(orbits)

    verified_aut = {}

    def check_aut(U):
        if not isinstance(U, list) or len(U) != n or any(not isinstance(r, list) or len(r) != n for r in U):
            raise ValueError("witness_U wrong shape")
        key = tuple(tuple(row) for row in U)
        if key in verified_aut:
            return
        for row in U:
            for x in row:
                if not isinstance(x, int) or isinstance(x, bool):
                    raise ValueError("witness_U contains non-integer")
        if abs(bareiss_det_int(U)) != 1:
            raise ValueError("witness_U is not unimodular (|det U| != 1)")
        if mat_mul_int(mat_mul_int(mat_transpose(U), M), U) != M:
            raise ValueError("witness_U does NOT preserve Gram matrix (U^T G U != G)")
        verified_aut[key] = True

    orb_V = []
    orb_Vset = []
    orb_Sin = []
    orb_Seq = []
    orb_r2 = []
    orb_facet_masks = []
    total_proof_nodes = 0
    total_aut_P_checked = 0

    # Pass 1: Sphere / Order-k Sphere check + Aut(P) check + Polar Facet-Completeness check
    for oid, orb in enumerate(orbits):
        if orb.get("orbit_id", oid) != oid:
            raise ValueError(f"Orbit ID mismatch at index {oid}")

        if not is_kfold:
            verts_raw = orb["vertices_z"]
            V = [validate_int_vec(v, n, f"orbit {oid} vertex") for v in verts_raw]
            if len(set(V)) != len(V):
                raise ValueError(f"Orbit {oid} has duplicate vertices")
            c, r2 = exact_circumcenter_polytope(V, M, D0)
            interior, boundary = fp.enumerate_ellipsoid(c, r2, stop_on_strict_interior=True)
            if interior:
                raise ValueError(f"Orbit {oid} FAILED empty-sphere check: interior lattice point {interior[0]}")
            vset = set(V)
            bset = set(boundary)
            if vset != bset:
                raise ValueError(
                    f"Orbit {oid} vertex set != exact sphere boundary: |cert|={len(vset)}, |sphere|={len(bset)}"
                )
            s_in_exact = []
            s_eq_exact = sorted(V)
        else:
            s_in_raw = orb.get("S_in_z", [])
            s_eq_raw = orb["S_eq_z"]
            s_in_cert = [validate_int_vec(v, n, f"orbit {oid} S_in") for v in s_in_raw]
            s_eq_cert = [validate_int_vec(v, n, f"orbit {oid} S_eq") for v in s_eq_raw]
            c, r2 = exact_circumcenter_polytope(s_eq_cert, M, D0)
            interior, boundary = fp.enumerate_ellipsoid(c, r2, stop_on_strict_interior=False)
            s_in_exact = sorted(z for z, _ in interior)
            s_eq_exact = sorted(boundary)
            if len(s_in_exact) > k_fold - 1:
                raise ValueError(
                    f"Orbit {oid} VIOLATES order-k sphere: |S_in|={len(s_in_exact)} > k-1={k_fold-1}"
                )
            if len(s_in_exact) + len(s_eq_exact) < k_fold + 1:
                raise ValueError(
                    f"Orbit {oid} VIOLATES order-k sphere: |S_in|+|S_eq|={len(s_in_exact)+len(s_eq_exact)} < k+1"
                )
            if set(s_in_exact) != set(s_in_cert):
                raise ValueError(
                    f"Orbit {oid} S_in mismatch: cert={len(s_in_cert)}, exact={len(s_in_exact)}"
                )
            if set(s_eq_exact) != set(s_eq_cert):
                raise ValueError(
                    f"Orbit {oid} S_eq mismatch: cert={len(s_eq_cert)}, exact={len(s_eq_exact)}"
                )
            # Independently generate exact canonical lexicographically sorted scaled vertices k*b(S_in U A)
            need = k_fold - len(s_in_exact)
            base_sum = [sum(z[col] for z in s_in_exact) for col in range(n)]
            vset_gen = set()
            for comb in itertools.combinations(s_eq_exact, need):
                vset_gen.add(tuple(base_sum[col] + sum(z[col] for z in comb) for col in range(n)))
            V = sorted(vset_gen)
            vset = vset_gen
            if exact_affine_rank_int(V, n) != n:
                raise ValueError(f"Orbit {oid} order-k cell is not full-dimensional")

        # Verify explicit orbit-polytope symmetries aut_P (if provided)
        v_to_idx = {v: i for i, v in enumerate(V)}
        aut_perms = []
        s_in_set = set(s_in_exact)
        s_eq_set = set(s_eq_exact)
        for s_idx, sym in enumerate(orb.get("aut_P", [])):
            U = sym["U"]
            t = validate_int_vec(sym["t"], n, f"orbit {oid} aut_P[{s_idx}].t")
            check_aut(U)
            if is_kfold:
                # Must preserve S_in and S_eq setwise under z -> U z + t!
                img_in = {tuple(sum(U[r][col] * z[col] for col in range(n)) + t[r] for r in range(n)) for z in s_in_exact}
                img_eq = {tuple(sum(U[r][col] * z[col] for col in range(n)) + t[r] for r in range(n)) for z in s_eq_exact}
                if img_in != s_in_set or img_eq != s_eq_set:
                    raise ValueError(f"Orbit {oid} aut_P[{s_idx}] does not preserve (S_in, S_eq)")
            perm = [0] * len(V)
            seen_dst = set()
            t_scale = k_fold if is_kfold else 1
            for vi, v in enumerate(V):
                img_v = tuple(sum(U[r][col] * v[col] for col in range(n)) + t_scale * t[r] for r in range(n))
                dst = v_to_idx.get(img_v)
                if dst is None or dst in seen_dst:
                    raise ValueError(f"Orbit {oid} aut_P[{s_idx}] does not permute V bijectively")
                seen_dst.add(dst)
                perm[vi] = dst
            aut_perms.append(perm)
            total_aut_P_checked += 1

        # Exact Polar-Polytope Facet-Completeness proof (ZERO primal triangulation!)
        full_mask = (1 << len(V)) - 1
        memo = {}
        fmasks, pnodes = verify_face_node(
            V, full_mask, n, n, [full_mask], aut_perms, orb, memo, is_top_level=True
        )
        total_proof_nodes += pnodes

        orb_V.append(V)
        orb_Vset.append(vset)
        orb_Sin.append(s_in_exact)
        orb_Seq.append(s_eq_exact)
        orb_r2.append(r2)
        orb_facet_masks.append(fmasks)

    # Pass 2: Exact Facet-to-Facet Lattice Tiling Closure across ALL certified facet-orbit reps!
    adj = defaultdict(set)
    tot_facet_reps = 0
    for oid, orb in enumerate(orbits):
        V = orb_V[oid]
        vset = orb_Vset[oid]
        fmasks = orb_facet_masks[oid]
        s_in_cur = set(orb_Sin[oid])
        s_eq_cur = orb_Seq[oid]
        m_k = k_fold - len(s_in_cur)

        for fi_idx, (fac, fmask) in enumerate(zip(orb["facets"], fmasks)):
            a_int = validate_int_vec(fac["a_int"], n, f"orbit {oid} facet {fi_idx} a_int")
            b_int = fac["b_int"]
            nb_id = fac["neighbor_orbit"]
            if not isinstance(nb_id, int) or isinstance(nb_id, bool) or not (0 <= nb_id < num_orbits):
                raise ValueError(f"Orbit {oid} facet {fi_idx} invalid neighbor_orbit {nb_id}")
            U = fac["witness_U"]
            t = validate_int_vec(fac["witness_t"], n, f"orbit {oid} facet {fi_idx} witness_t")
            check_aut(U)

            f_vtups = {V[idx] for idx in mask_to_indices(fmask)}
            t_scale = k_fold if is_kfold else 1
            nb_img = {
                tuple(sum(U[r][col] * w[col] for col in range(n)) + t_scale * t[r] for r in range(n))
                for w in orb_V[nb_id]
            }
            if nb_img == vset:
                raise ValueError(f"Orbit {oid} facet {fi_idx}: neighbor image identical to self")
            if not f_vtups.issubset(nb_img):
                raise ValueError(f"Orbit {oid} facet {fi_idx}: facet vertices NOT contained in neighbor")

            outside = 0
            for w in nb_img:
                dot = sum(a_int[col] * w[col] for col in range(n))
                if w in f_vtups:
                    if dot != b_int:
                        raise ValueError(f"Orbit {oid} facet {fi_idx}: facet vertex off hyperplane")
                else:
                    if dot <= b_int:
                        raise ValueError(
                            f"Orbit {oid} facet {fi_idx}: neighbor vertex NOT strictly on opposite side (dot={dot} <= b={b_int})"
                        )
                    outside += 1
            if outside == 0:
                raise ValueError(f"Orbit {oid} facet {fi_idx}: neighbor has zero vertices outside facet")

            # Extra exact order-k face-split check: (S_in' U E_-') == (S_in U E_+) and E_0' == E_0!
            if is_kfold:
                projs_cur = sorted((sum(a_int[col] * z[col] for col in range(n)), z) for z in s_eq_cur)
                c0 = projs_cur[-m_k][0]
                e_plus = {z for p, z in projs_cur if p > c0}
                e_zero = {z for p, z in projs_cur if p == c0}
                s_in_nb = {
                    tuple(sum(U[r][col] * z[col] for col in range(n)) + t[r] for r in range(n))
                    for z in orb_Sin[nb_id]
                }
                s_eq_nb = {
                    tuple(sum(U[r][col] * z[col] for col in range(n)) + t[r] for r in range(n))
                    for z in orb_Seq[nb_id]
                }
                e_minus_nb = {z for z in s_eq_nb if sum(a_int[col] * z[col] for col in range(n)) < c0}
                e_zero_nb = {z for z in s_eq_nb if sum(a_int[col] * z[col] for col in range(n)) == c0}
                if e_zero_nb != e_zero:
                    raise ValueError(f"Orbit {oid} facet {fi_idx}: order-k E_0' != E_0")
                if (s_in_nb | e_minus_nb) != (s_in_cur | e_plus):
                    raise ValueError(f"Orbit {oid} facet {fi_idx}: order-k (S_in' U E_-') != (S_in U E_+)")

            adj[oid].add(nb_id)
            tot_facet_reps += 1

    # Pass 3: Orbit graph connectedness from orbit 0
    vis = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in vis:
                vis.add(v)
                stack.append(v)
    if len(vis) != num_orbits:
        raise ValueError(f"Orbit graph disconnected: reached {len(vis)}/{num_orbits} orbits from orbit 0")

    # Exact metrics (computed ONLY after 100% of proof checks succeed)
    max_r2 = max(orb_r2)
    l1_2, kissing, _ = fp.find_exact_shortest_vectors()
    theta_s, gamma_s, gamma2_frac = compute_exact_decimal_metrics(n, fp.det_G, max_r2, l1_2)
    elapsed = time.perf_counter() - t0

    return {
        "verifier": "verify_polar_py",
        "cert_file": os.path.basename(cert_path),
        "certificate_type": ctype,
        "status": "PASS",
        "dim": n,
        "k_fold": k_fold,
        "det_G_exact": f"{fp.det_G.numerator}/{fp.det_G.denominator}",
        "num_orbits": num_orbits,
        "total_facet_reps_verified": tot_facet_reps,
        "total_proof_nodes_verified": total_proof_nodes,
        "total_aut_P_verified": total_aut_P_checked,
        "distinct_automorphisms_verified": len(verified_aut),
        "R_cov2_exact": f"{max_r2.numerator}/{max_r2.denominator}",
        "lambda1_2_exact": f"{l1_2.numerator}/{l1_2.denominator}",
        "kissing": kissing,
        "gamma2_exact": f"{gamma2_frac.numerator}/{gamma2_frac.denominator}",
        "theta_str": theta_s,
        "gamma_str": gamma_s,
        "elapsed_sec": round(elapsed, 4),
    }


def main():
    if len(sys.argv) < 2:
        print("Usage: /usr/bin/python3 verify_polar_py.py <cert1.json> [cert2.json ...]")
        sys.exit(2)
    results = []
    all_ok = True
    for p in sys.argv[1:]:
        try:
            res = verify_polar_cert(p)
            results.append(res)
            print(
                f"[PY-POLAR] PASS {res['cert_file']} | d={res['dim']} k={res['k_fold']} | "
                f"orbs={res['num_orbits']} facets={res['total_facet_reps_verified']} nodes={res['total_proof_nodes_verified']} | "
                f"R2={res['R_cov2_exact']} l1_2={res['lambda1_2_exact']} kiss={res['kissing']} | "
                f"Theta={res['theta_str']} gamma={res['gamma_str']} | t={res['elapsed_sec']}s",
                flush=True,
            )
        except Exception as exc:
            all_ok = False
            results.append({"verifier": "verify_polar_py", "cert_file": os.path.basename(p), "status": "FAIL", "error": str(exc)})
            print(f"[PY-POLAR] FAIL {os.path.basename(p)}: {exc}", flush=True)
    print(json.dumps(results, indent=2))
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
