#!/usr/bin/env python3
"""
CLEAN-ROOM ZERO-TRUST INDEPENDENT EXACT VERIFIER FOR LATTICE DELAUNAY CERTIFICATES.
Pure Python 3 standard library ONLY (fractions.Fraction + exact integer Bareiss-Cholesky
Fincke-Pohst + exact oriented simplicial boundary-chain homology proof).

ZERO code copied or imported from any other campaign or worker.
Supports:
  - Type A: Fundamental-domain Delaunay simplex list certificates
            (`certificate_hints.delaunay_simplices_z`)
  - Type B: Symmetry-orbit facet-closed Delaunay polytope certificates
            (`polytope_orbits` with `vertices_z`, `triangulation_z`, `facets`)
"""

import json
import math
import os
import sys
import time
from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction
from multiprocessing import Pool

getcontext().prec = 50


# ---------------------------------------------------------------------------
# 1. Exact Integer & Rational Linear Algebra (Bareiss, LDL^T, Gaussian Elim)
# ---------------------------------------------------------------------------

def gcd_list(vals):
    g = 0
    for v in vals:
        g = math.gcd(g, abs(v))
    return g


def lcm2(a, b):
    return abs(a * b) // math.gcd(a, b)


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
            for j in range(k + 1, n):
                num = A[i][j] * piv - A[i][k] * A[k][j]
                assert num % prev_pivot == 0, "Bareiss exact division failed"
                A[i][j] = num // prev_pivot
            A[i][k] = 0
        prev_pivot = piv
    return sign * A[n - 1][n - 1]


def exact_bareiss_ldl_int(M):
    """
    Exact Sylvester/Bareiss triangular factorization of symmetric PD integer matrix M:
      x^T M x = sum_{i=0}^{n-1} (1 / (Delta_i * Delta_{i+1})) * (sum_{j=i}^{n-1} R[i][j] x_j)^2
    where Delta_0 = 1, Delta_{i+1} = R[i][i] = leading principal minor of order i+1 > 0,
    and every R[i][j] is an exact integer.
    Returns (deltas, R, Q_lcm, mults).
    """
    n = len(M)
    for i in range(n):
        for j in range(n):
            if M[i][j] != M[j][i]:
                raise ValueError(f"Matrix not symmetric at ({i},{j})")

    A = [list(row) for row in M]
    deltas = [1]
    R = [[0] * n for _ in range(n)]
    for i in range(n):
        d_prev = deltas[i]
        d_cur = A[i][i]
        if d_cur <= 0:
            raise ValueError(f"Matrix not positive definite: leading minor {i+1} = {d_cur} <= 0")
        deltas.append(d_cur)
        for j in range(i, n):
            R[i][j] = A[i][j]
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                num = d_cur * A[r][c] - A[i][r] * A[i][c]
                if num % d_prev != 0:
                    raise RuntimeError("Sylvester-Bareiss exact division failed")
                A[r][c] = num // d_prev

    # Precompute common integer scaling Q_lcm so Q_lcm * (x^T M x) = sum_i mults[i] * (R[i] . x)^2
    denoms = [deltas[i] * deltas[i + 1] for i in range(n)]
    Q_lcm = 1
    for d in denoms:
        Q_lcm = lcm2(Q_lcm, d)
    mults = [Q_lcm // d for d in denoms]
    g = gcd_list([Q_lcm] + mults)
    Q_lcm //= g
    mults = [m // g for m in mults]

    # Self-check identity on basis vectors e_k and e_k + e_l
    for k in range(n):
        lhs = Q_lcm * M[k][k]
        rhs = sum(mults[i] * (R[i][k] ** 2) for i in range(k + 1))
        assert lhs == rhs, f"LDL identity check failed on e_{k}"
    for k in range(n):
        for l in range(k + 1, n):
            lhs = Q_lcm * (M[k][k] + 2 * M[k][l] + M[l][l])
            rhs = sum(mults[i] * ((R[i][k] + R[i][l]) ** 2) for i in range(l + 1))
            assert lhs == rhs, f"LDL identity check failed on e_{k}+e_{l}"

    return deltas, R, Q_lcm, mults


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
    # Solve T * X = I via Fraction and assert integer entries
    inv_cols = []
    for j in range(n):
        e = [1 if i == j else 0 for i in range(n)]
        col = solve_linear_fraction(T, e)
        int_col = []
        for x in col:
            if x.denominator != 1:
                raise RuntimeError("Inverse of unimodular matrix not integral")
            int_col.append(x.numerator)
        inv_cols.append(int_col)
    Tinv = [[inv_cols[j][i] for j in range(n)] for i in range(n)]
    # Verify T * Tinv == I
    for i in range(n):
        for j in range(n):
            s = sum(T[i][k] * Tinv[k][j] for k in range(n))
            assert s == (1 if i == j else 0)
    return Tinv


def mat_mul_int(A, B):
    m = len(A)
    k_len = len(B)
    n = len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(k_len)) for j in range(n)] for i in range(m)]


def mat_transpose(A):
    return [list(col) for col in zip(*A)]


def mat_vec_int(A, v):
    return [sum(row[j] * v[j] for j in range(len(v))) for row in A]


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


# ---------------------------------------------------------------------------
# 2. Unimodular LLL Preconditioning (float-guided, 100% exact unimodular check)
# ---------------------------------------------------------------------------

def lll_unimodular_transform(M, delta=0.99):
    """
    Compute a unimodular integer matrix T (|det T| == 1, verified EXACTLY)
    such that T^T M T is LLL-reduced, purely to accelerate exact Fincke-Pohst.
    Because |det T| == 1 is verified exactly, T Z^n == Z^n with zero approximation!
    """
    n = len(M)
    # Floating-point Gram-based LLL (no basis square root needed)
    G = [[float(M[i][j]) for j in range(n)] for i in range(n)]
    T = [[1 if i == j else 0 for j in range(n)] for i in range(n)]  # columns are new basis vectors

    def gso(Gcur):
        mu = [[0.0] * n for _ in range(n)]
        B = [0.0] * n
        for i in range(n):
            for j in range(i):
                s = Gcur[i][j]
                for k in range(j):
                    s -= mu[i][k] * mu[j][k] * B[k]
                mu[i][j] = s / B[j] if B[j] > 1e-30 else 0.0
            s = Gcur[i][i]
            for k in range(i):
                s -= (mu[i][k] ** 2) * B[k]
            B[i] = s
        return mu, B

    def update_col(k, j, q):
        # col_k <- col_k - q * col_j
        for r in range(n):
            T[r][k] -= q * T[r][j]
        # Update G = T^T M T incrementally in float
        Gkk = G[k][k] - 2.0 * q * G[k][j] + q * q * G[j][j]
        for r in range(n):
            if r != k:
                G[r][k] -= q * G[r][j]
                G[k][r] = G[r][k]
        G[k][k] = Gkk

    def swap_cols(k):
        for r in range(n):
            T[r][k], T[r][k - 1] = T[r][k - 1], T[r][k]
        G[k], G[k - 1] = G[k - 1], G[k]
        for r in range(n):
            G[r][k], G[r][k - 1] = G[r][k - 1], G[r][k]

    mu, B = gso(G)
    k = 1
    steps = 0
    while k < n and steps < 20000:
        steps += 1
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5:
                q = int(round(mu[k][j]))
                if q != 0:
                    update_col(k, j, q)
                    mu, B = gso(G)
        if B[k] < (delta - mu[k][k - 1] ** 2) * B[k - 1]:
            swap_cols(k)
            mu, B = gso(G)
            k = max(k - 1, 1)
        else:
            k += 1

    # Verify T is strictly unimodular (exact Bareiss det == +-1)
    if abs(bareiss_det_int(T)) != 1:
        T = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    Tinv = invert_unimodular_int(T)
    M_red = mat_mul_int(mat_mul_int(mat_transpose(T), M), T)
    return T, Tinv, M_red


# ---------------------------------------------------------------------------
# 3. 100% Exact Integer Bareiss-Cholesky Fincke-Pohst Ellipsoid Enumerator
# ---------------------------------------------------------------------------

class ExactFinckePohst:
    """
    Zero-float, zero-Fraction-in-inner-loop exact Fincke-Pohst enumerator
    for a positive-definite rational Gram matrix G = M / D0 (M integral, D0 > 0).
    Uses exact unimodular LLL preconditioning T (|det T| == 1 verified).
    """

    def __init__(self, M_int, D0_int):
        self.n = len(M_int)
        # Normalize (M_int, D0_int) by global gcd
        g = gcd_list([D0_int] + [M_int[i][j] for i in range(self.n) for j in range(self.n)])
        self.M = [[M_int[i][j] // g for j in range(self.n)] for i in range(self.n)]
        self.D0 = D0_int // g

        # Exact unimodular LLL preconditioning
        self.T, self.Tinv, self.M_red = lll_unimodular_transform(self.M)
        self.deltas, self.R, self.Q_lcm, self.mults = exact_bareiss_ldl_int(self.M_red)
        # Verify det(M_red) == det(M)
        self.det_M = self.deltas[self.n]
        assert self.det_M == bareiss_det_int(self.M), "det(M_red) != det(M)"
        self.det_G = Fraction(self.det_M, self.D0 ** self.n)

    def enumerate_ellipsoid(self, center_frac, r2_frac_G, stop_on_strict_interior=False):
        """
        Enumerate ALL z in Z^n such that (z - center)^T G (z - center) <= r2_frac_G.
        Returns (interior_list, boundary_list):
          - interior_list: list of (z_tuple, dist2_Fraction) with dist2 < r2_frac_G
          - boundary_list: list of z_tuple with dist2 == r2_frac_G
        If stop_on_strict_interior=True, aborts early if ANY strict interior point is found.
        """
        n = self.n
        # Transform center into LLL coordinates: c' = Tinv * c
        c_red = [sum(self.Tinv[i][j] * center_frac[j] for j in range(n)) for i in range(n)]
        L = 1
        for x in c_red:
            L = lcm2(L, x.denominator)
        p = [int(x * L) for x in c_red]

        # Threshold for M_red: (w - c')^T M_red (w - c') <= D0 * r2_frac_G
        r2_M = r2_frac_G * self.D0
        R_num = r2_M.numerator
        R_den = r2_M.denominator

        # Exact integer scale: E(w) = Q_lcm * L^2 * (w - c')^T M_red (w - c')
        # Condition: E(w) <= Q_lcm * L^2 * R_num / R_den  <=>  E(w) <= B_int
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
        y = [0] * n  # y[j] = L * w[j] - p[j]
        T = self.T
        M_red = self.M_red
        D0_L2 = self.D0 * L * L
        aborted = [False]

        def rec(i, rem):
            if aborted[0]:
                return
            # Compute offset = sum_{j=i+1}^{n-1} R[i][j] * y[j] - deltas[i+1] * p[i]
            row_i = R[i]
            off = -dp[i]
            for j in range(i + 1, n):
                off += row_i[j] * y[j]
            mi = mults[i]
            h = math.isqrt(rem // mi)
            st = steps[i]
            # Need -h <= st * w_i + off <= h
            # => (-off - h) / st <= w_i <= (-off + h) / st
            lo_num = -off - h
            hi_num = -off + h
            # Exact ceiling of lo_num / st for st > 0: -((-lo_num) // st)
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
                    # Convert back to original lattice coords z = T * w
                    z_orig = tuple(sum(T[r][c] * w[c] for c in range(n)) for r in range(n))
                    if e_rem == 0 and exact_boundary_possible:
                        boundary.append(z_orig)
                    else:
                        # Strict interior point! Recompute exact dist2 for diagnostic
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
        """
        Compute exact lambda_1^2 and exact kissing number (all nonzero z in Z^n achieving lambda_1^2)
        using complete Fincke-Pohst bounded by the shortest LLL basis vector.
        """
        n = self.n
        # Upper bound from shortest LLL basis vector (never trust claimed lambda_1!)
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
        # Double-check all returned vectors directly in original M
        for z in best_vecs:
            assert Fraction(quad_form_int(self.M, z), self.D0) == best_d2
        return best_d2, len(best_vecs), best_vecs


# ---------------------------------------------------------------------------
# 4. Exact Circumcenter, Normal, and Oriented Boundary-Chain Homology Check
# ---------------------------------------------------------------------------

def exact_circumcenter_simplex(verts, M_int, D0_int):
    """Given n+1 affinely independent integer vertices, compute exact (center, r2) in Fraction."""
    n = len(M_int)
    v0 = verts[0]
    q0 = quad_form_int(M_int, v0)
    A = []
    b = []
    for k in range(1, n + 1):
        vk = verts[k]
        diff = [vk[j] - v0[j] for j in range(n)]
        # (vk - v0)^T M c = (vk^T M vk - v0^T M v0) / 2
        row = [sum(diff[r] * M_int[r][c] for r in range(n)) for c in range(n)]
        A.append(row)
        b.append(Fraction(quad_form_int(M_int, vk) - q0, 2))
    c = solve_linear_fraction(A, b)
    # Exact r^2 = (v0 - c)^T G (v0 - c)
    dc = [Fraction(v0[j]) - c[j] for j in range(n)]
    r2_M = Fraction(0)
    for i in range(n):
        for j in range(n):
            if dc[i] != 0 and dc[j] != 0 and M_int[i][j] != 0:
                r2_M += dc[i] * M_int[i][j] * dc[j]
    r2 = r2_M / D0_int
    # Verify all vertices have exact same squared distance r2
    for vk in verts[1:]:
        dck = [Fraction(vk[j]) - c[j] for j in range(n)]
        rk_M = Fraction(0)
        for i in range(n):
            for j in range(n):
                if dck[i] != 0 and dck[j] != 0 and M_int[i][j] != 0:
                    rk_M += dck[i] * M_int[i][j] * dck[j]
        assert rk_M / D0_int == r2, "Circumcenter distance mismatch!"
    return c, r2


def exact_circumcenter_polytope(verts, M_int, D0_int):
    """Find an affine basis of verts and compute exact (center, r2), checking ALL verts lie on sphere."""
    n = len(M_int)
    v0 = verts[0]
    basis_idx = [0]
    # Build affine basis incrementally via rank check over Fraction
    rows = []
    piv_cols = []
    for idx in range(1, len(verts)):
        vec = [Fraction(verts[idx][j] - v0[j]) for j in range(n)]
        tmp = list(vec)
        for r, pc in zip(rows, piv_cols):
            if tmp[pc] != 0:
                f = tmp[pc]
                for j in range(n):
                    tmp[j] -= f * r[j]
        pc = -1
        for j in range(n):
            if tmp[j] != 0:
                pc = j
                break
        if pc != -1:
            pv = tmp[pc]
            rows.append([x / pv for x in tmp])
            piv_cols.append(pc)
            basis_idx.append(idx)
            if len(basis_idx) == n + 1:
                break
    if len(basis_idx) != n + 1:
        raise ValueError(f"Polytope vertices not full-dimensional: affine rank {len(basis_idx)-1} < {n}")
    c, r2 = exact_circumcenter_simplex([verts[i] for i in basis_idx], M_int, D0_int)
    # Check remaining vertices
    for idx, vk in enumerate(verts):
        if idx in basis_idx:
            continue
        dck = [Fraction(vk[j]) - c[j] for j in range(n)]
        rk_M = Fraction(0)
        for i in range(n):
            for j in range(n):
                if dck[i] != 0 and dck[j] != 0 and M_int[i][j] != 0:
                    rk_M += dck[i] * M_int[i][j] * dck[j]
        if rk_M / D0_int != r2:
            raise ValueError(f"Vertex {idx} does not lie on circumsphere")
    return c, r2


def primitive_outward_normal(facet_verts, orientation_sign):
    """
    Given n affinely independent integer vertices w_0, ..., w_{n-1} of an oriented (n-1)-simplex
    with orientation_sign in {+1, -1}, compute the unique primitive integer normal n_out
    perpendicular to {w_1 - w_0, ..., w_{n-1} - w_0} such that:
        orientation_sign * det([n_out, w_1 - w_0, ..., w_{n-1} - w_0]) > 0.
    Returns (tuple(n_out), b_out) where b_out = n_out . w_0.
    """
    n = len(facet_verts[0])
    w0 = facet_verts[0]
    E = [[facet_verts[k][j] - w0[j] for j in range(n)] for k in range(1, n)]  # (n-1) x n
    # Exact cofactor expansion along row 0:
    # det([x, E_1, ..., E_{n-1}]) = sum_{j=0}^{n-1} (-1)^j * x_j * det(E without col j)
    # Setting x_j = (-1)^j * det(E without col j) guarantees:
    #   x . E_k == 0 (repeated row), AND det([x, E]) = sum x_j^2 > 0!
    n_vec = []
    for j in range(n):
        sub = [[E[r][c] for c in range(n) if c != j] for r in range(n - 1)]
        cof = bareiss_det_int(sub)
        if j % 2 == 1:
            cof = -cof
        n_vec.append(cof)
    g = gcd_list(n_vec)
    if g == 0:
        raise ValueError("Degenerate (n-1)-facet with zero normal")
    n_vec = [x // g for x in n_vec]
    if orientation_sign < 0:
        n_vec = [-x for x in n_vec]
    # Double-check orientation sign
    # Note: sum(n_vec_unflipped[j]^2) > 0 => det([n_vec, E]) has sign == orientation_sign!
    b_val = sum(n_vec[j] * w0[j] for j in range(n))
    return tuple(n_vec), b_val


def permutation_parity(seq):
    """Return +1 if sorting seq requires an even number of inversions, -1 if odd."""
    inv = 0
    m = len(seq)
    for i in range(m):
        for j in range(i + 1, m):
            if seq[i] > seq[j]:
                inv += 1
    return -1 if (inv % 2) else 1


def verify_triangulation_homology(verts_list, tri_list, n):
    """
    EXACT ORIENTED BOUNDARY-CHAIN HOMOLOGY VERIFIER for a triangulation of convex polytope P = conv(verts_list).
    Proves:
      1. Every simplex in tri_list has vertices in verts_list and nonzero volume.
      2. The positively-oriented n-chain C = sum_k [Delta_k] has boundary dC with:
         - ALL internal (n-1)-simplices canceling identically to 0,
         - ALL surviving boundary (n-1)-simplices having exact multiplicity |coeff| == 1,
         - EVERY surviving boundary (n-1)-simplex lying on a genuine supporting facet hyperplane
           (n_out . v <= b_out for ALL v in verts_list, with strict < for at least one v).
    By homology degree theory on convex polytopes, this proves:
      - Simplices in tri_list have PAIRWISE DISJOINT INTERIORS and tile P completely with degree +1.
      - The set of supporting hyperplanes discovered in dC is the COMPLETE set of ALL facets of P!
    Returns (total_int_vol, facet_map) where facet_map maps (n_out, b_out) -> frozenset(vertex indices on facet).
    """
    v_to_idx = {tuple(v): i for i, v in enumerate(verts_list)}
    if len(v_to_idx) != len(verts_list):
        raise ValueError("Duplicate vertices in polytope vertex list")

    boundary = defaultdict(int)
    total_int_vol = 0
    for s_idx, simp in enumerate(tri_list):
        if len(simp) != n + 1:
            raise ValueError(f"Simplex {s_idx} has {len(simp)} != {n+1} vertices")
        idxs = []
        for v in simp:
            vt = tuple(v)
            if vt not in v_to_idx:
                raise ValueError(f"Simplex {s_idx} vertex {vt} not in polytope vertices")
            idxs.append(v_to_idx[vt])
        if len(set(idxs)) != n + 1:
            raise ValueError(f"Simplex {s_idx} has duplicate vertices")

        v0 = verts_list[idxs[0]]
        mat = [[verts_list[idxs[k]][j] - v0[j] for j in range(n)] for k in range(1, n + 1)]
        det = bareiss_det_int(mat)
        if det == 0:
            raise ValueError(f"Simplex {s_idx} is degenerate (det == 0)")
        if det < 0:
            idxs[0], idxs[1] = idxs[1], idxs[0]
            det = -det
        total_int_vol += det

        # Add oriented (n-1)-facets of positively oriented simplex idxs
        for omit in range(n + 1):
            f_seq = idxs[:omit] + idxs[omit + 1:]
            sgn = -1 if (omit % 2) else 1
            par = permutation_parity(f_seq)
            key = tuple(sorted(f_seq))
            boundary[key] += sgn * par

    facet_map = {}
    surviving = [(k, c) for k, c in boundary.items() if c != 0]
    if not surviving:
        raise ValueError("Boundary chain is empty (impossible for finite polytope)")

    for f_key, coeff in surviving:
        if abs(coeff) != 1:
            raise ValueError(
                f"Homology check FAILED: surviving boundary (n-1)-simplex {f_key} has multiplicity {coeff} (expected +-1)"
            )
        f_verts = [verts_list[i] for i in f_key]
        n_out, b_out = primitive_outward_normal(f_verts, coeff)
        # Verify supporting hyperplane: n_out . v <= b_out for ALL v in verts_list
        on_facet = []
        strict_below = 0
        for vi, v in enumerate(verts_list):
            dot = sum(n_out[j] * v[j] for j in range(n))
            if dot > b_out:
                raise ValueError(
                    f"Homology check FAILED: surviving facet {f_key} is NOT a supporting hyperplane "
                    f"(vertex {vi} has n.v = {dot} > b = {b_out}; missing simplex or invalid triangulation!)"
                )
            elif dot == b_out:
                on_facet.append(vi)
            else:
                strict_below += 1
        if strict_below == 0:
            raise ValueError("All vertices lie on facet hyperplane (polytope not full-dimensional)")
        facet_map[(n_out, b_out)] = frozenset(on_facet)

    return total_int_vol, facet_map


# ---------------------------------------------------------------------------
# 5. Exact High-Precision Metrics (Decimal, 50 digits)
# ---------------------------------------------------------------------------

def compute_high_prec_metrics(n, det_G_frac, r2_frac, l1_frac):
    """Compute exact 50-digit Decimal values of Theta_n and gamma_n."""
    # pi to 50 digits
    PI = Decimal("3.14159265358979323846264338327950288419716939937510")
    # V_n = pi^(n/2) / Gamma(n/2 + 1)
    if n % 2 == 0:
        m = n // 2
        Vn = (PI ** m) / Decimal(math.factorial(m))
    else:
        # Gamma(n/2 + 1) = (n!! / 2^((n+1)/2)) * sqrt(pi)
        # V_n = pi^((n-1)/2) * 2^((n+1)/2) / n!!
        k = (n - 1) // 2
        dbl_fact = 1
        for i in range(1, n + 1, 2):
            dbl_fact *= i
        Vn = (PI ** k) * (Decimal(2) ** (k + 1)) / Decimal(dbl_fact)

    r2_dec = Decimal(r2_frac.numerator) / Decimal(r2_frac.denominator)
    detG_dec = Decimal(det_G_frac.numerator) / Decimal(det_G_frac.denominator)
    l1_dec = Decimal(l1_frac.numerator) / Decimal(l1_frac.denominator)

    # Theta_n = V_n * (R^2)^(n/2) / sqrt(det_G)
    R_n = (r2_dec.sqrt()) ** n
    theta = Vn * R_n / detG_dec.sqrt()
    gamma2_frac = Fraction(4, 1) * r2_frac / l1_frac
    gamma = (Decimal(gamma2_frac.numerator) / Decimal(gamma2_frac.denominator)).sqrt()
    return float(theta), str(theta)[:20], float(gamma), str(gamma)[:20], gamma2_frac


# ---------------------------------------------------------------------------
# 6. Parallel Worker Helpers for Large Full-Simplex Certificates
# ---------------------------------------------------------------------------

_GLOBAL_FP = None


def _init_fp_worker(M_int, D0_int):
    global _GLOBAL_FP
    _GLOBAL_FP = ExactFinckePohst(M_int, D0_int)


def _check_sphere_batch(batch):
    """
    Verify a batch of (key, center_frac_tuples, r2_frac_tuple, simplex_list) spheres.
    Returns (checked_count, non_simplicial_count, max_r2_tuple, errors).
    """
    fp = _GLOBAL_FP
    n = fp.n
    errors = []
    non_simplicial = 0
    max_r2 = Fraction(0)

    for c_tups, r2_tup, simps_shifted in batch:
        c = [Fraction(num, den) for num, den in c_tups]
        r2 = Fraction(r2_tup[0], r2_tup[1])
        if r2 > max_r2:
            max_r2 = r2
        interior, boundary = fp.enumerate_ellipsoid(c, r2, stop_on_strict_interior=True)
        if interior:
            errors.append(f"Empty-sphere VIOLATION at center {c}: interior point {interior[0]}")
            return 0, 0, (0, 1), errors
        bset = set(boundary)
        for s in simps_shifted:
            for v in s:
                if tuple(v) not in bset:
                    errors.append(f"Vertex {v} not on boundary of sphere at {c}")
                    return 0, 0, (0, 1), errors
        if len(boundary) == n + 1:
            if len(simps_shifted) != 1:
                errors.append(f"Simplicial sphere has {len(simps_shifted)} != 1 simplices")
                return 0, 0, (0, 1), errors
        else:
            non_simplicial += 1
            # Prove simplices inside this non-simplicial Delaunay polytope have
            # pairwise disjoint interiors and tile conv(boundary) with degree 1!
            try:
                verify_triangulation_homology([list(v) for v in boundary], simps_shifted, n)
            except Exception as exc:
                errors.append(f"Non-simplicial polytope homology FAILED at {c}: {exc}")
                return 0, 0, (0, 1), errors

    return len(batch), non_simplicial, (max_r2.numerator, max_r2.denominator), errors


# ---------------------------------------------------------------------------
# 7. Type A Verifier (Full Fundamental-Domain Simplex Certificate)
# ---------------------------------------------------------------------------

def verify_full_simplex_cert(cert, n_workers=4):
    t0 = time.time()
    n = cert.get("dim") or cert.get("dimension")
    G_num = cert["G_num"]
    G_den = int(cert["G_den"])
    simps = cert["certificate_hints"]["delaunay_simplices_z"]

    fp = ExactFinckePohst(G_num, G_den)
    M, D0 = fp.M, fp.D0

    # 1. Check volume sum == n! and canonical translation uniqueness
    n_fact = math.factorial(n)
    vol_sum = 0
    canon_seen = set()
    # Group simplices by canonical circumcenter modulo Z^n
    # Shift each simplex so its circumcenter lies in [0, 1)^n
    spheres = defaultdict(list)
    sphere_r2 = {}

    for idx, s in enumerate(simps):
        if len(s) != n + 1:
            raise ValueError(f"Simplex {idx} wrong vertex count {len(s)}")
        v0 = s[0]
        mat = [[s[k][j] - v0[j] for j in range(n)] for k in range(1, n + 1)]
        det = abs(bareiss_det_int(mat))
        if det == 0:
            raise ValueError(f"Simplex {idx} degenerate")
        vol_sum += det

        pts = [tuple(p) for p in s]
        canon = min(tuple(sorted(tuple(p[k] - q[k] for k in range(n)) for p in pts)) for q in pts)
        if canon in canon_seen:
            raise ValueError(f"Duplicate translation orbit of simplex at index {idx}")
        canon_seen.add(canon)

        c, r2 = exact_circumcenter_simplex(s, M, D0)
        # Shift into [0, 1)^n: shift = floor(c)
        shift = [int(math.floor(x)) for x in c]
        c_mod = tuple(c[j] - shift[j] for j in range(n))
        s_shifted = [[p[j] - shift[j] for j in range(n)] for p in s]
        if c_mod in sphere_r2:
            if sphere_r2[c_mod] != r2:
                raise ValueError(f"Two simplices share center {c_mod} mod Z^n with DIFFERENT radii!")
        else:
            sphere_r2[c_mod] = r2
        spheres[c_mod].append(s_shifted)

    if vol_sum != n_fact:
        raise ValueError(f"Volume sum mismatch: sum|det| = {vol_sum} != {n}! = {n_fact}")

    # 2. Check empty-sphere and intra-polytope homology for ALL distinct spheres
    # Use central symmetry z -> -z to pair c_mod with (-c_mod) mod 1 ONLY for empty-sphere
    # (Wait: we STILL check intra-polytope homology for EVERY sphere separately; only Fincke-Pohst
    #  for empty-sphere is identical up to sign when both spheres have the same boundary up to -1!)
    # Actually, checking EVERY sphere directly via Fincke-Pohst in parallel (<= 4 procs) is even cleaner
    # and eliminates any reliance on symmetry pairing! Let's check EVERY distinct sphere directly!
    tasks = []
    for c_mod, simps_shifted in spheres.items():
        r2 = sphere_r2[c_mod]
        c_tups = [(x.numerator, x.denominator) for x in c_mod]
        tasks.append((c_tups, (r2.numerator, r2.denominator), simps_shifted))

    total_spheres = len(tasks)
    if n_workers > 1 and total_spheres > 100:
        chunk = max(1, (total_spheres + n_workers * 8 - 1) // (n_workers * 8))
        batches = [tasks[i:i + chunk] for i in range(0, total_spheres, chunk)]
        with Pool(processes=n_workers, initializer=_init_fp_worker, initargs=(G_num, G_den)) as pool:
            results = pool.map(_check_sphere_batch, batches)
    else:
        _init_fp_worker(G_num, G_den)
        results = [_check_sphere_batch(tasks)]

    checked = 0
    non_simp_total = 0
    max_r2 = Fraction(0)
    for cnt, ns_cnt, r2t, errs in results:
        if errs:
            raise ValueError("; ".join(errs))
        checked += cnt
        non_simp_total += ns_cnt
        r2 = Fraction(r2t[0], r2t[1])
        if r2 > max_r2:
            max_r2 = r2
    assert checked == total_spheres

    # 3. Exact shortest vector lambda_1 and kissing number
    l1_2, kissing, _ = fp.find_exact_shortest_vectors()
    theta_f, theta_s, gamma_f, gamma_s, gamma2_frac = compute_high_prec_metrics(
        n, fp.det_G, max_r2, l1_2
    )
    elapsed = time.time() - t0
    return {
        "cert_type": "full_fundamental_simplices",
        "dim": n,
        "status": "PASS",
        "det_G_exact": f"{fp.det_G.numerator}/{fp.det_G.denominator}",
        "num_simplices": len(simps),
        "sum_abs_det": vol_sum,
        "n_factorial": n_fact,
        "distinct_delaunay_polytopes": total_spheres,
        "non_simplicial_polytopes_homology_verified": non_simp_total,
        "R_cov2_exact": f"{max_r2.numerator}/{max_r2.denominator}",
        "R_cov2_float": float(max_r2),
        "lambda1_2_exact": f"{l1_2.numerator}/{l1_2.denominator}",
        "lambda1_2_float": float(l1_2),
        "kissing": kissing,
        "theta_float": theta_f,
        "theta_str": theta_s,
        "gamma2_exact": f"{gamma2_frac.numerator}/{gamma2_frac.denominator}",
        "gamma_float": gamma_f,
        "gamma_str": gamma_s,
        "elapsed_sec": round(elapsed, 3),
    }


# ---------------------------------------------------------------------------
# 8. Type B Verifier (Symmetry-Orbit Facet-Closed Certificate)
# ---------------------------------------------------------------------------

def verify_orbit_cert(cert):
    t0 = time.time()
    n = int(cert["dim"])
    G_num = cert["G_num"]
    G_den = int(cert["G_den"])
    orbits = cert["polytope_orbits"]
    num_orbits = len(orbits)
    if num_orbits == 0:
        raise ValueError("Empty polytope_orbits")

    fp = ExactFinckePohst(G_num, G_den)
    M, D0 = fp.M, fp.D0

    # Cache verified automorphisms U -> True so we don't re-verify identical U matrices thousands of times
    verified_aut = {}

    def check_aut(U):
        key = tuple(tuple(row) for row in U)
        if key in verified_aut:
            return
        if len(U) != n or any(len(row) != n for row in U):
            raise ValueError("witness_U wrong dimensions")
        for row in U:
            for x in row:
                if not isinstance(x, int):
                    raise ValueError("witness_U contains non-integer")
        det = bareiss_det_int(U)
        if abs(det) != 1:
            raise ValueError(f"witness_U not unimodular: det = {det}")
        # Exact U^T M U == M
        UtMU = mat_mul_int(mat_mul_int(mat_transpose(U), M), U)
        if UtMU != M:
            raise ValueError("witness_U does NOT preserve Gram matrix (U^T G U != G)!")
        verified_aut[key] = True

    orbit_verts = []
    orbit_verts_set = []
    orbit_centers = []
    orbit_r2 = []
    orbit_facet_maps = []
    total_tri = 0

    # Pass 1: Verify every orbit representative is a genuine full-dim empty-sphere Delaunay polytope
    # AND its triangulation proves exact facet completeness via oriented boundary-chain homology!
    for oid, orb in enumerate(orbits):
        if orb.get("orbit_id", oid) != oid:
            raise ValueError(f"Orbit ID mismatch at index {oid}: got {orb.get('orbit_id')}")
        verts = orb["vertices_z"]
        tri = orb["triangulation_z"]
        total_tri += len(tri)

        # 1a. Exact circumcenter & circumradius
        c, r2 = exact_circumcenter_polytope(verts, M, D0)

        # 1b. Complete exact Fincke-Pohst empty-sphere check
        interior, boundary = fp.enumerate_ellipsoid(c, r2, stop_on_strict_interior=True)
        if interior:
            raise ValueError(f"Orbit {oid} FAILED empty-sphere check: interior lattice point {interior[0]}")
        vset = set(tuple(v) for v in verts)
        bset = set(boundary)
        if vset != bset:
            raise ValueError(
                f"Orbit {oid} vertex set != exact sphere lattice points: "
                f"|cert|={len(vset)}, |sphere|={len(bset)}, missing={len(bset - vset)}, extra={len(vset - bset)}"
            )

        # 1c. Exact oriented boundary-chain homology check => proves ALL facets of P_oid!
        _, facet_map = verify_triangulation_homology(verts, tri, n)

        orbit_verts.append(verts)
        orbit_verts_set.append(vset)
        orbit_centers.append(c)
        orbit_r2.append(r2)
        orbit_facet_maps.append(facet_map)

    # Pass 2: Verify EVERY true facet discovered by homology is present in orb["facets"]
    # and transitions across its supporting hyperplane to a STRICTLY OPPOSITE-SIDE
    # (Aut(G) x| Z^n)-image of a certified orbit representative!
    total_facets_verified = 0
    adj = defaultdict(set)

    for oid, orb in enumerate(orbits):
        verts = orbit_verts[oid]
        vset = orbit_verts_set[oid]
        true_facets = orbit_facet_maps[oid]  # (n_out, b_out) -> frozenset(idx)
        # Map frozenset(idx) -> (n_out, b_out)
        idxset_to_plane = {f_idxs: plane for plane, f_idxs in true_facets.items()}
        assert len(idxset_to_plane) == len(true_facets), "Two distinct facet planes share identical vertex sets"

        cert_facets = orb["facets"]
        covered_facets = set()

        for f_idx_in_list, fac in enumerate(cert_facets):
            f_idxs = frozenset(fac["facet_vertex_indices"])
            if f_idxs not in idxset_to_plane:
                raise ValueError(
                    f"Orbit {oid} facet #{f_idx_in_list} vertex set {sorted(f_idxs)} is NOT a true facet of P_{oid}"
                )
            if f_idxs in covered_facets:
                raise ValueError(f"Orbit {oid} lists duplicate facet {sorted(f_idxs)}")
            covered_facets.add(f_idxs)

            n_out, b_out = idxset_to_plane[f_idxs]
            nb_id = int(fac["neighbor_orbit"])
            if not (0 <= nb_id < num_orbits):
                raise ValueError(f"Orbit {oid} facet #{f_idx_in_list} invalid neighbor_orbit {nb_id}")
            U = fac["witness_U"]
            t = fac["witness_t"]
            if len(t) != n or any(not isinstance(x, int) for x in t):
                raise ValueError(f"Orbit {oid} facet #{f_idx_in_list} invalid witness_t")
            check_aut(U)

            # Map neighbor orbit vertices under affine isometry v -> U v + t
            nb_verts_img = set()
            for w in orbit_verts[nb_id]:
                img = tuple(sum(U[r][c] * w[c] for c in range(n)) + t[r] for r in range(n))
                nb_verts_img.add(img)

            # Verify facet vertices are contained in neighbor polytope
            f_vert_tuples = {tuple(verts[i]) for i in f_idxs}
            if not f_vert_tuples.issubset(nb_verts_img):
                raise ValueError(f"Orbit {oid} facet #{f_idx_in_list}: facet vertices NOT subset of neighbor image")
            if nb_verts_img == vset:
                raise ValueError(f"Orbit {oid} facet #{f_idx_in_list}: neighbor equals self!")

            # STRICT OPPOSITE-SIDE CHECK: every vertex of neighbor NOT on facet MUST satisfy n_out . w > b_out!
            outside_count = 0
            for w in nb_verts_img:
                dot = sum(n_out[j] * w[j] for j in range(n))
                if w in f_vert_tuples:
                    if dot != b_out:
                        raise ValueError("Internal inconsistency: facet vertex not on plane")
                else:
                    if dot <= b_out:
                        raise ValueError(
                            f"Orbit {oid} facet #{f_idx_in_list}: neighbor vertex {w} is NOT strictly "
                            f"on opposite side of facet (n_out.w = {dot} <= b_out = {b_out})!"
                        )
                    outside_count += 1
            if outside_count == 0:
                raise ValueError(f"Orbit {oid} facet #{f_idx_in_list}: neighbor has no vertices outside facet")

            adj[oid].add(nb_id)
            total_facets_verified += 1

        if covered_facets != set(idxset_to_plane.keys()):
            missing = len(idxset_to_plane) - len(covered_facets)
            raise ValueError(f"Orbit {oid} MISSING {missing} true facets (incomplete facet closure!)")

    # Pass 3: Check orbit graph reachability (from orbit 0)
    # Wait: even if a certificate contains extra valid orbits, reachability from orbit 0
    # proves orbit 0's connected component is closed and tiles R^n! Let's record reachable count.
    visited = {0}
    queue = [0]
    while queue:
        u = queue.pop()
        for v in adj[u]:
            if v not in visited:
                visited.add(v)
                queue.append(v)
    if len(visited) != num_orbits:
        raise ValueError(
            f"Orbit graph disconnected: {len(visited)} of {num_orbits} orbits reachable from orbit 0"
        )

    max_r2 = max(orbit_r2)
    l1_2, kissing, _ = fp.find_exact_shortest_vectors()
    theta_f, theta_s, gamma_f, gamma_s, gamma2_frac = compute_high_prec_metrics(
        n, fp.det_G, max_r2, l1_2
    )
    elapsed = time.time() - t0
    return {
        "cert_type": "symmetry_orbit_facet_closed",
        "dim": n,
        "status": "PASS",
        "det_G_exact": f"{fp.det_G.numerator}/{fp.det_G.denominator}",
        "num_orbits": num_orbits,
        "reachable_orbits": len(visited),
        "total_triangulation_simplices": total_tri,
        "total_facets_verified": total_facets_verified,
        "distinct_automorphisms_verified": len(verified_aut),
        "R_cov2_exact": f"{max_r2.numerator}/{max_r2.denominator}",
        "R_cov2_float": float(max_r2),
        "lambda1_2_exact": f"{l1_2.numerator}/{l1_2.denominator}",
        "lambda1_2_float": float(l1_2),
        "kissing": kissing,
        "theta_float": theta_f,
        "theta_str": theta_s,
        "gamma2_exact": f"{gamma2_frac.numerator}/{gamma2_frac.denominator}",
        "gamma_float": gamma_f,
        "gamma_str": gamma_s,
        "elapsed_sec": round(elapsed, 3),
    }


def verify_certificate_file(path, n_workers=4):
    with open(path, "r") as f:
        cert = json.load(f)
    if "polytope_orbits" in cert:
        res = verify_orbit_cert(cert)
    elif "certificate_hints" in cert and "delaunay_simplices_z" in cert["certificate_hints"]:
        res = verify_full_simplex_cert(cert, n_workers=n_workers)
    else:
        raise ValueError(f"Unrecognized certificate schema in {path}")
    res["cert_file"] = os.path.basename(path)
    res["cert_path"] = os.path.abspath(path)

    # Cross-check against claimed/reported metrics if present
    claimed = cert.get("claimed_metrics") or cert.get("reported") or {}
    mismatches = []
    if "det_G_exact" in claimed:
        if Fraction(claimed["det_G_exact"]) != Fraction(res["det_G_exact"]):
            mismatches.append(f"det_G: claimed {claimed['det_G_exact']} != exact {res['det_G_exact']}")
    if "R_cov2_exact" in claimed:
        if Fraction(claimed["R_cov2_exact"]) != Fraction(res["R_cov2_exact"]):
            mismatches.append(f"R_cov2: claimed {claimed['R_cov2_exact']} != exact {res['R_cov2_exact']}")
    if "lambda1_2_exact" in claimed:
        if Fraction(claimed["lambda1_2_exact"]) != Fraction(res["lambda1_2_exact"]):
            mismatches.append(f"lambda1_2: claimed {claimed['lambda1_2_exact']} != exact {res['lambda1_2_exact']}")
    if "gamma2_exact" in claimed:
        if Fraction(claimed["gamma2_exact"]) != Fraction(res["gamma2_exact"]):
            mismatches.append(f"gamma2: claimed {claimed['gamma2_exact']} != exact {res['gamma2_exact']}")
    if "theta" in claimed and abs(float(claimed["theta"]) - res["theta_float"]) > 1e-6:
        mismatches.append(f"theta: claimed {claimed['theta']} != exact {res['theta_float']}")
    if "gamma" in claimed and abs(float(claimed["gamma"]) - res["gamma_float"]) > 1e-6:
        mismatches.append(f"gamma: claimed {claimed['gamma']} != exact {res['gamma_float']}")
    if "kissing" in claimed and int(claimed["kissing"]) != res["kissing"]:
        mismatches.append(f"kissing: claimed {claimed['kissing']} != exact {res['kissing']}")
    res["claimed_mismatches"] = mismatches
    if mismatches:
        res["status"] = "FAIL_CLAIMED_MISMATCH"
    return res


def main():
    if len(sys.argv) < 2:
        print("Usage: /usr/bin/python3 indep_verify_exact.py [--workers N] <cert1.json> [cert2.json ...]")
        sys.exit(2)
    args = sys.argv[1:]
    n_workers = 4
    paths = []
    i = 0
    while i < len(args):
        if args[i] == "--workers":
            n_workers = int(args[i + 1])
            i += 2
        else:
            paths.append(args[i])
            i += 1

    all_ok = True
    results = []
    for p in paths:
        print(f"[INDEP-VERIFY] Checking {os.path.basename(p)} ...", flush=True)
        try:
            r = verify_certificate_file(p, n_workers=n_workers)
            results.append(r)
            ok = (r["status"] == "PASS")
            if not ok:
                all_ok = False
            print(
                f"  => {r['status']} | dim={r['dim']} | type={r['cert_type']} | "
                f"Theta={r['theta_str']} | gamma={r['gamma_str']} | "
                f"R2={r['R_cov2_exact']} | l1_2={r['lambda1_2_exact']} | kiss={r['kissing']} | "
                f"t={r['elapsed_sec']}s",
                flush=True,
            )
            if r["claimed_mismatches"]:
                print(f"  !! MISMATCHES: {r['claimed_mismatches']}", flush=True)
        except Exception as exc:
            all_ok = False
            print(f"  => FAIL_EXCEPTION: {exc}", flush=True)
            results.append({"cert_file": os.path.basename(p), "status": "FAIL", "error": str(exc)})

    print(json.dumps(results, indent=2))
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
