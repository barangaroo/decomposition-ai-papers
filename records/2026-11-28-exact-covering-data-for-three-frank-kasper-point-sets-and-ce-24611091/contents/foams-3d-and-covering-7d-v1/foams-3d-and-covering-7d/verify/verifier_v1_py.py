#!/usr/bin/env python3
"""
verifier_v1_py.py — Independent Clean-Room Zero-Inexact-Type Verifier V1 (Pure Python int/Fraction)
for Track A: X-25 (3D-6D Periodic Non-Lattice Foams vs Proved Optimal Lattices) &
F4 (Garber arXiv:2611.28562 §9 7D Covering Explosion & Exact L_7^c Certification).

STRICT EXACT-ARITHMETIC GUARANTEE:
  - Uses ONLY Python arbitrary-precision `int` and `fractions.Fraction`.
  - Contains ZERO approximate numeric types, casts, tolerances, `Decimal`, `math.sqrt`, or `numpy`.
  - Runs under `/usr/bin/python3` with zero third-party dependencies.

Verifies:
  1. Exact Lattice & Periodic Delaunay Orbit Facet-Closure Certificates (`certs/x25_*.json`,
     `certs/f4_L7c_Q7c_orbit_cert.json`):
     - Exact positive-definiteness (U^T D U with D_i > 0) and exact rational det(G).
     - Exact shift residue distinctness and strict non-latticehood (for periodic non-lattices).
     - Exact all-coset Fincke-Pohst shortest vector squared lambda_1^2(P) (using pure `math.isqrt`
       interval bounds — zero approximate square roots).
     - Exact all-coset maximal empty circumsphere proof + oriented (n-1)-simplex boundary
       cancellation + unimodular periodic/lattice isometry facet-flip closure proving R_cov^2(P).
     - Exact rational inequalities certifying gamma^2 and Theta^2 / pi^{2 floor(d/2)} for
       BCC (A_3^*), A15, Weaire-Phelan (x = 6/25 != 1/4), C15, 5D ADS T1, and 7D Q_7^c (L_7^c).
  2. Exact Secondary-Cone Optimality & Uniqueness of 7D Q_7^c (7D Garber Lemma 8.1):
     - Independently verifies all 2,520 deep-hole unimodular simplices of D(Q_7^c), constructs
       exact rank-1 rational PSD dual matrices N_L = w_orb * u_L u_L^T >= 0 (w_1 = 1/960,
       w_2 = 1/2880), proves B_L((2/15)Q_7^c) u_L = 0, C_L = 7, P_L = ((2/15)Q_7^c)^{-1} > 0,
       and certifies det(Q) <= 2^8 * 11^6 / 15^7 = 453519616 / 170859375 across SC(D(Q_7^c)).
  3. Exact 7D Garber Step-2 Unimodular Facet-Type Screen (`certs/f4_7d_step2_facet_screen_certs.json`):
     - Verifies all 191 rejected 7D unimodular facet types via exact rational SOS PSD matrices
       N_L^Q = (1/D^3) sum_r w_r u_r u_r^T (w_r in Z_{>0}), proving C_L > 0, P_L > 0, and
       (C_L / 7)^7 / det(P_L) < 453519616 / 170859375 in pure exact rationals.
  4. Exact >600-Simplex >=6-Facet-Type 7D Survival Witness (`certs/f4_7d_650simplex_6type_witness.json`,
     when present): verifies unimodularity, Definition 5.3 parity/manifold/frame axioms, >=6
     internal facet types, Q_witness > 0, R_{Q_witness}^2(L) <= 1 for all L, and
     det(Q_witness) > 453519616 / 170859375.
  5. Five Adversarial Tamper Checks (asserting mandatory rejection on corrupted certificates).
"""

import copy
import json
import math
import sys
from fractions import Fraction
from pathlib import Path


# ============================================================================
# 1. Pure Integer & Exact Rational Primitives (Zero Inexact Types)
# ============================================================================

def ceil_div(a: int, b: int) -> int:
    """Exact ceil(a / b) for integers a, b with b > 0."""
    if b <= 0:
        raise ValueError("b must be positive")
    return -((-a) // b)


def round_rat_nearest(q: Fraction) -> int:
    """Exact nearest integer to Fraction q (ties rounded up), pure integer division."""
    num = q.numerator
    den = q.denominator
    return (2 * num + den) // (2 * den)


def lcm_int(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    if a == 0 or b == 0:
        return 0
    return (a // math.gcd(a, b)) * b


def lcm_list_int(vals) -> int:
    res = 1
    for v in vals:
        if v != 0:
            res = lcm_int(res, v)
    return res


def det_int_bareiss(M) -> int:
    """Exact fraction-free Bareiss integer determinant."""
    n = len(M)
    if n == 0:
        return 1
    A = [[int(x) for x in row] for row in M]
    sign = 1
    prev_piv = 1
    for k in range(n):
        piv = None
        for i in range(k, n):
            if A[i][k] != 0:
                piv = i
                break
        if piv is None:
            return 0
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pk = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * pk - aik * A[k][j]) // prev_piv
            A[i][k] = 0
        prev_piv = pk
    return sign * A[n - 1][n - 1]


def solve_exact_rat(A, b):
    """Exact Gauss-Jordan linear solver over Fraction."""
    n = len(A)
    M = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(b[i])] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix in solve_exact_rat")
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= pv
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][n] for i in range(n)]


def inv_unimodular_int(T):
    """Exact integer inverse of unimodular matrix T (|det T| == 1)."""
    n = len(T)
    d = det_int_bareiss(T)
    if abs(d) != 1:
        raise ValueError(f"Matrix not unimodular: det={d}")
    M = [
        [Fraction(int(T[i][j])) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, 2 * n):
            M[col][j] /= pv
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for j in range(col, 2 * n):
                    M[r][j] -= fac * M[col][j]
    out = []
    for row in M:
        r_int = []
        for val in row[n:]:
            if val.denominator != 1:
                raise ValueError("Unimodular inverse entry not integer")
            r_int.append(val.numerator)
        out.append(r_int)
    return out


def utdu_exact_rat(G):
    """Exact symmetric U^T D U decomposition proving G > 0 and returning (U, D, det_G)."""
    n = len(G)
    for i in range(n):
        for j in range(n):
            if G[i][j] != G[j][i]:
                raise ValueError(f"Matrix not symmetric at ({i},{j})")
    A = [[Fraction(G[i][j]) for j in range(n)] for i in range(n)]
    U = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    det_G = Fraction(1)
    for i in range(n):
        di = A[i][i]
        if di <= 0:
            raise ValueError(f"Matrix not positive definite: D[{i}]={di} <= 0")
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


def lll_reduce_exact_rat(G):
    """100% pure-rational LLL basis preconditioning."""
    n = len(G)
    T = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    Gcur = [[Fraction(G[i][j]) for j in range(n)] for i in range(n)]

    def gso_rat(Gc):
        mu = [[Fraction(0)] * n for _ in range(n)]
        B = [Fraction(0)] * n
        for i in range(n):
            for j in range(i):
                s = Gc[i][j]
                for m in range(j):
                    s -= mu[i][m] * mu[j][m] * B[m]
                mu[i][j] = s / B[j]
            bn = Gc[i][i]
            for m in range(i):
                bn -= mu[i][m] * mu[i][m] * B[m]
            if bn <= 0:
                raise ValueError("Non-PD matrix during rational GSO")
            B[i] = bn
        return mu, B

    mu, B = gso_rat(Gcur)
    k = 1
    steps = 0
    lovasz = Fraction(3, 4)
    while k < n and steps < 500:
        steps += 1
        for j in range(k - 1, -1, -1):
            q = round_rat_nearest(mu[k][j])
            if q != 0:
                for r in range(n):
                    T[r][k] -= q * T[r][j]
                for m in range(n):
                    Gcur[k][m] -= q * Gcur[j][m]
                for m in range(n):
                    Gcur[m][k] -= q * Gcur[m][k if False else j]
                # Re-symmetrize exact Gcur = T^T G T
                GT = [[sum(G[a][m] * T[m][b] for m in range(n)) for b in range(n)] for a in range(n)]
                Gcur = [[sum(T[m][a] * GT[m][b] for m in range(n)) for b in range(n)] for a in range(n)]
                mu, B = gso_rat(Gcur)
        if B[k] >= (lovasz - mu[k][k - 1] * mu[k][k - 1]) * B[k - 1]:
            k += 1
        else:
            for r in range(n):
                T[r][k], T[r][k - 1] = T[r][k - 1], T[r][k]
            GT = [[sum(G[a][m] * T[m][b] for m in range(n)) for b in range(n)] for a in range(n)]
            Gcur = [[sum(T[m][a] * GT[m][b] for m in range(n)) for b in range(n)] for a in range(n)]
            mu, B = gso_rat(Gcur)
            k = max(k - 1, 1)

    T_inv = inv_unimodular_int(T)
    GT = [[sum(G[a][m] * T[m][b] for m in range(n)) for b in range(n)] for a in range(n)]
    G_red = [[sum(T[m][a] * GT[m][b] for m in range(n)) for b in range(n)] for a in range(n)]
    return T, T_inv, G_red


class ExactFinckePohstRat:
    """100% exact-rational Fincke-Pohst lattice ball / CVP / SVP enumerator."""

    def __init__(self, G):
        self.n = len(G)
        self.G = G
        _, _, self.det_G = utdu_exact_rat(G)
        self.T, self.T_inv, self.G_red = lll_reduce_exact_rat(G)
        self.U, self.D, det_red = utdu_exact_rat(self.G_red)
        if det_red != self.det_G:
            raise ValueError("Determinant mismatch after unimodular LLL")

    @staticmethod
    def _interval_bounds_exact(shift: Fraction, r_over_d: Fraction, strict: bool):
        """Exact integer range [lo, hi] for z in Z satisfying (z + shift)^2 <= (or <) r_over_d.
        Cleared-denominator identity:
          Let D = shift.den * r_over_d.den > 0,
              S = shift.num * r_over_d.den,
              K = r_over_d.num * r_over_d.den * (shift.den)^2.
          Then (z + shift)^2 <= r_over_d  <=>  (D*z + S)^2 <= K!
        Pure integer arithmetic, zero endpoint search loops!"""
        if r_over_d < 0:
            return 1, 0
        s_n, s_d = shift.numerator, shift.denominator
        r_n, r_d = r_over_d.numerator, r_over_d.denominator
        D_int = s_d * r_d
        S_int = s_n * r_d
        K_int = r_n * r_d * s_d * s_d
        if strict:
            if K_int <= 0:
                return 1, 0
            m = math.isqrt(K_int - 1)
        else:
            m = math.isqrt(K_int)
        lo = ceil_div(-m - S_int, D_int)
        hi = (m - S_int) // D_int
        return lo, hi

    def enumerate_shifted(self, target_orig, bound_sq: Fraction, strict: bool = False):
        n = self.n
        t_red = [sum(self.T_inv[i][j] * target_orig[j] for j in range(n)) for i in range(n)]
        U, D = self.U, self.D
        out = []
        y = [0] * n

        def dfs(k: int, rem: Fraction):
            shift = -t_red[k]
            rowU = U[k]
            for j in range(k + 1, n):
                ukj = rowU[j]
                if ukj != 0:
                    shift += ukj * (y[j] - t_red[j])
            lo, hi = self._interval_bounds_exact(shift, rem / D[k], strict)
            dk = D[k]
            if k == 0:
                for zk in range(lo, hi + 1):
                    val = zk + shift
                    d2 = bound_sq - rem + dk * val * val
                    if (d2 < bound_sq) if strict else (d2 <= bound_sq):
                        y[0] = zk
                        z_orig = tuple(sum(self.T[r][c] * y[c] for c in range(n)) for r in range(n))
                        out.append((z_orig, d2))
                return
            for zk in range(lo, hi + 1):
                val = zk + shift
                nrem = rem - dk * val * val
                if (nrem > 0) if strict else (nrem >= 0):
                    y[k] = zk
                    dfs(k - 1, nrem)

        dfs(n - 1, bound_sq)
        return out

    def shortest_vectors(self):
        bound = min(self.G_red[i][i] for i in range(self.n))
        pts = self.enumerate_shifted([Fraction(0)] * self.n, bound, strict=False)
        nz = [(z, d2) for z, d2 in pts if d2 > 0]
        if not nz:
            raise ValueError("No nonzero lattice vectors found")
        min_d2 = min(d2 for _, d2 in nz)
        return min_d2, [z for z, d2 in nz if d2 == min_d2]

    def closest_vector_dist_sq(self, target_orig):
        n = self.n
        t_red = [sum(self.T_inv[i][j] * target_orig[j] for j in range(n)) for i in range(n)]
        yb = [0] * n
        for k in range(n - 1, -1, -1):
            s = t_red[k]
            for j in range(k + 1, n):
                s -= self.U[k][j] * (yb[j] - t_red[j])
            yb[k] = round_rat_nearest(s)
        diff = [yb[k] - t_red[k] for k in range(n)]
        bound = Fraction(0)
        for k in range(n):
            v = diff[k] + sum(self.U[k][j] * diff[j] for j in range(k + 1, n))
            bound += self.D[k] * v * v
        pts = self.enumerate_shifted(target_orig, bound, strict=False)
        min_d2 = min(d2 for _, d2 in pts)
        return min_d2, [z for z, d2 in pts if d2 == min_d2]


# ============================================================================
# 2. Unified Exact Delaunay Orbit Certificate Verifier (Lattice & Periodic)
# ============================================================================

def perm_sign_sort(seq):
    arr = list(seq)
    n = len(arr)
    sign = 1
    for i in range(n):
        for j in range(i + 1, n):
            if arr[j] < arr[i]:
                arr[i], arr[j] = arr[j], arr[i]
                sign = -sign
    return arr, sign


def exact_simplex_circumcenter_y(G_int, G_den: int, M_s: int, simp_y):
    n = len(G_int)
    y0 = simp_y[0]
    A = []
    b = []
    for k in range(1, n + 1):
        uk = [simp_y[k][i] - y0[i] for i in range(n)]
        Guk = [sum(G_int[i][j] * uk[j] for j in range(n)) for i in range(n)]
        A.append([Fraction(2 * val) for val in Guk])
        b.append(Fraction(sum(uk[i] * Guk[i] for i in range(n))))
    c_u = solve_exact_rat(A, b)
    c_x = [(Fraction(y0[i]) + c_u[i]) / M_s for i in range(n)]
    quad = Fraction(0)
    for i in range(n):
        ci = c_u[i]
        if ci == 0:
            continue
        quad += ci * ci * G_int[i][i]
        for j in range(i + 1, n):
            cj = c_u[j]
            if cj != 0:
                quad += 2 * ci * cj * G_int[i][j]
    R2 = quad / Fraction(G_den * M_s * M_s)
    return c_x, R2


def exact_facet_hyperplane(facet_verts, opp_vert):
    n = len(opp_vert)
    u0 = facet_verts[0]
    M = [[Fraction(facet_verts[j][c] - u0[c]) for c in range(n)] for j in range(1, n)]
    piv_cols = []
    r = 0
    for col in range(n):
        if r >= n - 1:
            break
        piv = None
        for rr in range(r, n - 1):
            if M[rr][col] != 0:
                piv = rr
                break
        if piv is None:
            continue
        if piv != r:
            M[r], M[piv] = M[piv], M[r]
        pv = M[r][col]
        for j in range(col, n):
            M[r][j] /= pv
        for rr in range(n - 1):
            if rr != r and M[rr][col] != 0:
                fac = M[rr][col]
                for j in range(col, n):
                    M[rr][j] -= fac * M[r][j]
        piv_cols.append(col)
        r += 1
    if len(piv_cols) != n - 1:
        raise ValueError("Degenerate facet: rank < n - 1")
    free_col = [c for c in range(n) if c not in set(piv_cols)][0]
    vec_q = [Fraction(0)] * n
    vec_q[free_col] = Fraction(1)
    for i, pc in enumerate(piv_cols):
        vec_q[pc] = -M[i][free_col]
    cd = lcm_list_int([x.denominator for x in vec_q])
    a = [(x * cd).numerator for x in vec_q]
    g = 0
    for v in a:
        g = math.gcd(g, abs(v))
    if g > 1:
        a = [v // g for v in a]
    b = sum(a[c] * u0[c] for c in range(n))
    for j in range(1, n):
        if sum(a[c] * facet_verts[j][c] for c in range(n)) != b:
            raise ValueError("Facet normal not orthogonal to facet")
    opp_val = sum(a[c] * opp_vert[c] for c in range(n))
    if opp_val == b:
        raise ValueError("Degenerate simplex: opp vertex on facet hyperplane")
    if opp_val > b:
        a = [-v for v in a]
        b = -b
    return tuple(a), b


def exact_theta_sq_over_pi_pow(n: int, N: int, R2: Fraction, det_G: Fraction) -> Fraction:
    """Compute exact rational Theta(P)^2 / pi^{2 * floor(n/2)} in pure Fractions:
    Recall V_n = pi^{n/2} / Gamma(n/2 + 1):
      - Even n = 2k: V_{2k} = pi^k / k!  =>  V_{2k}^2 / pi^{2k} = 1 / (k!)^2,  R^{2n} = (R^2)^n.
      - Odd n = 2k+1: V_{2k+1} = 2 * (2*pi)^k / (2k+1)!!  =>  V_n^2 / pi^{2k} = 4 * 4^k / ((2k+1)!!)^2,  R^{2n} = (R^2)^n.
    Then Theta(P)^2 / pi^{2 floor(n/2)} = N^2 * (V_n^2 / pi^{2 floor(n/2)}) * (R^2)^n / det_G in Q_{>0}!"""
    if n % 2 == 0:
        k = n // 2
        fk = math.factorial(k)
        vn_sq_rat = Fraction(1, fk * fk)
    else:
        k = (n - 1) // 2
        df = 1
        for m in range(1, n + 1, 2):
            df *= m
        vn_sq_rat = Fraction(4 * (4 ** k), df * df)
    return Fraction(N * N) * vn_sq_rat * (R2 ** n) / det_G


def verify_orbit_certificate_exact(data: dict) -> dict:
    """Verify either a lattice (`symmetry_orbit_facet_closed`) or periodic non-lattice
    (`periodic_symmetry_orbit_facet_closed`) Delaunay orbit certificate in 100% exact Fraction arithmetic."""
    ctype = data.get("certificate_type", "")
    is_periodic = (ctype == "periodic_symmetry_orbit_facet_closed")
    if not is_periodic and ctype != "symmetry_orbit_facet_closed":
        raise ValueError(f"Unsupported certificate_type: {ctype}")

    G_den = int(data["G_den"])
    if G_den <= 0:
        raise ValueError("G_den must be positive")
    G_num = data["G_num"]
    n = len(G_num)
    if int(data.get("dim", n)) != n:
        raise ValueError("Dimension mismatch")
    G = [[Fraction(int(G_num[i][j]), G_den) for j in range(n)] for i in range(n)]
    G_int = [[int(G_num[i][j]) for j in range(n)] for i in range(n)]

    fp = ExactFinckePohstRat(G)
    det_G = fp.det_G

    if is_periodic:
        M_s = int(data["shifts_den"])
        if M_s <= 0:
            raise ValueError("shifts_den must be positive")
        raw_shifts = data["shifts_num"]
        N = len(raw_shifts)
        if N < 2:
            raise ValueError("Periodic non-lattice must have N >= 2 sites")
        shifts_y = []
        shift_residues = set()
        for s in raw_shifts:
            if len(s) != n or not all(isinstance(x, int) and not isinstance(x, bool) for x in s):
                raise ValueError("Invalid integer shift")
            st = tuple(int(x) for x in s)
            res = tuple(x % M_s for x in st)
            if res in shift_residues:
                raise ValueError("Duplicate shift mod Z^n")
            shift_residues.add(res)
            shifts_y.append(st)
        shifts_q = [[Fraction(x, M_s) for x in st] for st in shifts_y]

        # Strict non-lattice check: shift_residues NOT closed under subtraction mod M_s
        nonlat = False
        for r1 in shift_residues:
            for r2 in shift_residues:
                diff = tuple((r1[c] - r2[c]) % M_s for c in range(n))
                if diff not in shift_residues:
                    nonlat = True
                    break
            if nonlat:
                break
        if not nonlat:
            raise ValueError("Shifts form a subgroup mod Z^n (point set is a LATTICE, not non-lattice!)")
    else:
        M_s = 1
        N = 1
        shifts_y = [tuple([0] * n)]
        shift_residues = {tuple([0] * n)}
        shifts_q = [[Fraction(0)] * n]
        nonlat = False

    # Exact shortest vector squared lambda_1^2(P)
    lam_lat_2, lat_shorts = fp.shortest_vectors()
    lam1_2 = lam_lat_2
    for j in range(N):
        for k in range(j + 1, N):
            diff_q = [shifts_q[k][c] - shifts_q[j][c] for c in range(n)]
            d2_jk, _ = fp.closest_vector_dist_sq(diff_q)
            if d2_jk <= 0:
                raise ValueError("Zero inter-coset separation")
            if d2_jk < lam1_2:
                lam1_2 = d2_jk

    orbits = data.get("polytope_orbits")
    if not orbits:
        raise ValueError("Missing polytope_orbits")
    num_orbits = len(orbits)
    orbit_verts = []
    orbit_R2s = []
    orbit_facets = []

    v_field = "vertices_y" if is_periodic else "vertices_z"
    t_field = "triangulation_y" if is_periodic else "triangulation_z"
    w_field = "witness_w_y" if is_periodic else "witness_t"

    for oi, orb in enumerate(orbits):
        if orb.get("orbit_id", oi) != oi:
            raise ValueError(f"Orbit ID mismatch at {oi}")
        raw_v = orb.get(v_field)
        if not raw_v or len(raw_v) < n + 1:
            raise ValueError(f"Orbit {oi} has < n+1 vertices")
        verts = []
        for v in raw_v:
            if len(v) != n or not all(isinstance(x, int) and not isinstance(x, bool) for x in v):
                raise ValueError(f"Invalid vertex in orbit {oi}")
            vt = tuple(int(x) for x in v)
            if tuple(x % M_s for x in vt) not in shift_residues:
                raise ValueError(f"Vertex {vt} not in periodic set P")
            verts.append(vt)
        vset = frozenset(verts)
        if len(vset) != len(verts):
            raise ValueError(f"Duplicate vertices in orbit {oi}")

        triang = orb.get(t_field)
        if not triang:
            raise ValueError(f"Missing triangulation in orbit {oi}")
        first_s = [tuple(int(x) for x in v) for v in triang[0]]
        c_i, R2_i = exact_simplex_circumcenter_y(G_int, G_den, M_s, first_s)

        # Exact maximal empty-sphere check across ALL N sites!
        on_sphere = set()
        for j in range(N):
            target_j = [c_i[c] - shifts_q[j][c] for c in range(n)]
            pts_j = fp.enumerate_shifted(target_j, R2_i, strict=False)
            sj = shifts_y[j]
            for z_tup, d2 in pts_j:
                y_pt = tuple(M_s * z_tup[c] + sj[c] for c in range(n))
                if d2 < R2_i:
                    raise ValueError(f"Orbit {oi} empty-sphere violation at {y_pt}: {d2} < {R2_i}")
                on_sphere.add(y_pt)
        if on_sphere != vset:
            raise ValueError(f"Orbit {oi} circumsphere vertex mismatch")

        # Exact boundary completeness via oriented (n-1)-simplex cancellation
        seen_tri = set()
        facet_inc = {}
        used_verts = set()
        for raw_s in triang:
            if len(raw_s) != n + 1:
                raise ValueError(f"Simplex wrong vertex count in orbit {oi}")
            sv = []
            for v in raw_s:
                vt = tuple(int(x) for x in v)
                if vt not in vset:
                    raise ValueError(f"Simplex vertex not in orbit {oi}")
                sv.append(vt)
                used_verts.add(vt)
            v0 = sv[0]
            d_det = det_int_bareiss([[sv[j][r] - v0[r] for j in range(1, n + 1)] for r in range(n)])
            if d_det == 0:
                raise ValueError(f"Degenerate simplex in orbit {oi}")
            if d_det < 0:
                sv[0], sv[1] = sv[1], sv[0]
            sk = tuple(sorted(sv))
            if sk in seen_tri:
                raise ValueError(f"Duplicate simplex in orbit {oi}")
            seen_tri.add(sk)
            for j in range(n + 1):
                fv = [sv[m] for m in range(n + 1) if m != j]
                fs, psign = perm_sign_sort(fv)
                orient = (-1 if (j & 1) else 1) * psign
                facet_inc.setdefault(tuple(fs), []).append((orient, sv[j]))

        if used_verts != vset:
            raise ValueError(f"Triangulation omits vertices in orbit {oi}")

        discovered = {}
        for f_key, inc in facet_inc.items():
            if len(inc) == 2:
                if inc[0][0] + inc[1][0] != 0:
                    raise ValueError(f"Internal facet orientation mismatch in orbit {oi}")
                continue
            if len(inc) != 1:
                raise ValueError(f"Non-manifold facet incidence {len(inc)} in orbit {oi}")
            _, opp_v = inc[0]
            a, b = exact_facet_hyperplane(f_key, opp_v)
            on_hp = []
            for v in verts:
                val = sum(a[c] * v[c] for c in range(n))
                if val > b:
                    raise ValueError(f"Boundary simplex violates convexity in orbit {oi}")
                if val == b:
                    on_hp.append(v)
            F_set = frozenset(on_hp)
            if F_set in discovered and discovered[F_set] != (a, b):
                raise ValueError(f"Inconsistent hyperplane in orbit {oi}")
            discovered[F_set] = (a, b)

        if not discovered:
            raise ValueError(f"Empty boundary in orbit {oi}")

        orbit_verts.append(verts)
        orbit_R2s.append(R2_i)
        orbit_facets.append(discovered)

    # Exact unimodular periodic/lattice isometry facet-flip closure
    verified_iso = set()
    total_facets = 0
    for oi, orb in enumerate(orbits):
        verts = orbit_verts[oi]
        discovered = orbit_facets[oi]
        raw_f = orb.get("facets") or []
        sub_map = {frozenset(verts[idx] for idx in fo["facet_vertex_indices"]): fo for fo in raw_f}
        if any(F not in sub_map for F in discovered):
            raise ValueError(f"Missing facet witness in orbit {oi}")

        for F_set, (a, b) in discovered.items():
            fo = sub_map[F_set]
            nbr = int(fo["neighbor_orbit"])
            if nbr < 0 or nbr >= num_orbits:
                raise ValueError(f"Invalid neighbor_orbit {nbr}")
            U = tuple(tuple(int(x) for x in r) for r in fo["witness_U"])
            w = tuple(int(x) for x in fo[w_field])
            w_mod = tuple(x % M_s for x in w)
            if (U, w_mod) not in verified_iso:
                if abs(det_int_bareiss(U)) != 1:
                    raise ValueError("witness_U not unimodular")
                GU = [[sum(G_int[r][m] * U[m][c] for m in range(n)) for c in range(n)] for r in range(n)]
                for i in range(n):
                    for j in range(i, n):
                        if sum(U[r][i] * GU[r][j] for r in range(n)) != G_int[i][j]:
                            raise ValueError("witness_U does not preserve Gram matrix G")
                mapped = {
                    tuple((sum(U[i][c] * r[c] for c in range(n)) + w_mod[i]) % M_s for i in range(n))
                    for r in shift_residues
                }
                if mapped != shift_residues:
                    raise ValueError("Witness (U, w) does not preserve periodic set P")
                verified_iso.add((U, w_mod))

            on_hp = set()
            n_opp = 0
            for y in orbit_verts[nbr]:
                yp = tuple(sum(U[r][c] * y[c] for c in range(n)) + w[r] for r in range(n))
                val = sum(a[r] * yp[r] for r in range(n))
                if val < b:
                    raise ValueError(f"Neighbor not on opposite side of facet in orbit {oi}")
                elif val == b:
                    on_hp.add(yp)
                else:
                    n_opp += 1
            if on_hp != F_set or n_opp == 0:
                raise ValueError(f"Facet-flip vertex mismatch in orbit {oi}")
            total_facets += 1

    R_cov2 = max(orbit_R2s)
    gamma2 = Fraction(4) * R_cov2 / lam1_2
    theta_sq_pi = exact_theta_sq_over_pi_pow(n, N, R_cov2, det_G)
    return {
        "dim": n,
        "num_sites": N,
        "strictly_nonlattice": nonlat,
        "det_G": det_G,
        "R_cov2": R_cov2,
        "lambda1_2": lam1_2,
        "gamma2": gamma2,
        "theta_sq_over_pi_pow": theta_sq_pi,
        "kissing_lattice": len(lat_shorts),
        "num_orbits": num_orbits,
        "orbit_R2s": orbit_R2s,
        "total_facets": total_facets,
    }


# ============================================================================
# 3. F4 Exact Verifiers: Q_7^c Secondary-Cone Uniqueness & 191 Step-2 SOS Certs
# ============================================================================

def verify_Q7c_secondary_cone_optimality(q7c_data: dict) -> None:
    """Exact rational proof of 7D Garber Lemma 8.1: Q_7^c uniquely maximizes det(Q) (minimizes Theta)
    over all Q in the closure of SC(D(Q_7^c)) with R(Q) <= 1."""
    Q7c_int = [[int(x) for x in r] for r in q7c_data["G_num"]]
    dual = q7c_data["secondary_cone_exact_dual"]
    deep_orbs = dual["deep_orbits"]
    weights = [Fraction(do["weight_exact"]) for do in deep_orbs]
    if any(w <= 0 for w in weights):
        raise ValueError("Secondary-cone dual weights must be strictly positive")

    simps = dual["deep_simplices_all"]
    orb_idxs = dual["deep_simplex_orbit_idx"]
    if len(simps) != 2520 or len(orb_idxs) != 2520:
        raise ValueError(f"Expected 2520 deep-hole simplices, got {len(simps)}")

    # Verify pairwise distinctness modulo Z^7 translations!
    seen_trans = set()
    P_L = [[Fraction(0)] * 7 for _ in range(7)]
    C_L = Fraction(0)
    Q_sc = [[Fraction(2 * Q7c_int[i][j], 15) for j in range(7)] for i in range(7)]

    for S_raw, oidx in zip(simps, orb_idxs):
        verts = sorted(tuple(int(x) for x in r) for r in S_raw)
        v0 = verts[0]
        tkey = tuple(tuple(v[c] - v0[c] for c in range(7)) for v in verts)
        if tkey in seen_trans:
            raise ValueError("Duplicate translational simplex in deep_simplices_all")
        seen_trans.add(tkey)

        V = [[verts[k + 1][r] - v0[r] for k in range(7)] for r in range(7)]
        if abs(det_int_bareiss(V)) != 1:
            raise ValueError("Non-unimodular deep simplex in Q_7^c")

        # Compute exact circumcenter alpha in Q^7 wrt Q_7^c: 2 V^T Q_7^c V alpha = diag(V^T Q_7^c V)
        QV = [[sum(Q7c_int[r][m] * V[m][k] for m in range(7)) for k in range(7)] for r in range(7)]
        VQV = [[Fraction(sum(V[m][i] * QV[m][j] for m in range(7))) for j in range(7)] for i in range(7)]
        alpha = solve_exact_rat([[2 * VQV[i][j] for j in range(7)] for i in range(7)], [VQV[i][i] for i in range(7)])
        # Verify exact R^2(L) == 15/2 in Q_7^c (i.e. R^2 == 1 in Q_sc = (2/15) Q_7^c)
        r2_check = sum(alpha[i] * VQV[i][j] * alpha[j] for i in range(7) for j in range(7))
        if r2_check != Fraction(15, 2):
            raise ValueError(f"Deep simplex has R^2 = {r2_check} != 15/2")

        # Rank-1 PSD matrix N_L = w * u u^T where u = (1, -2 alpha_1, ..., -2 alpha_7)^T
        # Verify complementary slackness B_L(Q_sc) u == 0!
        w = weights[oidx]
        u = [Fraction(1)] + [-2 * a for a in alpha]
        d_sc = [Fraction(2, 15) * VQV[i][i] for i in range(7)]
        if Fraction(4) + sum(d_sc[i] * u[i + 1] for i in range(7)) != 0:
            raise ValueError("B_L(Q_sc) u != 0 at row 0")
        for i in range(7):
            row_val = d_sc[i] + sum(Fraction(2, 15) * VQV[i][j] * u[j + 1] for j in range(7))
            if row_val != 0:
                raise ValueError(f"B_L(Q_sc) u != 0 at row {i+1}")

        C_L += 4 * w  # since n_{00} = w * u_0^2 = w
        # -V (N' + 2 D) V^T = 4 w V (diag(alpha) - alpha alpha^T) V^T
        M_neg = [[4 * w * ((alpha[i] if i == j else Fraction(0)) - alpha[i] * alpha[j]) for j in range(7)] for i in range(7)]
        VM = [[sum(V[r][k] * M_neg[k][j] for k in range(7)) for j in range(7)] for r in range(7)]
        for r in range(7):
            for c in range(7):
                P_L[r][c] += sum(VM[r][k] * V[c][k] for k in range(7))

    if C_L != Fraction(7):
        raise ValueError(f"Expected C_L == 7, got {C_L}")
    _, _, det_P_L = utdu_exact_rat(P_L)
    # Check P_L * Q_sc == I_7 identically!
    for r in range(7):
        for c in range(7):
            val = sum(P_L[r][k] * Q_sc[k][c] for k in range(7))
            if val != (Fraction(1) if r == c else Fraction(0)):
                raise ValueError("P_L != Q_sc^{-1}")
    det_bound = ((C_L / Fraction(7)) ** 7) / det_P_L
    expected = Fraction(2 ** 8 * 11 ** 6, 15 ** 7)
    if det_bound != expected:
        raise ValueError(f"Secondary-cone bound {det_bound} != {expected}")


def make_7d_pair_V(x_type):
    """Exact integer column matrices [V_0, V_x] for 7D pair (sigma_0, sigma_x)."""
    d = 7
    V0 = [[1 if r == c else 0 for c in range(d)] for r in range(d)]
    Vx = [[0] * d for _ in range(d)]
    for j in range(1, d):
        Vx[0][j - 1] = -1
        Vx[j][j - 1] = 1
    for r in range(d):
        Vx[r][d - 1] = int(x_type[r]) - (1 if r == 0 else 0)
    return [V0, Vx]


def verify_garber_sos_rejection_cert(entry: dict, thresh_q: Fraction) -> Fraction:
    """Verify a single Garber DDRS SOS PSD dual upper-bound certificate in pure Fraction arithmetic."""
    d = 7
    x_type = entry["facet_type"]
    if len(x_type) != d or sum(x_type) != 2:
        raise ValueError(f"Invalid 7D unimodular facet type: {x_type}")
    V_pair = make_7d_pair_V(x_type)
    sos_list = entry["sos_N_list"]
    if len(sos_list) != 2:
        raise ValueError("Expected 2 SOS dual matrices for pair (sigma_0, sigma_x)")

    P_q = [[Fraction(0)] * d for _ in range(d)]
    C_q = Fraction(0)

    for V_int, sos in zip(V_pair, sos_list):
        den3 = int(sos["denom_cubed"])
        if den3 <= 0:
            raise ValueError("denom_cubed must be positive")
        weights = sos["weights"]
        vectors = sos["vectors"]
        if not weights or len(weights) != len(vectors):
            raise ValueError("Invalid SOS weights/vectors")
        N_int = [[0] * (d + 1) for _ in range(d + 1)]
        for w, u in zip(weights, vectors):
            if not isinstance(w, int) or w <= 0:
                raise ValueError(f"Non-positive SOS weight w={w} (PSD violation!)")
            if len(u) != d + 1 or not all(isinstance(val, int) for val in u):
                raise ValueError("Invalid SOS vector u")
            for r in range(d + 1):
                ur = w * u[r]
                for c in range(d + 1):
                    N_int[r][c] += ur * u[c]

        C_q += Fraction(4 * N_int[0][0], den3)
        M_in_int = [
            [N_int[i + 1][j + 1] + (2 * N_int[0][i + 1] if i == j else 0) for j in range(d)]
            for i in range(d)
        ]
        VM = [[sum(V_int[r][k] * M_in_int[k][j] for k in range(d)) for j in range(d)] for r in range(d)]
        for r in range(d):
            for c in range(d):
                val_int = sum(VM[r][k] * V_int[c][k] for k in range(d))
                P_q[r][c] -= Fraction(val_int, den3)

    if C_q <= 0:
        raise ValueError(f"Non-positive C_L = {C_q}")
    _, _, det_P = utdu_exact_rat(P_q)
    upper_bound = ((C_q / Fraction(d)) ** d) / det_P
    if upper_bound >= thresh_q:
        raise ValueError(f"Facet type {x_type} upper bound {upper_bound} >= threshold {thresh_q}!")
    return upper_bound


def verify_7d_step2_screen(screen_data: dict) -> int:
    thresh_q = Fraction(screen_data["det_Q7c_scaled_threshold_exact"])
    if thresh_q != Fraction(2 ** 8 * 11 ** 6, 15 ** 7):
        raise ValueError("Wrong 7D threshold in screen certificate")
    rej = screen_data["rejected_certificates_7d"]
    acc = screen_data["accepted_types_7d"]
    if len(rej) + len(acc) != 214 or len(rej) != 191 or len(acc) != 23:
        raise ValueError(f"Expected 214 = 191 rejected + 23 accepted, got {len(rej)} + {len(acc)}")
    for entry in rej:
        ub = verify_garber_sos_rejection_cert(entry, thresh_q)
        if ub != Fraction(entry["certified_upper_bound_exact"]):
            raise ValueError("Certified upper bound mismatch")
    return len(rej)


def load_exact_json(path: Path) -> dict:
    """Load JSON file after verifying zero non-integer numeric tokens appear outside quotes."""
    raw = path.read_text()
    in_str = False
    esc = False
    n = len(raw)
    i = 0
    while i < n:
        ch = raw[i]
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == "-" or ("0" <= ch <= "9"):
            j = i + 1
            while j < n and (raw[j] in ".eE+-" or ("0" <= raw[j] <= "9")):
                if raw[j] in ".eE":
                    raise ValueError(f"Inexact decimal token in {path.name} at offset {i}")
                j += 1
            i = j
            continue
        i += 1
    return json.loads(raw)


def verify_650simplex_witness_exact(wdata: dict, thresh_q: Fraction) -> dict:
    """Verify the 650-simplex, >=6-facet-type 7D survival witness from first principles:
      (i) 650 pairwise distinct Z^7 / central-inversion equivalence classes;
      (ii) Garber Def. 5.3 parity axiom (8 distinct mod-2 residues per simplex) + unimodularity;
      (iii) Garber Def. 5.3 manifoldness (<= 2 simplices sharing any 7-vertex facet);
      (iv) Garber Def. 5.3 / Lem. 5.1 inertia-frame norm (sum u_i)^2 + sum u_i^2 <= 64 across all frames & edges;
      (v) >= 6 distinct canonical sum(x_i) == 2 internal shared facet types computed directly from simplices_z;
      (vi) Q_witness > 0, det(Q_witness) > thresh_q, and R_{Q_witness}^2(S) <= 1 for all 650 simplices."""
    Qn = [[int(x) for x in r] for r in wdata["Q_witness_num"]]
    Qd = int(wdata["Q_witness_den"])
    if Qd <= 0:
        raise ValueError("Q_witness_den must be positive")
    Qw = [[Fraction(Qn[i][j], Qd) for j in range(7)] for i in range(7)]
    _, _, det_qw = utdu_exact_rat(Qw)
    if det_qw <= thresh_q:
        raise ValueError(f"det(Q_witness) = {det_qw} <= {thresh_q}")

    simps_w = wdata["simplices_z"]
    if len(simps_w) != 650:
        raise ValueError(f"Expected 650 simplices, got {len(simps_w)}")

    seen_inv = set()
    canon_edges = set()
    frame_invs = []
    facet_inc = {}

    for S in simps_w:
        if len(S) != 8:
            raise ValueError("Simplex must have 8 vertices")
        st = [tuple(int(x) for x in r) for r in S]
        if any(len(v) != 7 for v in st):
            raise ValueError("Simplex vertex dim != 7")

        # (ii) Parity check: 8 distinct mod-2 residues
        mod2_set = {tuple(x & 1 for x in v) for v in st}
        if len(mod2_set) != 8:
            raise ValueError("Simplex violates parity axiom (< 8 mod-2 residues)")

        # (i) Distinctness mod Z^7 + central inversion
        sp = sorted(st)
        sn = sorted(tuple(-x for x in v) for v in st)
        kp = tuple(tuple(v[c] - sp[0][c] for c in range(7)) for v in sp)
        kn = tuple(tuple(v[c] - sn[0][c] for c in range(7)) for v in sn)
        inv_key = kp if kp < kn else kn
        if inv_key in seen_inv:
            raise ValueError("Duplicate Z^7/inversion-equivalent simplex in witness")
        seen_inv.add(inv_key)

        for a in range(8):
            va = st[a]
            for b in range(a + 1, 8):
                vb = st[b]
                ep = tuple(vb[c] - va[c] for c in range(7))
                en = tuple(-x for x in ep)
                canon_edges.add(ep if ep < en else en)

        V_mat = [[st[k + 1][r] - st[0][r] for k in range(7)] for r in range(7)]
        frame_invs.append(inv_unimodular_int(V_mat))

        for drop in range(8):
            f_key = tuple(sorted(st[k] for k in range(8) if k != drop))
            facet_inc.setdefault(f_key, []).append(st[drop])

        _, r2_s = exact_simplex_circumcenter_y(Qn, Qd, 1, st)
        if r2_s > Fraction(1):
            raise ValueError(f"Witness simplex exceeds R^2 <= 1: {r2_s}")

    # (iv) Inertia-frame norm <= 64 across all 650 frames & all canonical edges
    edge_list = sorted(canon_edges)
    for Vinv in frame_invs:
        for e in edge_list:
            su = 0
            su2 = 0
            for r in range(7):
                ur = sum(Vinv[r][c] * e[c] for c in range(7))
                su += ur
                su2 += ur * ur
            if su * su + su2 > 64:
                raise ValueError("Witness violates inertia-frame norm <= 64")

    # (iii) Manifoldness (<= 2 simplices per facet) & (v) >= 6 canonical internal facet types
    shared_ftypes = set()
    n_shared = 0
    for f_key, opps in facet_inc.items():
        if len(opps) > 2:
            raise ValueError(f"Non-manifold facet with {len(opps)} incident simplices")
        if len(opps) == 2:
            n_shared += 1
            p1, p2 = opps[0], opps[1]
            E_mat = [[f_key[k][r] - p1[r] for k in range(7)] for r in range(7)]
            E_inv = inv_unimodular_int(E_mat)
            diff = [p2[c] - p1[c] for c in range(7)]
            x_vec = [sum(E_inv[r][c] * diff[c] for c in range(7)) for r in range(7)]
            if sum(x_vec) != 2:
                raise ValueError(f"Shared facet sum(x) = {sum(x_vec)} != 2")
            shared_ftypes.add(tuple(sorted(x_vec, reverse=True)))

    if len(shared_ftypes) < 6:
        raise ValueError(f"Expected >= 6 internal shared facet types, got {len(shared_ftypes)}")
    claimed_fts = {tuple(int(x) for x in ft) for ft in wdata["facet_types_present"]}
    if shared_ftypes != claimed_fts:
        raise ValueError("Computed internal shared facet types mismatch facet_types_present")

    return {
        "num_simplices": len(simps_w),
        "num_shared_facets": n_shared,
        "num_facet_types": len(shared_ftypes),
        "facet_types": sorted(shared_ftypes, reverse=True),
        "det_Q": det_qw,
    }

def expect_tamper_failure(label: str, fn) -> None:
    try:
        fn()
    except Exception as exc:
        print(f"  [TAMPER REJECTED OK] {label}: {exc}")
        return
    raise RuntimeError(f"ADVERSARIAL TAMPER NOT DETECTED: {label}!")


def run_tamper_suite(bcc_cert, a15_cert, q7c_cert, step2_cert, wit_cert) -> None:
    print("\n--- Running 7 Adversarial Tamper Checks (V1 Pure Python) ---")

    # Tamper 1a: Expand simplex circumsphere in A15 Orbit 0 so an existing point of P lies STRICTLY inside (d2 < R2_i)!
    t1a = copy.deepcopy(a15_cert)
    t1a["polytope_orbits"][0]["vertices_y"][0] = [4, 4, 4]
    t1a["polytope_orbits"][0]["triangulation_y"][0][0] = [4, 4, 4]
    expect_tamper_failure("Tamper 1a (Non-empty circumsphere: interior point d2 < R2_i)", lambda: verify_orbit_certificate_exact(t1a))

    # Tamper 1b: Omit an on-sphere cospherical vertex in A15 Orbit 0
    t1b = copy.deepcopy(a15_cert)
    t1b["polytope_orbits"][0]["vertices_y"].pop()
    expect_tamper_failure("Tamper 1b (Omitted on-sphere vertex)", lambda: verify_orbit_certificate_exact(t1b))

    # Tamper 2: Drop one simplex / facet from A15 (incomplete boundary homology)
    t2 = copy.deepcopy(a15_cert)
    for orb in t2["polytope_orbits"]:
        if len(orb["triangulation_y"]) >= 2:
            orb["triangulation_y"].pop()
            break
    else:
        t2["polytope_orbits"][0]["facets"].pop()
    expect_tamper_failure("Tamper 2 (Incomplete triangulation / missing boundary facet)", lambda: verify_orbit_certificate_exact(t2))

    # Tamper 3: Corrupt periodic isometry witness_w_y in A15 so P is not preserved
    t3 = copy.deepcopy(a15_cert)
    t3["polytope_orbits"][0]["facets"][0]["witness_w_y"][0] += 1
    expect_tamper_failure("Tamper 3 (Invalid periodic isometry witness shift)", lambda: verify_orbit_certificate_exact(t3))

    # Tamper 4: Disguise BCC lattice {0, (1/2,1/2,1/2)} as a strictly non-lattice periodic cert
    t4 = copy.deepcopy(a15_cert)
    t4["num_sites"] = 2
    t4["shifts_den"] = 2
    t4["shifts_num"] = [[0, 0, 0], [1, 1, 1]]
    expect_tamper_failure("Tamper 4 (Lattice subgroup disguised as non-lattice)", lambda: verify_orbit_certificate_exact(t4))

    # Tamper 5: Corrupt SOS weight to negative in 7D Garber Step-2 certificate
    t5 = copy.deepcopy(step2_cert["rejected_certificates_7d"][0])
    t5["sos_N_list"][0]["weights"][0] = -t5["sos_N_list"][0]["weights"][0]
    thresh_q = Fraction(2 ** 8 * 11 ** 6, 15 ** 7)
    expect_tamper_failure("Tamper 5 (Negative weight in Garber DDRS SOS dual matrix)", lambda: verify_garber_sos_rejection_cert(t5, thresh_q))

    # Tamper 6: Replace simplex 1 with central-inversion copy -simplex 0 in 650-simplex witness
    t6 = copy.deepcopy(wit_cert)
    t6["simplices_z"][1] = [[-x for x in v] for v in t6["simplices_z"][0]]
    expect_tamper_failure("Tamper 6 (Central-inversion duplicate simplex in 650-simplex witness)", lambda: verify_650simplex_witness_exact(t6, thresh_q))


# ============================================================================
# 5. Main Entry Point
# ============================================================================

def main():
    base_dir = Path(__file__).resolve().parent
    certs_dir = base_dir.parent / "data"
    print("======================================================================")
    print("VERIFIER V1 (Pure Python int/Fraction, Zero Inexact Types) — Track A (X-25 & F4)")
    print("======================================================================")

    # 1. BCC (A_3^*)
    bcc_data = load_exact_json(certs_dir / "x25_d3_BCC_A3star_orbit_cert.json")
    r_bcc = verify_orbit_certificate_exact(bcc_data)
    assert r_bcc["det_G"] == Fraction(1, 4)
    assert r_bcc["R_cov2"] == Fraction(5, 16)
    assert r_bcc["lambda1_2"] == Fraction(3, 4)
    assert r_bcc["gamma2"] == Fraction(5, 3)
    assert r_bcc["theta_sq_over_pi_pow"] == Fraction(125, 576)
    print(f"[PASS] 3D BCC (A_3^*): det={r_bcc['det_G']}, R^2={r_bcc['R_cov2']}, l1^2={r_bcc['lambda1_2']}, gamma^2={r_bcc['gamma2']}, Theta^2/pi^2={r_bcc['theta_sq_over_pi_pow']}")

    # 2. A15 (Pm-3n, 8 sites, x = 1/4)
    a15_data = load_exact_json(certs_dir / "x25_d3_A15_orbit_cert.json")
    r_a15 = verify_orbit_certificate_exact(a15_data)
    assert r_a15["strictly_nonlattice"] is True
    assert r_a15["det_G"] == Fraction(1, 1)
    assert r_a15["R_cov2"] == Fraction(25, 192)
    assert r_a15["lambda1_2"] == Fraction(1, 4)
    assert r_a15["gamma2"] == Fraction(25, 12)
    assert r_a15["theta_sq_over_pi_pow"] == Fraction(15625, 62208)
    assert r_a15["gamma2"] > r_bcc["gamma2"]
    assert r_a15["theta_sq_over_pi_pow"] > r_bcc["theta_sq_over_pi_pow"]
    print(f"[PASS] 3D A15 (Pm-3n, x=1/4): R^2={r_a15['R_cov2']}, l1^2={r_a15['lambda1_2']}, gamma^2={r_a15['gamma2']} > 5/3, Theta^2/pi^2={r_a15['theta_sq_over_pi_pow']} > 125/576")

    # 3. Weaire-Phelan deformed Pm-3n (x = 6/25 != 1/4, 8 sites)
    wp_data = load_exact_json(certs_dir / "x25_d3_WeairePhelan_x6_25_orbit_cert.json")
    r_wp = verify_orbit_certificate_exact(wp_data)
    assert r_wp["strictly_nonlattice"] is True
    assert r_wp["gamma2"] > r_a15["gamma2"] > r_bcc["gamma2"]
    assert r_wp["theta_sq_over_pi_pow"] > r_a15["theta_sq_over_pi_pow"] > r_bcc["theta_sq_over_pi_pow"]
    print(f"[PASS] 3D Weaire-Phelan (Pm-3n, x=6/25): R^2={r_wp['R_cov2']}, l1^2={r_wp['lambda1_2']}, gamma^2={r_wp['gamma2']} > 25/12, Theta^2/pi^2={r_wp['theta_sq_over_pi_pow']}")

    # 4. C15 Laves phase (Fd-3m, 6 sites in primitive FCC cell)
    c15_data = load_exact_json(certs_dir / "x25_d3_C15_orbit_cert.json")
    r_c15 = verify_orbit_certificate_exact(c15_data)
    assert r_c15["strictly_nonlattice"] is True
    assert r_c15["det_G"] == Fraction(1, 16)
    assert r_c15["R_cov2"] == Fraction(97, 1536)
    assert r_c15["lambda1_2"] == Fraction(1, 8)
    assert r_c15["gamma2"] == Fraction(97, 48)
    assert r_c15["theta_sq_over_pi_pow"] == Fraction(912673, 3538944)
    assert r_c15["gamma2"] > r_bcc["gamma2"]
    assert r_c15["theta_sq_over_pi_pow"] > r_bcc["theta_sq_over_pi_pow"]
    print(f"[PASS] 3D C15 (Fd-3m, 6/24 sites): R^2={r_c15['R_cov2']}, l1^2={r_c15['lambda1_2']}, gamma^2={r_c15['gamma2']} > 5/3, Theta^2/pi^2={r_c15['theta_sq_over_pi_pow']} > 125/576")

    # 5. 5D ADS T1 Non-Lattice Calibration (gamma_5^per = 9/sqrt(40) < Ho_5)
    ads5_data = load_exact_json(certs_dir / "x25_d5_ADS_T1_gamma_orbit_cert.json")
    r_ads5 = verify_orbit_certificate_exact(ads5_data)
    assert r_ads5["strictly_nonlattice"] is True
    assert r_ads5["gamma2"] == Fraction(81, 40)
    # Exact rational proof that 81/40 < 3/2 + sqrt(13)/6 <=> (81/40 - 3/2)^2 = (21/40)^2 < 13/36:
    diff_ho5 = r_ads5["gamma2"] - Fraction(3, 2)
    assert diff_ho5 > 0 and diff_ho5 * diff_ho5 < Fraction(13, 36)
    print(f"[PASS] 5D ADS T1 Calibration: R^2={r_ads5['R_cov2']}, l1^2={r_ads5['lambda1_2']}, gamma^2={r_ads5['gamma2']} < gamma_5(Ho_5)^2")

    # 5b. 6D ADS T1 Non-Lattice Calibrations (arXiv:2609.30513v2: beating L_6^c and L_6^pc)
    ads6_th_data = load_exact_json(certs_dir / "x25_d6_ADS_T1_theta_orbit_cert.json")
    r_ads6_th = verify_orbit_certificate_exact(ads6_th_data)
    assert r_ads6_th["strictly_nonlattice"] is True
    assert r_ads6_th["det_G"] == Fraction(137, 125)
    assert r_ads6_th["R_cov2"] == Fraction(603784921825009, 976562500000000)
    assert r_ads6_th["theta_sq_over_pi_pow"] < Fraction(57, 10000)
    print(f"[PASS] 6D ADS T1 Theta Calibration: R^2={r_ads6_th['R_cov2']}, Theta^2/pi^6={r_ads6_th['theta_sq_over_pi_pow']} < Theta_6(L_6^c)^2/pi^6")

    ads6_ga_data = load_exact_json(certs_dir / "x25_d6_ADS_T1_gamma_orbit_cert.json")
    r_ads6_ga = verify_orbit_certificate_exact(ads6_ga_data)
    assert r_ads6_ga["strictly_nonlattice"] is True
    lhs_l6pc = r_ads6_ga["gamma2"] + Fraction(224)
    assert lhs_l6pc * lhs_l6pc < Fraction(51072)
    print(f"[PASS] 6D ADS T1 Gamma Calibration: R^2={r_ads6_ga['R_cov2']}, l1^2={r_ads6_ga['lambda1_2']}, gamma^2={r_ads6_ga['gamma2']} < gamma_6(L_6^pc)^2")

    # 6. 7D L_7^c (Garber Q_7^c, eq. 1491) + Exact Secondary-Cone Optimality
    q7c_data = load_exact_json(certs_dir / "f4_L7c_Q7c_orbit_cert.json")
    r_q7c = verify_orbit_certificate_exact(q7c_data)
    assert r_q7c["det_G"] == Fraction(2 * (11 ** 6), 1)
    assert r_q7c["R_cov2"] == Fraction(15, 2)
    assert r_q7c["lambda1_2"] == Fraction(12, 1)
    assert r_q7c["kissing_lattice"] == 14
    assert r_q7c["gamma2"] == Fraction(5, 2)
    assert r_q7c["theta_sq_over_pi_pow"] == Fraction(759375, 86806489)
    verify_Q7c_secondary_cone_optimality(q7c_data)
    print(f"[PASS] 7D L_7^c (Q_7^c): det={r_q7c['det_G']}, R^2={r_q7c['R_cov2']}, l1^2={r_q7c['lambda1_2']}, gamma^2={r_q7c['gamma2']}, 2520-simplex SC optimality CERTIFIED")

    # 7. 7D Garber Step-2 Facet Screen (all 191 rejected types certified via exact SOS)
    step2_data = load_exact_json(certs_dir / "f4_7d_step2_facet_screen_certs.json")
    n_rej = verify_7d_step2_screen(step2_data)
    print(f"[PASS] 7D Garber Step-2 Screen: {n_rej}/214 unimodular facet types exact-SOS rejected (< 453519616/170859375), 23 surviving")

    # 8. Required 650-simplex >=6-facet-type 7D survival witness
    thresh_q = Fraction(2 ** 8 * 11 ** 6, 15 ** 7)
    wdata = load_exact_json(certs_dir / "f4_7d_650simplex_6type_witness.json")
    wr = verify_650simplex_witness_exact(wdata, thresh_q)
    print(f"[PASS] 7D 650-Simplex Witness ({wr['num_simplices']} distinct classes, {wr['num_shared_facets']} shared facets, {wr['num_facet_types']} facet types, parity/manifold/frame<=64 OK): det(Q_witness) = {wr['det_Q']} > {thresh_q}")

    # 9. Adversarial Tamper Checks
    run_tamper_suite(bcc_data, a15_data, q7c_data, step2_data, wdata)
    print("\n[V1 PASS] ALL TRACK A (X-25 & F4) CERTIFICATES + 7 ADVERSARIAL TAMPERS VERIFIED IN PURE EXACT ARITHMETIC!")


if __name__ == "__main__":
    main()
