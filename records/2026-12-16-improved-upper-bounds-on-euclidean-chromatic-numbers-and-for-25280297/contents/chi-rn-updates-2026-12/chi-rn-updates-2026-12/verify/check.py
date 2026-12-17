#!/usr/bin/env python3
"""Independent exact rational verifier (Verifier 1: Python 3 standard library only).

Verifies all four chromatic number upper bounds from exact rational certificates
with zero floating-point arithmetic and zero third-party packages:
  1. chi(R^9,  [1, 2])   <= 327,680   =  5 * 16^4  (Lemma C on sheared E8 + Z)
  2. chi(R^12)           <= 367,416   = 56 *  3^8  (5-vertex Simplex Deep-Hole Bound on E8 + A4*)
  3. chi(R^10, [1, 3/2]) <= 331,776   = 16 * 12^4  (Exact 43-orbit Delaunay tiling, E6-symmetric)
  4. chi(R^10, [1, 2])   <= 1,638,400 = 25 * 16^4  (Exact 261-orbit Delaunay tiling, A2^2-symmetric)

Also verifies the 2-orbit Delaunay tiling of E8 (135*256 + 1920*3 = 8!), establishing
Lemma B for E8 directly without relying on external tables.
"""
import json
import math
import sys
import time
from collections import deque
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent
CERTS_DIR = HERE.parent / "certs"

# Standard norm-2 E8 basis rows B_std (det = 1, G0 = B_std @ B_std^T is integer)
B_E8 = [
    [Fraction(2), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    [Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    [Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    [Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    [Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
    [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0)],
    [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0)],
    [Fraction(1, 2)] * 8,
]
G0_E8 = [
    [sum(B_E8[i][m] * B_E8[j][m] for m in range(8)) for j in range(8)]
    for i in range(8)
]
assert all(x.denominator == 1 for row in G0_E8 for x in row)


def to_frac(pair):
    assert isinstance(pair, list) and len(pair) == 2
    p, q = pair
    assert isinstance(p, int) and isinstance(q, int) and q > 0
    return Fraction(p, q)


def mat_from_json(rows):
    return [[to_frac(x) for x in row] for row in rows]


def exact_det_int(M):
    """Exact Bareiss determinant of a square integer matrix (list of list of int)."""
    n = len(M)
    A = [[int(M[i][j]) for j in range(n)] for i in range(n)]
    sign = 1
    prev = 1
    for k in range(n):
        piv = -1
        for r in range(k, n):
            if A[r][k] != 0:
                piv = r
                break
        if piv < 0:
            return 0
        if piv != k:
            sign = -sign
            A[k], A[piv] = A[piv], A[k]
        pk = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * pk - aik * A[k][j]) // prev
            A[i][k] = 0
        prev = pk
    return sign * A[n - 1][n - 1]


def exact_det_and_adj_int(E):
    """For an n x n integer matrix E, compute (det(E), adj(E)) over Z via exact rational Gauss-Jordan,
    then self-certify E @ adj(E) == det(E) * I_n in pure integer arithmetic."""
    n = len(E)
    M = [[Fraction(int(E[i][j])) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv < 0:
            return 0, None
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det *= pv
        inv_pv = Fraction(1) / pv
        M[col] = [x * inv_pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                row_r = M[r]
                row_c = M[col]
                for j in range(col, 2 * n):
                    row_r[j] -= f * row_c[j]
    assert det.denominator == 1
    det_i = int(det.numerator)
    adj = []
    for i in range(n):
        row = []
        for j in range(n):
            v = det * M[i][n + j]
            assert v.denominator == 1
            row.append(int(v.numerator))
        adj.append(row)
    # Self-certify E @ adj == det_i * I_n in exact integer arithmetic
    for i in range(n):
        for j in range(n):
            s = sum(E[i][k] * adj[k][j] for k in range(n))
            assert s == (det_i if i == j else 0)
    return det_i, adj


def exact_ldl(G):
    """Exact rational LDL^T decomposition of symmetric matrix G.
    Asserts symmetry and strict positive definiteness (d_i > 0), and cross-checks L D L^T == G.
    Returns (L, D) where L is unit lower-triangular and D is list of positive Fractions.
    """
    n = len(G)
    for i in range(n):
        assert len(G[i]) == n
        for j in range(i + 1, n):
            assert G[i][j] == G[j][i], f"Gram matrix not symmetric at ({i},{j})"
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = G[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        assert s > 0, f"Gram matrix not positive definite at pivot {j}: {s}"
        D[j] = s
        for i in range(j + 1, n):
            num = G[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
            L[i][j] = num / s
    # Cross-check L D L^T == G
    for i in range(n):
        for j in range(n):
            val = sum(L[i][k] * D[k] * L[j][k] for k in range(min(i, j) + 1))
            assert val == G[i][j], f"LDL reconstruction mismatch at ({i},{j})"
    return L, D


def exact_quad(G, v):
    n = len(G)
    s = Fraction(0)
    for i in range(n):
        vi = v[i]
        if vi == 0:
            continue
        row = G[i]
        for j in range(n):
            vj = v[j]
            if vj != 0:
                s += vi * row[j] * vj
    return s


def exact_dot(G, u, v):
    n = len(G)
    s = Fraction(0)
    for i in range(n):
        ui = u[i]
        if ui == 0:
            continue
        row = G[i]
        for j in range(n):
            vj = v[j]
            if vj != 0:
                s += ui * row[j] * vj
    return s


def exact_fp_sphere(G, c, r2, exclude_zero=False):
    """Exact rational Fincke-Pohst enumeration of ALL y in Z^n with (y - c)^T G (y - c) <= r2.
    Zero floating-point arithmetic: uses exact LDL (G = L D L^T) and integer math.isqrt.
    Returns list of (y_tuple, exact_dist2_Fraction).
    """
    n = len(G)
    L, D = exact_ldl(G)
    # Precompute upper rows U[i][k] = L[k][i] for k > i, with cleared common denominator per row for speed
    U_num = []
    U_den = []
    for i in range(n):
        den = 1
        for k in range(i + 1, n):
            den = math.lcm(den, L[k][i].denominator)
        den = math.lcm(den, c[i].denominator)
        U_den.append(den)
        U_num.append([0] * (i + 1) + [int(L[k][i].numerator * (den // L[k][i].denominator)) for k in range(i + 1, n)])
    # Also common denominator of c
    c_den = 1
    for x in c:
        c_den = math.lcm(c_den, x.denominator)
    c_num = [int(x.numerator * (c_den // x.denominator)) for x in c]

    # Precompute scaled D_num[i], D_den[i]
    D_num = [int(d.numerator) for d in D]
    D_den = [int(d.denominator) for d in D]

    # Common denominator of r2 and all level terms? Keep acc as exact Fraction (very fast when pruned by integer sqrt).
    # Actually at level i: shift = c[i] - sum_{k>i} L[k][i] * (y[k] - c[k])
    # Let y_c[k] = y[k]*c_den - c_num[k] (integer representing (y[k]-c[k])*c_den).
    # Then shift * (U_den[i]*c_den) = c_num[i]*U_den[i] - sum_{k>i} U_num[i][k] * y_c[k] (PURE INTEGER!).
    B_den = [U_den[i] * c_den for i in range(n)]
    c_scaled = [c_num[i] * U_den[i] for i in range(n)]

    r2_num = int(r2.numerator)
    r2_den = int(r2.denominator)

    out = []
    y = [0] * n
    yc = [0] * n

    def rec(i, rem_num, rem_den):
        # rem = rem_num / rem_den >= 0
        # ctr = A / B where B = B_den[i] > 0
        row_u = U_num[i]
        s_int = 0
        for k in range(i + 1, n):
            uk = row_u[k]
            if uk != 0:
                s_int += uk * yc[k]
        A = c_scaled[i] - s_int
        B = B_den[i]
        # We need D[i] * (y_i - A/B)^2 <= rem_num / rem_den
        # <=> (B * y_i - A)^2 <= (B^2 * rem_num * D_den[i]) / (rem_den * D_num[i])
        rhs_int = (B * B * rem_num * D_den[i]) // (rem_den * D_num[i])
        M = math.isqrt(rhs_int)
        # Ceiling of (A - M) / B and floor of (A + M) / B
        lo = (A - M + B - 1) // B
        hi = (A + M) // B
        if lo > hi:
            return
        dn = D_num[i]
        dd = D_den[i]
        B2 = B * B
        for val in range(lo, hi + 1):
            diff_int = B * val - A
            # term = dn * diff_int^2 / (dd * B2)
            # new_rem = rem_num/rem_den - term
            t_num = dn * diff_int * diff_int
            t_den = dd * B2
            n_num = rem_num * t_den - t_num * rem_den
            if n_num < 0:
                continue
            n_den = rem_den * t_den
            g = math.gcd(n_num, n_den)
            n_num //= g
            n_den //= g
            y[i] = val
            if i == 0:
                if not exclude_zero or any(v != 0 for v in y):
                    yt = tuple(y)
                    dist2 = r2 - Fraction(n_num, n_den)
                    out.append((yt, dist2))
            else:
                yc[i] = val * c_den - c_num[i]
                rec(i - 1, n_num, n_den)
        y[i] = 0
        yc[i] = 0

    rec(n - 1, r2_num, r2_den)
    return out


def verify_triangulation_integral_current(dim, pts, simplices):
    """Self-certifying pure-integer integral-current verification of a triangulation of conv(pts).
    Proves:
      1. Every simplex has positive volume; returns sum |det(T)|.
      2. Every interior (dim-1)-face appears in exactly two simplices with opposite orientations.
      3. Every boundary (dim-1)-face supports all vertices of pts on the inward side.
      4. Barycenter of T_0 lies strictly outside every T_j (j >= 1) -> covering degree = 1.
    Therefore dim! * vol(conv(pts)) == sum |det(T)| exactly!
    """
    m = len(pts)
    assert len(simplices) >= 1
    vol_sum = 0
    # face_key (sorted tuple of dim vertex indices) -> list of (inward_normal_tuple, anchor_vertex_idx)
    faces = {}
    t0_bary_scaled = None
    simp_inward_data = []  # for degree-1 check

    for t_idx, simp in enumerate(simplices):
        assert len(simp) == dim + 1
        assert len(set(simp)) == dim + 1
        assert all(0 <= idx < m for idx in simp)
        sv = sorted(simp)
        p0 = pts[sv[0]]
        E = [[pts[sv[i + 1]][j] - p0[j] for j in range(dim)] for i in range(dim)]
        det_i, adj = exact_det_and_adj_int(E)
        assert det_i != 0, f"Degenerate simplex {t_idx}"
        vol_sum += abs(det_i)
        sgn = 1 if det_i > 0 else -1

        # Inward normals for faces opposite sv[1..dim] are sgn * col (k-1) of adj (anchored at p0)
        # Inward normal for face opposite sv[0] is -sum_{k=1..dim} inward_k (anchored at pts[sv[1]])
        inward_normals = []
        col_sums = [0] * dim
        for k in range(1, dim + 1):
            nk = tuple(sgn * adj[j][k - 1] for j in range(dim))
            for j in range(dim):
                col_sums[j] += nk[j]
            f_key = tuple(sv[i] for i in range(dim + 1) if i != k)
            faces.setdefault(f_key, []).append((nk, sv[0]))
            inward_normals.append((nk, sv[0]))
        n0 = tuple(-col_sums[j] for j in range(dim))
        f0_key = tuple(sv[1:])
        faces.setdefault(f0_key, []).append((n0, sv[1]))
        inward_normals.append((n0, sv[1]))

        if t_idx == 0:
            t0_bary_scaled = [sum(pts[v][j] for v in sv) for j in range(dim)]
            # Verify strictly inside T_0
            for nk, anc in inward_normals:
                val = sum(nk[j] * (t0_bary_scaled[j] - (dim + 1) * pts[anc][j]) for j in range(dim))
                assert val > 0
        else:
            simp_inward_data.append(inward_normals)

    # Check every face cancels (mult 2, opposite normal) or is a supporting boundary face (mult 1)
    for f_key, recs in faces.items():
        if len(recs) == 2:
            (n1, _), (n2, _) = recs
            # Both lie in 1D orthogonal complement of f_key -> opposite sides iff n1 . n2 < 0
            # (Also verify exact proportionality n1[a]*n2[b] == n1[b]*n2[a] for completeness!)
            dot12 = sum(n1[j] * n2[j] for j in range(dim))
            assert dot12 < 0, f"Interior face {f_key} does not cancel with opposite orientation"
            # Verify proportional
            nz = next(j for j in range(dim) if n1[j] != 0)
            for j in range(dim):
                assert n1[nz] * n2[j] == n2[nz] * n1[j]
        elif len(recs) == 1:
            (nf, anc) = recs[0]
            p_anc = pts[anc]
            for p_idx in range(m):
                if p_idx in f_key:
                    # Must lie on the hyperplane
                    assert sum(nf[j] * (pts[p_idx][j] - p_anc[j]) for j in range(dim)) == 0
                else:
                    assert sum(nf[j] * (pts[p_idx][j] - p_anc[j]) for j in range(dim)) >= 0, (
                        f"Boundary face {f_key} does not support vertex {p_idx}"
                    )
        else:
            raise AssertionError(f"Face {f_key} appears {len(recs)} times (expected 1 or 2)")

    # Degree-1 check: barycenter of T_0 strictly outside every T_j (j >= 1)
    for t_idx, inward_normals in enumerate(simp_inward_data, start=1):
        strictly_out = False
        for nk, anc in inward_normals:
            val = sum(nk[j] * (t0_bary_scaled[j] - (dim + 1) * pts[anc][j]) for j in range(dim))
            if val < 0:
                strictly_out = True
                break
        assert strictly_out, f"Barycenter of T_0 not strictly separated from T_{t_idx}"

    return vol_sum


def canonical_torus_key(c):
    fracs = [x - (x.numerator // x.denominator) for x in c]
    D = 1
    for f in fracs:
        D = math.lcm(D, f.denominator)
    nums = tuple((f.numerator * (D // f.denominator)) % D for f in fracs)
    g = D
    for a in nums:
        g = math.gcd(g, a)
    return (D // g, tuple(a // g for a in nums))


def orbit_bfs_exact(c_key, gens):
    D, start = c_key
    dim = len(start)
    seen = {start}
    q = deque([start])
    best = start
    while q:
        cur = q.popleft()
        for g in gens:
            nxt = tuple(sum(g[i][j] * cur[j] for j in range(dim)) % D for i in range(dim))
            if nxt not in seen:
                seen.add(nxt)
                if nxt < best:
                    best = nxt
                q.append(nxt)
    return (D, best), len(seen)


def verify_delaunay_tiling(dim, G, gens, orbits):
    """Complete exact Delaunay tiling + volume identity proof of covering radius.
    Returns exact max_r2 (Fraction), n_classes, deep_orbits (list of (c, r2, osz)).
    """
    # 1. Verify every symmetry generator is integer unimodular and preserves G exactly
    for idx, g in enumerate(gens):
        assert len(g) == dim and all(len(r) == dim and all(isinstance(v, int) for v in r) for r in g)
        assert abs(exact_det_int(g)) == 1, f"Generator {idx} not unimodular"
        for i in range(dim):
            for j in range(dim):
                val = sum(g[a][i] * G[a][b] * g[b][j] for a in range(dim) for b in range(dim))
                assert val == G[i][j], f"Generator {idx} does not preserve Gram matrix G"

    seen_orbit_keys = set()
    total_vol = 0
    total_classes = 0
    max_r2 = Fraction(0)
    orbit_summary = []

    for o_idx, orb in enumerate(orbits):
        c = [to_frac(x) for x in orb["c"]]
        r2 = to_frac(orb["r2"])
        pts = orb["pts"]
        assert len(c) == dim
        assert r2 > 0
        assert len(pts) >= dim + 1

        # Exact orbit key & size via generator BFS
        c_key = canonical_torus_key(c)
        min_key, osz = orbit_bfs_exact(c_key, gens)
        assert min_key not in seen_orbit_keys, f"Duplicate Delaunay orbit at index {o_idx}"
        seen_orbit_keys.add(min_key)
        assert osz == orb["osz"], f"Orbit {o_idx}: osz mismatch ({osz} vs {orb['osz']})"

        # Exact empty-sphere check via exact Fincke-Pohst
        sph = exact_fp_sphere(G, c, r2, exclude_zero=False)
        for pt, d2 in sph:
            assert d2 == r2, f"Orbit {o_idx}: interior lattice point {pt} at dist^2 {d2} < {r2}"
        sph_set = {pt for pt, _ in sph}
        pts_set = {tuple(int(v) for v in p) for p in pts}
        assert len(pts_set) == len(pts), f"Orbit {o_idx}: duplicate vertices in pts"
        assert sph_set == pts_set, f"Orbit {o_idx}: cospherical lattice point set mismatch"

        # Exact normalized volume dim! * vol(conv(pts))
        if len(pts) == dim + 1:
            E = [[pts[i + 1][j] - pts[0][j] for j in range(dim)] for i in range(dim)]
            vol = abs(exact_det_int(E))
            assert vol > 0, f"Orbit {o_idx}: degenerate simplex"
        else:
            assert "simplices" in orb, f"Orbit {o_idx}: missing triangulation for non-simplex ({len(pts)} pts)"
            vol = verify_triangulation_integral_current(dim, pts, orb["simplices"])

        total_vol += osz * vol
        total_classes += osz
        if r2 > max_r2:
            max_r2 = r2
        orbit_summary.append((c, r2, osz, vol, c_key[0]))

    fact_d = math.factorial(dim)
    assert total_vol == fact_d, f"Volume sum {total_vol} != {dim}! = {fact_d}"
    return max_r2, total_classes, orbit_summary


def verify_e8_lemma_b(e8_data):
    """Verify the 2-orbit Delaunay tiling of E8 directly:
      - G0 matches standard norm-2 E8
      - Every deep hole has r^2 = 1 and denominator 2 (so DH(E8) subset (1/2) E8)
      - Every non-deep hole has r^2 = 8/9
      - Volume sum = 135*256 + 1920*3 = 40320 = 8!
    """
    G0 = [[Fraction(int(x)) for x in row] for row in e8_data["G0"]]
    assert G0 == G0_E8, "E8 Gram matrix mismatch"
    max_r2, n_classes, summary = verify_delaunay_tiling(8, G0, e8_data["gens"], e8_data["orbits"])
    assert max_r2 == Fraction(1)
    assert n_classes == 135 + 1920
    deep_r2s = [r2 for _, r2, _, _, _ in summary if r2 == Fraction(1)]
    nondeep_r2s = [r2 for _, r2, _, _, _ in summary if r2 < Fraction(1)]
    assert len(deep_r2s) == 1 and len(nondeep_r2s) == 1
    assert max(nondeep_r2s) == Fraction(8, 9)
    # Check deep hole lies in (1/2) E8: denominator of c mod Z^8 divides 2
    for c, r2, _, _, D in summary:
        if r2 == Fraction(1):
            assert 2 % D == 0, f"Deep hole denominator {D} does not divide 2"
    return Fraction(1), Fraction(8, 9)


def exact_dist2_half_E8(v_R8_frac):
    """Exact squared distance from v in Q^8 to (1/2) E8 = (1/4) dist^2(2v, E8) via exact Fincke-Pohst."""
    # Express 2v in B_E8 coordinates: solve B_E8^T @ c = 2v
    # Wait: B_E8 is 8x8; since G0 = B_E8 @ B_E8^T, B_E8 @ (2v) = G0 @ c!
    rhs = [sum(B_E8[i][m] * (2 * v_R8_frac[m]) for m in range(8)) for i in range(8)]
    # Solve G0_E8 @ c = rhs over Q
    M = [[G0_E8[i][j] for j in range(8)] + [rhs[i]] for i in range(8)]
    for col in range(8):
        piv = next(r for r in range(col, 8) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(8):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][j] - f * M[col][j] for j in range(9)]
    c_b = [M[i][8] for i in range(8)]
    # Verify B_E8^T @ c_b == 2v exactly
    for m in range(8):
        assert sum(B_E8[i][m] * c_b[i] for i in range(8)) == 2 * v_R8_frac[m]
    # Covering radius^2 of E8 is 1, so ball of r2 = 1 around c_b ALWAYS contains at least one E8 point!
    sph = exact_fp_sphere(G0_E8, c_b, Fraction(1), exclude_zero=False)
    assert len(sph) >= 1
    min_d2 = min(d2 for _, d2 in sph)
    return min_d2 / 4


def check_sheared_e8_gram(G, C_R8, G_B):
    """Verify G is the exact Gram matrix of E8 +_C B with fiber E8 (G0_E8), shear C_R8, base Gram G_B."""
    dim_b = len(G_B)
    d = 8 + dim_b
    assert len(G) == d
    for i in range(8):
        for j in range(8):
            assert G[i][j] == G0_E8[i][j], f"E8 block mismatch at ({i},{j})"
    for i in range(8):
        for k in range(dim_b):
            expected = sum(B_E8[i][m] * C_R8[k][m] for m in range(8))
            assert G[i][8 + k] == expected and G[8 + k][i] == expected
    for k in range(dim_b):
        for l in range(dim_b):
            expected = sum(C_R8[k][m] * C_R8[l][m] for m in range(8)) + G_B[k][l]
            assert G[8 + k][8 + l] == expected


def verify_separation_and_sublattice(cert, G, U_4R2, expected_dim, expected_colors, expected_ell, expected_Lw):
    """Verify sublattice index |det S| == expected_colors, theorem parameters
    (dim, colors, ell, Lw), interval inequality Lw > ell^2 * U,
    window cutoff W >= (sqrt(Lw) + sqrt(U))^2, exact Fincke-Pohst enumeration of ALL
    nonzero sublattice vectors with z^T G z <= W, and exact rational dual separation
    certificates proving D(z)^2 >= Lw for every window vector.
    """
    dim = cert["dim"]
    assert dim == expected_dim, f"dim={dim} != expected {expected_dim}"
    ell = to_frac(cert["ell"])
    assert ell == expected_ell, f"ell={ell} != expected theorem interval {expected_ell}"
    colors = cert["colors"]
    assert colors == expected_colors, f"colors={colors} != expected {expected_colors}"
    Lw = to_frac(cert["Lw"])
    assert Lw == expected_Lw, f"Lw={Lw} != expected {expected_Lw}"
    W = to_frac(cert["W_cutoff"])
    S = cert["S_cols"]

    assert len(S) == dim and all(len(r) == dim and all(isinstance(v, int) for v in r) for r in S)
    det_S = abs(exact_det_int(S))
    assert det_S == expected_colors, f"|det S| = {det_S} != expected {expected_colors}"

    # Check strict interval inequality against the theorem's expected_ell: Lw > expected_ell^2 * U_4R2
    assert Lw > expected_ell * expected_ell * U_4R2, (
        f"Interval condition failed: Lw={Lw} <= ell^2*U={expected_ell*expected_ell*U_4R2}"
    )

    # Check exact window cutoff: W >= (sqrt(Lw) + sqrt(U))^2  <=>  W >= Lw + U and (W - Lw - U)^2 >= 4*Lw*U
    assert W >= Lw + U_4R2 and (W - Lw - U_4R2) ** 2 >= 4 * Lw * U_4R2, "Window cutoff W too small"

    # Build sublattice Gram GS = S^T G S
    GS = [
        [sum(S[a][i] * G[a][b] * S[b][j] for a in range(dim) for b in range(dim)) for j in range(dim)]
        for i in range(dim)
    ]

    # Exact Fincke-Pohst enumeration of ALL nonzero y in Z^dim with y^T GS y <= W
    short_ys = exact_fp_sphere(GS, [Fraction(0)] * dim, W, exclude_zero=True)
    # Canonicalize +- pairs by first nonzero coordinate of z = S y
    window_z = {}
    for y_tup, n2 in short_ys:
        z = tuple(sum(S[i][j] * y_tup[j] for j in range(dim)) for i in range(dim))
        # Canonical sign on z
        for v in z:
            if v != 0:
                if v < 0:
                    z = tuple(-x for x in z)
                break
        if z not in window_z:
            # Cross-check z^T G z == n2 directly
            assert exact_quad(G, z) == n2
            window_z[z] = n2

    # Index dual certificates by canonical z
    cert_map = {}
    for rec in cert["dcerts"]:
        z = tuple(int(v) for v in rec["z"])
        for v in z:
            if v != 0:
                if v < 0:
                    z = tuple(-x for x in z)
                    sign_flip = -1
                else:
                    sign_flip = 1
                break
        else:
            raise AssertionError("Zero vector in dcerts")
        assert z not in cert_map, f"Duplicate dcert for z={z}"
        cert_map[z] = (rec, sign_flip)

    # Verify EVERY enumerated window vector has a valid exact dual separation certificate!
    min_D2 = None
    for z, n2 in window_z.items():
        assert z in cert_map, f"Missing dual certificate for window vector z={z} (norm^2={n2})"
        rec, sign_flip = cert_map[z]
        hs = rec["hs"]
        lams = [to_frac(x) for x in rec["lams"]]
        assert len(hs) == len(lams) and len(hs) >= 1
        w = [Fraction(0)] * dim
        gap = Fraction(0)
        for h_raw, lam in zip(hs, lams):
            assert len(h_raw) == dim and all(isinstance(v, int) for v in h_raw)
            assert lam > 0, f"Non-positive multiplier {lam} for z={z}"
            h = [sign_flip * int(v) for v in h_raw]
            hz = exact_dot(G, h, z)
            hh = exact_quad(G, h)
            gap += lam * (hz - hh)
            for j in range(dim):
                w[j] += lam * h[j]
        assert gap > 0, f"Non-positive separation gap {gap} for z={z}"
        ww = exact_quad(G, w)
        assert ww > 0
        bound = (gap * gap) / ww
        assert bound >= Lw, f"Separation bound {bound} < Lw={Lw} for z={z}"
        if min_D2 is None or bound < min_D2:
            min_D2 = bound

    return det_S, len(window_z), min_D2


def verify_cert_d9_ell2(cert, Rd2_e8, Rs2_e8):
    assert cert["dim"] == 9 and cert["colors"] == 327680
    G = mat_from_json(cert["G_frac"])
    exact_ldl(G)
    C_R8 = mat_from_json(cert["C_R8"])
    tau2 = to_frac(cert["tau2"])
    assert tau2 > 0
    check_sheared_e8_gram(G, C_R8, [[tau2]])

    # Exact delta^2 = dist(c, (1/2) E8)^2
    d2_exact = exact_dist2_half_E8(C_R8[0])
    d2_claimed = to_frac(cert["delta2"])
    assert d2_exact >= d2_claimed and d2_claimed > 0
    # Verify exact Lemma C (Ryan Ding) closed form valid for delta^2 <= tau^2:
    # For r1 + r2 >= delta:
    #   - If r1 in [0, delta - r0] or [r0, delta] (where r0^2 = Rd2 - Rs2 = 1/9):
    #     one side is Rs2 and the other <= Rd2, giving phi(Rd2, Rs2, tau2) = Rs2 + (tau2 + Rd2 - Rs2)^2 / (4 tau2)
    #     (provided Rd2 - Rs2 <= tau2).
    #   - If both r1, r2 <= r0: phi(Rd2 - r1^2, Rd2 - (delta-r1)^2, tau2)
    #     = Rd2 + tau2/4 - delta^2/4 + (delta^2/tau2 - 1)*(r1 - delta/2)^2 <= Rd2 + tau2/4 - delta^2/4
    #     (exact concave maximum at r1 = delta/2 whenever delta^2 <= tau^2).
    assert d2_claimed <= tau2, "Lemma C concavity requires delta^2 <= tau^2"
    assert Rd2_e8 - Rs2_e8 <= tau2, "Lemma C middle-branch requires Rd2 - Rs2 <= tau2"
    term1 = Rs2_e8 + (tau2 + Rd2_e8 - Rs2_e8) ** 2 / (4 * tau2)
    term2 = Rd2_e8 + tau2 / 4 - d2_claimed / 4
    U_calc = 4 * max(term1, term2)
    U_claimed = to_frac(cert["U_4R2"])
    assert U_claimed >= U_calc

    det_S, n_win, min_D2 = verify_separation_and_sublattice(
        cert, G, U_claimed, expected_dim=9, expected_colors=327680,
        expected_ell=Fraction(2), expected_Lw=Fraction(18),
    )
    return dict(name=cert["name"], colors=det_S, U=U_claimed, Lw=to_frac(cert["Lw"]), n_win=n_win, min_D2=min_D2)


def verify_cert_d12(cert, Rd2_e8, Rs2_e8):
    assert cert["dim"] == 12 and cert["colors"] == 367416
    G = mat_from_json(cert["G_frac"])
    exact_ldl(G)
    C_R8 = mat_from_json(cert["C_R8"])
    c_sc = to_frac(cert["c_scale"])
    q_f = to_frac(cert["q_spectral"])
    assert c_sc > 0 and q_f > 0
    G_A4s = [[Fraction(4, 5) if i == j else Fraction(-1, 5) for j in range(4)] for i in range(4)]
    G_B = [[c_sc * G_A4s[i][j] for j in range(4)] for i in range(4)]
    check_sheared_e8_gram(G, C_R8, G_B)

    # 1. Verify exact geometry of the fundamental A4* Kuhn simplex V5 = {0, u1, u1+u2, u1+u2+u3, u1+u2+u3+u4}:
    #    In R^5 (sum=0), v_k = (1 - k/5)^k, (-k/5)^{5-k}; centroid z5 = (1/5) sum_{k=0}^4 v_k.
    V5 = [[Fraction(1) - Fraction(k, 5) if m < k else -Fraction(k, 5) for m in range(5)] for k in range(5)]
    # Verify basis vectors u_k = v_k - v_{k-1} have Gram matrix G_A4s
    U4 = [[V5[k][m] - V5[k - 1][m] for m in range(5)] for k in range(1, 5)]
    for i in range(4):
        for j in range(4):
            assert sum(U4[i][m] * U4[j][m] for m in range(5)) == G_A4s[i][j]
    # Verify centroid z5 is circumcenter with squared radius RB2_unit = 2/5
    z5 = [sum(V5[k][m] for k in range(5)) / 5 for m in range(5)]
    for k in range(5):
        assert sum((V5[k][m] - z5[m]) ** 2 for m in range(5)) == Fraction(2, 5)
    # Build M_U[i][j] = (V5[i] - z5) . (V5[j] - z5) and verify M_U - q_f * I_5 >= 0 on {sum x = 0}!
    # Basis of {sum x = 0} in R^5: e_i - e_4 for i = 0..3 (4x5 matrix E_sub).
    M_U = [[sum((V5[i][m] - z5[m]) * (V5[j][m] - z5[m]) for m in range(5)) for j in range(5)] for i in range(5)]
    # Restrict (M_U - q_f * I_5) to E_sub: H_4[a][b] = (e_a - e_4)^T (M_U - q_f I_5) (e_b - e_4)
    H_4 = [
        [
            (M_U[a][b] - M_U[a][4] - M_U[4][b] + M_U[4][4])
            - q_f * (Fraction(2) if a == b else Fraction(1))
            for b in range(4)
        ]
        for a in range(4)
    ]
    exact_ldl(H_4)  # Asserts strict positive definiteness => M_U >= q_f * I_5 on {sum x = 0}!

    # 2. Compute exact min delta^2 over ALL 15 nonempty subset sums of C_R8[0..3]!
    #    Every Kuhn simplex Delta_pi (pi in S_4) has pairwise edge shifts in this 15-element set.
    d2_min = None
    for mask in range(1, 16):
        v_sum = [sum(C_R8[i][m] for i in range(4) if (mask >> i) & 1) for m in range(8)]
        d2_i = exact_dist2_half_E8(v_sum)
        if d2_min is None or d2_i < d2_min:
            d2_min = d2_i
    d2_claimed = to_frac(cert["delta2"])
    assert d2_min >= d2_claimed and d2_claimed > 0

    # 3. Exact zero-grid 5-vertex Simplex Deep-Hole Bound over all 31 nonempty subsets S:
    RB2 = Fraction(2, 5) * c_sc
    cq = c_sc * q_f
    a0 = d2_claimed / (2 * cq)
    assert Fraction(0) < a0 <= Fraction(1)
    bounds = [
        Rs2_e8 + RB2 + a0 * (Rd2_e8 - Rs2_e8),           # Subcase B: alpha in (0, a0]
        Rd2_e8 + RB2 - Fraction(2, 5) * d2_claimed,      # k = 5: alpha = 1 >= a0
    ]
    for k in (1, 2, 3, 4):
        Ak = (Rd2_e8 - Rs2_e8) - Fraction(k - 1, 2 * k) * d2_claimed
        Bk = cq / Fraction(5 * k * (5 - k))
        assert Bk > 0
        a_star = (Fraction(k) + Ak / (10 * Bk)) / 5
        if a_star < a0:
            a_star = a0
        elif a_star > 1:
            a_star = Fraction(1)
        val = Rs2_e8 + RB2 + a_star * Ak - Bk * (5 * a_star - k) ** 2
        bounds.append(val)
    U_calc = 4 * max(bounds)
    U_claimed = to_frac(cert["U_4R2"])
    assert U_claimed >= U_calc

    det_S, n_win, min_D2 = verify_separation_and_sublattice(
        cert, G, U_claimed, expected_dim=12, expected_colors=367416,
        expected_ell=Fraction(1), expected_Lw=Fraction(793, 100),
    )
    return dict(name=cert["name"], colors=det_S, U=U_claimed, Lw=to_frac(cert["Lw"]), n_win=n_win, min_D2=min_D2)


def verify_cert_d10_delaunay(cert, expected_colors, expected_ell, expected_Lw):
    assert cert["dim"] == 10 and cert["colors"] == expected_colors
    G = mat_from_json(cert["G_frac"])
    exact_ldl(G)
    del_data = cert["delaunay"]
    assert len(del_data["orbits"]) == del_data["n_orbits"]
    max_r2, n_classes, _ = verify_delaunay_tiling(10, G, del_data["gens"], del_data["orbits"])
    assert n_classes == del_data["n_classes"]
    U_calc = 4 * max_r2
    U_claimed = to_frac(cert["U_4R2"])
    assert U_claimed == U_calc
    det_S, n_win, min_D2 = verify_separation_and_sublattice(
        cert, G, U_claimed, expected_dim=10, expected_colors=expected_colors,
        expected_ell=expected_ell, expected_Lw=expected_Lw,
    )
    return dict(
        name=cert["name"],
        colors=det_S,
        U=U_claimed,
        Lw=to_frac(cert["Lw"]),
        n_win=n_win,
        min_D2=min_D2,
        n_orbits=len(del_data["orbits"]),
        n_classes=n_classes,
    )


def verify_all(certs_dir=CERTS_DIR):
    t0 = time.time()
    e8_data = json.loads((certs_dir / "cert_e8_delaunay.json").read_text())
    Rd2_e8, Rs2_e8 = verify_e8_lemma_b(e8_data)
    print(f"E8 Delaunay tiling verified: 2 orbits, 2055 classes, Rd2={Rd2_e8}, Rs2={Rs2_e8}, vol_sum=8! ({time.time()-t0:.2f}s)")

    t1 = time.time()
    c9 = json.loads((certs_dir / "cert_d9_ell2_k327680.json").read_text())
    r9 = verify_cert_d9_ell2(c9, Rd2_e8, Rs2_e8)
    print(f"chi(R^9, [1, 2]) <= {r9['colors']}: U={r9['U']}, Lw={r9['Lw']}, window={r9['n_win']} pairs, min_D2={r9['min_D2']} ({time.time()-t1:.2f}s)")

    t2 = time.time()
    c12 = json.loads((certs_dir / "cert_d12_k367416.json").read_text())
    r12 = verify_cert_d12(c12, Rd2_e8, Rs2_e8)
    print(f"chi(R^12) <= {r12['colors']}: U={r12['U']}, Lw={r12['Lw']}, window={r12['n_win']} pairs, min_D2={r12['min_D2']} ({time.time()-t2:.2f}s)")

    t3 = time.time()
    c10_1p5 = json.loads((certs_dir / "cert_d10_ell1p5_k331776.json").read_text())
    r10_1p5 = verify_cert_d10_delaunay(c10_1p5, 331776, Fraction(3, 2), Fraction(32, 3))
    print(f"chi(R^10, [1, 3/2]) <= {r10_1p5['colors']}: {r10_1p5['n_orbits']} orbits ({r10_1p5['n_classes']} classes), U={r10_1p5['U']}, Lw={r10_1p5['Lw']}, window={r10_1p5['n_win']} pairs ({time.time()-t3:.2f}s)")

    t4 = time.time()
    c10_2 = json.loads((certs_dir / "cert_d10_ell2_k1638400.json").read_text())
    r10_2 = verify_cert_d10_delaunay(c10_2, 1638400, Fraction(2), Fraction(18))
    print(f"chi(R^10, [1, 2]) <= {r10_2['colors']}: {r10_2['n_orbits']} orbits ({r10_2['n_classes']} classes), U={r10_2['U']}, Lw={r10_2['Lw']}, window={r10_2['n_win']} pairs ({time.time()-t4:.2f}s)")

    print(f"ALL 4 BOUNDS AND E8 LEMMA B VERIFIED IN EXACT RATIONAL ARITHMETIC ({time.time()-t0:.2f}s total)")
    return r9, r12, r10_1p5, r10_2


if __name__ == "__main__":
    verify_all()
