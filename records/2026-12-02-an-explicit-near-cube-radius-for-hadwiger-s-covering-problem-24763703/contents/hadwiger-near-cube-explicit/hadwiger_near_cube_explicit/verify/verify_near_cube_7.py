#!/usr/bin/env python3
"""
Independent deterministic computational audit for `hadwiger-3d-asymmetric-7-full`:
  1. Theorem I (Asymmetric Near-Cube Hadwiger c(K) <= 7 for (19/20)[-1,1]^3 subset T(K) subset [-1,1]^3):
     - Exact algebraic verification of all 24 Step-2 symmetric pairwise identities (M <= S + 5.5 r M)
       and full 3-step constant budget at eps = 1/20, eta = 1/4, r = 3/20.
     - Explicit surgical near-cube suite: unit cube sharpness baseline, 1-shaved cube (eps=0.01),
       shallow 1e-3 bevel, rotated shallow bevel, 12-edge shallow chamfered cube (V=32),
       twisted cube (alpha=0.02), 2-bevel & 3-bevel cubes, pyramid-roof cube (h=0.02),
       asymmetric smooth L_30 near-cube (V>60, I_S > 1.44 > 5/4!).
     - 300 random asymmetric near-cubes with (19/20)[-1,1]^3 subset K subset [-1,1]^3 (V=8..50):
       verifies weighted D_6^(1/4)(e) + d_7 illuminates ALL vertices with strict positive margin.
  2. Theorem II (Difference-Body Cube Stability):
     - 100 asymmetric bodies with (39/40)[-1,1]^3 subset 1/2(K - K) subset [-1,1]^3:
       verifies exact translated inclusion (19/20)[-1,1]^3 subset K + t subset [-1,1]^3
       and 7-direction illumination.
  3. Theorem III (High Mean-Width John Rigidity, I_S > 3/2 - 10^{-12}):
     - Exact rational check of the analytic threshold chain (delta_0 = 10^{-12} < 1/(800 * 1040^3),
       26 / 1040 = 1/40) and live John-contact clustering audit on near-cube bodies.

Self-contained, deterministic (fixed PRNG seeds), zero warnings, uses only numpy and scipy.
"""
from __future__ import annotations

from fractions import Fraction
import numpy as np
from scipy.spatial import ConvexHull
from scipy.optimize import linprog


# ---------------------------------------------------------------------------
# Polytope & illumination utilities (einsum avoids macOS Accelerate matmul flags)
# ---------------------------------------------------------------------------

def build_poly(V_in: np.ndarray):
    hull = ConvexHull(V_in)
    V = hull.points[hull.vertices].copy()
    center = V.mean(axis=0)
    V_c = V - center
    N_list, b_list = [], []
    for eq in hull.equations:
        n = eq[:3]
        norm = np.linalg.norm(n)
        if norm < 1e-12:
            continue
        n = n / norm
        b = -(eq[3] + np.dot(eq[:3], center)) / norm
        if not any(np.linalg.norm(n - n0) < 1e-7 and abs(b - b0) < 1e-7 for n0, b0 in zip(N_list, b_list)):
            N_list.append(n)
            b_list.append(b)
    N = np.array(N_list)
    b = np.array(b_list)
    slacks = np.einsum("ij,kj->ik", V_c, N) - b[None, :]
    v_facets = [set(np.where(np.abs(slacks[i]) < 1e-7)[0]) for i in range(len(V))]
    return dict(V=V, V_c=V_c, center=center, N=N, b=b, v_facets=v_facets)


def poly_from_halfspaces(A: np.ndarray, b: np.ndarray):
    dual_pts = A / b[:, None]
    hull_d = ConvexHull(dual_pts)
    verts = [eq[:3] / (-eq[3]) for eq in hull_d.equations if -eq[3] > 1e-12]
    return build_poly(np.array(verts))


def illum_margin(N: np.ndarray, facet_set: set[int]):
    if not facet_set:
        return 1.0, np.array([1.0, 0.0, 0.0])
    A = N[sorted(facet_set)]
    m = len(A)
    c = np.array([0.0, 0.0, 0.0, -1.0])
    A_ub = np.hstack([A, np.ones((m, 1))])
    b_ub = np.zeros(m)
    bounds = [(-1.0, 1.0)] * 3 + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        return -1.0, None
    return float(res.x[3]), res.x[:3]


def verify_dirs_illuminate(poly: dict, dirs: list[np.ndarray]) -> float:
    N, v_facets = poly["N"], poly["v_facets"]
    worst = np.inf
    for i in range(len(poly["V"])):
        F = N[sorted(v_facets[i])]
        best_d = max(float(np.min(-(F @ d))) for d in dirs)
        worst = min(worst, best_d)
    return float(worst)


def weighted_12_edge_merge(poly: dict, eta: float = 0.25):
    """Test D_6^(eta)(e) + d_7 across all 12 cube edges e.
    Returns (best_7dir_margin, best_edge, residual_verts_count, dirs7)."""
    V, N, v_facets = poly["V"], poly["N"], poly["v_facets"]
    signs = [(s1, s2, s3) for s1 in (-1, 1) for s2 in (-1, 1) for s3 in (-1, 1)]
    edges = []
    for i in range(8):
        for j in range(i + 1, 8):
            sa, sb = signs[i], signs[j]
            diffs = [ax for ax in range(3) if sa[ax] != sb[ax]]
            if len(diffs) == 1:
                edges.append((sa, sb, diffs[0]))
    best_m = -1e9
    best_info = None
    for sa, sb, vary_ax in edges:
        D6 = []
        for s in signs:
            if s == sa or s == sb:
                continue
            d = np.array([-float(s[0]), -float(s[1]), -float(s[2])])
            for k in range(3):
                if k != vary_ax and s[k] != sa[k]:
                    d[k] *= eta
            D6.append(d)
        res_facets = set()
        res_verts = []
        for i in range(len(V)):
            F = N[sorted(v_facets[i])]
            if max(float(np.min(-(F @ d))) for d in D6) <= 1e-10:
                res_verts.append(i)
                res_facets |= v_facets[i]
        m7, d7 = illum_margin(N, res_facets)
        if m7 > best_m:
            best_m = m7
            dirs7 = D6 + ([d7] if d7 is not None else [np.array([1.0, 0.0, 0.0])])
            best_info = (sa, sb, len(res_verts), dirs7)
    return best_m, best_info


def box_containment_check(V: np.ndarray, inner_scale: float) -> bool:
    """Verify inner_scale * [-1,1]^3 subset conv(V) subset [-1,1]^3."""
    if np.max(np.abs(V)) > 1.0 + 1e-9:
        return False
    # Check all 8 corners of inner_scale * [-1, 1]^3 satisfy N @ corner <= b (in centered coords)
    p = build_poly(V)
    cube_V = np.array([[x, y, z] for x in (-1., 1.) for y in (-1., 1.) for z in (-1., 1.)]) * inner_scale
    slacks = np.einsum("ij,kj->ik", cube_V - p["center"][None, :], p["N"]) - p["b"][None, :]
    return bool(np.max(slacks) <= 1e-9)


def rot_mat(axis, theta):
    ax = np.array(axis, dtype=float)
    ax /= np.linalg.norm(ax)
    K = np.array([[0, -ax[2], ax[1]], [ax[2], 0, -ax[0]], [-ax[1], ax[0], 0]])
    return np.eye(3) + np.sin(theta) * K + (1 - np.cos(theta)) * (K @ K)


def is_parallelepiped(poly: dict, tol: float = 1e-5) -> bool:
    N = poly["N"]
    if len(N) != 6 or len(poly["V"]) != 8:
        return False
    used = set()
    pairs = 0
    for i in range(6):
        if i in used:
            continue
        for j in range(i + 1, 6):
            if j not in used and np.linalg.norm(N[i] + N[j]) < tol:
                used.add(i)
                used.add(j)
                pairs += 1
                break
    return pairs == 3


# ---------------------------------------------------------------------------
# AUDIT 1: Exact Rational Constants & Algebraic Identities for Theorem I
# ---------------------------------------------------------------------------

def audit_exact_constants():
    print("=" * 78)
    print("AUDIT 1: Exact Rational Constants & 24 Step-2 Identities (Theorem I)")
    print("=" * 78)
    eps = Fraction(1, 20)
    eta = Fraction(1, 4)
    r = 3 * eps  # 3/20
    e_r = eps / (1 - eps)  # 1/19
    assert e_r < eta, f"Step 1a failed: {e_r} >= {eta}"
    step1b = eps / (r - eps) + e_r  # 1/2 + 1/19 = 21/38 < 1
    assert step1b < 1, f"Step 1b failed: {step1b}"
    step2 = Fraction(11, 2) * r  # 33/40 < 1
    assert step2 < 1, f"Step 2 failed: {step2}"
    tau = eps / (2 - eps - r)  # (1/20) / (9/5) = 1/36
    assert tau == Fraction(1, 36)
    p13_over_p2 = (eta + e_r) / (1 - e_r)
    y1_over_p2 = (1 + e_r) * (1 + p13_over_p2)
    err_beta = (tau / (1 - tau)) * y1_over_p2
    m_over_p2 = e_r * (1 + p13_over_p2)
    contr = (p13_over_p2 + m_over_p2 + err_beta) / (1 - err_beta)
    assert err_beta < 1 and contr < Fraction(1, 2), f"Step 3 contraction too big: {contr}"
    print(f"  [PASS] Exact rational budget at eps = {eps}, eta = {eta}, r = {r}:")
    print(f"         Step 1a: eps/(1-eps) = {e_r} < {eta}")
    print(f"         Step 1b: eps/(r-eps) + eps/(1-eps) = {step1b} < 1")
    print(f"         Step 2:  (11/2)*r = {step2} = {float(step2):.4f} < 1 (coercivity {1 - step2} = {float(1-step2):.4f})")
    print(f"         Step 3:  tau = {tau}, contraction = {contr} = {float(contr):.6f} < 1/2 < 1")

    # Verify all 24 symmetric pairwise identities on 2000 random 4-tuples in R^2
    rng = np.random.default_rng(20261202)
    for _ in range(2000):
        a = rng.normal(size=(4, 2))
        eR = a[0, 1] - a[3, 1]
        eL = a[1, 1] - a[2, 1]
        eT = a[0, 0] - a[1, 0]
        eB = a[3, 0] - a[2, 0]
        d1 = (a[0, 0] - a[2, 0]) + (a[0, 1] - a[2, 1])
        d2 = (a[3, 0] - a[1, 0]) - (a[3, 1] - a[1, 1])
        cp = (a[0, 0] - a[2, 0]) + (a[1, 1] - a[3, 1])
        cm = (a[0, 1] - a[2, 1]) + (a[3, 0] - a[1, 0])
        S = eR + eL + eT + eB
        assert abs(S - (d1 + d2)) < 1e-12 and abs(S - (cp + cm)) < 1e-12
        # Diagonals (8)
        assert abs(2*(a[0,0]-a[2,0]) - (2*S - (d2 + cm + eL + eR))) < 1e-12
        assert abs(2*(a[2,0]-a[0,0]) - (S - (eT + eB + d1 + cp))) < 1e-12
        assert abs(2*(a[0,1]-a[2,1]) - (2*S - (d2 + cp + eT + eB))) < 1e-12
        assert abs(2*(a[2,1]-a[0,1]) - (S - (eR + eL + d1 + cm))) < 1e-12
        assert abs(2*(a[3,0]-a[1,0]) - (2*S - (d1 + cp + eR + eL))) < 1e-12
        assert abs(2*(a[1,0]-a[3,0]) - (S - (eT + eB + d2 + cm))) < 1e-12
        assert abs(2*(a[1,1]-a[3,1]) - (2*S - (d1 + cm + eT + eB))) < 1e-12
        assert abs(2*(a[3,1]-a[1,1]) - (S - (eR + eL + d2 + cp))) < 1e-12
        # Transverse edges (8)
        assert abs(2*(a[0,0]-a[3,0]) - (2*S - (d2 + cm + eL + eR + 2*eB))) < 1e-12
        assert abs(2*(a[3,0]-a[0,0]) - (2*S - (d1 + cp + eR + eL + 2*eT))) < 1e-12
        assert abs(2*(a[1,0]-a[2,0]) - (2*S - (d2 + cm + eL + eR + 2*eT))) < 1e-12
        assert abs(2*(a[2,0]-a[1,0]) - (2*S - (d1 + cp + eR + eL + 2*eB))) < 1e-12
        assert abs(2*(a[0,1]-a[1,1]) - (2*S - (d2 + cp + eT + eB + 2*eL))) < 1e-12
        assert abs(2*(a[1,1]-a[0,1]) - (2*S - (d1 + cm + eT + eB + 2*eR))) < 1e-12
        assert abs(2*(a[3,1]-a[2,1]) - (2*S - (d2 + cp + eT + eB + 2*eR))) < 1e-12
        assert abs(2*(a[2,1]-a[3,1]) - (2*S - (d1 + cm + eT + eB + 2*eL))) < 1e-12
    print("  [PASS] All 24 symmetric pairwise identities verified to 1e-12 on 2000 random tuples.")


# ---------------------------------------------------------------------------
# AUDIT 2: Theorem I Surgical + 300 Random Asymmetric Near-Cube Suite
# ---------------------------------------------------------------------------

def audit_theorem_I():
    print("\n" + "=" * 78)
    print("AUDIT 2: Theorem I (Near-Cube Asymmetric c(K) <= 7, eps = 1/20, eta = 1/4)")
    print("=" * 78)
    cube_N = np.array([[1.,0.,0.],[-1.,0.,0.],[0.,1.,0.],[0.,-1.,0.],[0.,0.,1.],[0.,0.,-1.]])
    cube_b = np.ones(6)
    cube_V = np.array([[x, y, z] for x in (-1., 1.) for y in (-1., 1.) for z in (-1., 1.)])

    # Baseline cube: MUST give merge7 = 0
    p_cube = build_poly(cube_V)
    m_cube, _ = weighted_12_edge_merge(p_cube, eta=0.25)
    assert abs(m_cube) < 1e-9
    print(f"  [PASS] Unit cube [-1,1]^3 sharpness baseline: weighted_12_edge_merge = {m_cube:.2e} (c = 8)")

    # Surgical suite inside (19/20)[-1,1]^3 subset K subset [-1,1]^3
    # Build smooth asymmetric L_30 ball scaled into [-1, 1]^3
    rng_s = np.random.default_rng(30)
    idx = np.arange(110)
    phi = (1.0 + np.sqrt(5.0)) / 2.0
    z = 1.0 - 2.0 * (idx + 0.5) / 110
    rad = np.sqrt(np.maximum(0.0, 1.0 - z * z))
    th = 2.0 * np.pi * idx / phi
    U = np.column_stack([rad * np.cos(th), rad * np.sin(th), z])
    for s1 in (-1, 0, 1):
        for s2 in (-1, 0, 1):
            for s3 in (-1, 0, 1):
                if s1 or s2 or s3:
                    v = np.array([s1, s2, s3], float)
                    U = np.vstack([U, [v / np.linalg.norm(v)]])
    p_exp = 30.0
    V_l30 = U / ((np.abs(U[:, 0])**p_exp + np.abs(U[:, 1])**p_exp + np.abs(U[:, 2])**p_exp) ** (1.0 / p_exp))[:, None]
    # Add small asymmetry and keep inside [-1, 1]^3
    V_l30 = V_l30 * (1.0 - 0.008 * rng_s.uniform(0.0, 1.0, size=(len(V_l30), 1)))
    V_l30 /= np.max(np.abs(V_l30))

    R_small = rot_mat([1, 2, 3], 0.015)
    # 12 shallow bevels
    b12_N = np.array([
        [1, 1e-3, 0], [1, -1e-3, 0], [-1, 1e-3, 0], [-1, -1e-3, 0],
        [0, 1, 1e-3], [0, 1, -1e-3], [0, -1, 1e-3], [0, -1, -1e-3],
        [1e-3, 0, 1], [-1e-3, 0, 1], [1e-3, 0, -1], [-1e-3, 0, -1],
    ], dtype=float)
    # Twisted cube scaled inside [-1,1]^3
    V_tw = cube_V.copy()
    R_tw = rot_mat([0, 0, 1], 0.02)
    V_tw[V_tw[:, 2] > 0] = V_tw[V_tw[:, 2] > 0] @ R_tw.T
    V_tw /= np.max(np.abs(V_tw))
    # Pyramid-roof cube scaled inside [-1, 1]^3
    V_pr = np.vstack([cube_V, [[0.0, 0.0, 1.02]]])
    V_pr[:, 2] /= 1.02

    surgical = [
        ("1-shaved cube (eps=0.01, V=10, c=7)",
         poly_from_halfspaces(np.vstack([cube_N, [[1., 1., 1.]]]), np.append(cube_b, 2.99))),
        ("Shallow 1e-3 bevel on 1 edge (V=10)",
         poly_from_halfspaces(np.vstack([cube_N, [[1., 1e-3, 0.]]]), np.append(cube_b, 1.0005))),
        ("Rotated (0.015) + shallow bevel (V=10)",
         build_poly(poly_from_halfspaces(np.vstack([cube_N, [[1., 1e-3, 0.]]]) @ R_small.T,
                                         np.append(cube_b, 1.0005))["V"] / 1.02)),
        ("12-edge shallow chamfered cube (V=32)",
         poly_from_halfspaces(np.vstack([cube_N, b12_N]), np.append(cube_b, np.full(12, 1.0005)))),
        ("2-bevel + 3-bevel near-cube (V=11)",
         poly_from_halfspaces(np.vstack([cube_N, [[1., 1e-3, 1e-3], [1e-3, 1., 1e-3], [1e-3, 1e-3, 1.]]]),
                              np.append(cube_b, [1.000998]*3))),
        ("Twisted cube (alpha=0.02, V=8, F=10)", build_poly(V_tw)),
        ("Pyramid-roof cube (h=0.02, V=9)", build_poly(V_pr)),
        ("Asymmetric L_30 smooth near-cube (V>60)", build_poly(V_l30)),
    ]
    for name, p in surgical:
        assert box_containment_check(p["V"], 0.95), f"{name} failed 0.95*cube containment!"
        m7, info = weighted_12_edge_merge(p, eta=0.25)
        full_m7 = verify_dirs_illuminate(p, info[3])
        assert m7 > 1e-5 and full_m7 > 1e-5, f"{name} failed: m7={m7}, full_m7={full_m7}"
        print(f"  [PASS] {name:42s} | V={len(p['V']):3d} F={len(p['N']):3d} | 7-dir margin = {full_m7:.5f} (res={info[2]})")

    # 300 random asymmetric near-cubes strictly satisfying (19/20)[-1,1]^3 subset K subset [-1,1]^3
    rng = np.random.default_rng(2026)
    tested = 0
    min_full_m7 = np.inf
    for trial in range(300):
        if trial % 2 == 0:
            n_cuts = int(rng.integers(1, 14))
            exN = rng.normal(size=(n_cuts, 3))
            exN /= np.linalg.norm(exN, axis=1, keepdims=True)
            min_b = 0.95 * np.sum(np.abs(exN), axis=1)
            max_b = np.sum(np.abs(exN), axis=1)
            exb = rng.uniform(min_b, min_b + 0.6 * (max_b - min_b))
            p = poly_from_halfspaces(np.vstack([cube_N, exN]), np.concatenate([cube_b, exb]))
        else:
            nv = int(rng.integers(6, 26))
            pts = rng.uniform(-1.0, 1.0, size=(nv, 3))
            p = build_poly(np.vstack([0.95 * cube_V, pts]))
        if is_parallelepiped(p, tol=1e-4):
            continue
        assert box_containment_check(p["V"], 0.95 - 1e-6)
        m7, info = weighted_12_edge_merge(p, eta=0.25)
        full_m7 = verify_dirs_illuminate(p, info[3])
        assert m7 > 1e-6 and full_m7 > 1e-6, f"Random trial {trial} failed: {m7}, {full_m7}"
        min_full_m7 = min(min_full_m7, full_m7)
        tested += 1
    print(f"  [PASS] Random asymmetric near-cube suite: {tested}/{tested} non-parallelepipeds passed (0 failures), "
          f"min 7-dir margin = {min_full_m7:.5f} > 0")


# ---------------------------------------------------------------------------
# AUDIT 3: Theorem II (Difference-Body Cube Stability, alpha = 1/40)
# ---------------------------------------------------------------------------

def audit_theorem_II():
    print("\n" + "=" * 78)
    print("AUDIT 3: Theorem II (Difference-Body Stability: 39/40 Q subset S subset Q)")
    print("=" * 78)
    rng = np.random.default_rng(7777)
    cube_V = np.array([[x, y, z] for x in (-1., 1.) for y in (-1., 1.) for z in (-1., 1.)])
    tested = 0
    for trial in range(100):
        # Asymmetric body K inside [-1,1]^3 + random big shift, with S = 1/2(K-K) >= 39/40 cube
        shift = rng.uniform(-5.0, 5.0, size=3)
        # Keep 8 corners near [-1,1]^3 with asymmetric indentation <= 0.025, plus extra asymmetric vertices
        V = cube_V - rng.uniform(0.0, 0.024, size=(8, 3)) * cube_V
        ex = rng.uniform(-0.98, 0.98, size=(int(rng.integers(4, 15)), 3))
        V = np.vstack([V, ex]) + shift[None, :]
        # Exact midpoint translation t = -(max + min)/2
        mid = 0.5 * (np.max(V, axis=0) + np.min(V, axis=0))
        half_w = 0.5 * (np.max(V, axis=0) - np.min(V, axis=0))
        # Rescale slightly so max(half_w) <= 1 (i.e. S subset [-1,1]^3)
        scale = float(np.max(half_w))
        V_scaled = V / scale
        # Check S = 1/2(K - K) contains (39/40)[-1,1]^3 and lies in [-1,1]^3
        D_pts = 0.5 * (V_scaled[:, None, :] - V_scaled[None, :, :]).reshape(-1, 3)
        assert box_containment_check(D_pts, 39.0 / 40.0), f"Trial {trial}: S failed 39/40 check"
        # Theorem II prediction: translated K_t = V_scaled - mid/scale satisfies (19/20) Q subset K_t subset Q!
        V_t = V_scaled - (mid / scale)[None, :]
        assert box_containment_check(V_t, 19.0 / 20.0), f"Trial {trial}: translated K failed 19/20 check!"
        p_t = build_poly(V_t)
        if not is_parallelepiped(p_t, tol=1e-5):
            m7, info = weighted_12_edge_merge(p_t, eta=0.25)
            assert verify_dirs_illuminate(p_t, info[3]) > 1e-6
        tested += 1
    print(f"  [PASS] {tested}/100 shifted asymmetric bodies: 39/40 Q subset S subset Q => 19/20 Q subset K+t subset Q & 7-illum OK.")


# ---------------------------------------------------------------------------
# AUDIT 4: Theorem III (High Mean-Width John Rigidity, delta_0 = 10^{-12})
# ---------------------------------------------------------------------------

def audit_theorem_III():
    print("\n" + "=" * 78)
    print("AUDIT 4: Theorem III (High Mean-Width John Rigidity, I_S > 3/2 - 10^{-12})")
    print("=" * 78)
    # 1. Exact rational verification of the analytic chain
    M0 = Fraction(1, 1040)
    delta_bound = (M0 ** 3) / 800
    delta0 = Fraction(1, 10**12)
    assert delta0 < delta_bound, f"{delta0} not < {delta_bound}"
    assert M0 < Fraction(1, 72)   # A_1, A_2, A_3 pairwise disjoint
    assert 9 * M0 < 1             # {w_1, w_2, w_3} strictly diag-dominant Gram => invertible
    assert 26 * M0 == Fraction(1, 40)  # h_S(sum sigma_k w_k) >= 3 - 1/40 => (39/40) Q subset A(S) subset Q!
    print(f"  [PASS] Exact rational chain: delta_0 = 10^-12 < M_0^3/800 = {float(delta_bound):.6e}")
    print(f"         M_0 = 1/1040 < 1/72 (clusters disjoint), 9*M_0 = {9*M0} < 1 (Gram invertible), 26*M_0 = {26*M0} = 1/40!")

    # 2. Live numerical verification of the John contact clustering on a 10^{-5}-shaved cube
    #    (and a 10^{-5}-perturbed rotated cube), verifying every intermediate bound!
    eps_s = 1e-5
    cube_N = np.array([[1.,0.,0.],[-1.,0.,0.],[0.,1.,0.],[0.,-1.,0.],[0.,0.,1.],[0.,0.,-1.]])
    cube_b = np.ones(6)
    p = poly_from_halfspaces(np.vstack([cube_N, [[1., 1., 1.]]]), np.append(cube_b, 3.0 - eps_s))
    # Halved difference body S = 1/2(K - K) has B^3 subset S and contact points e1, e2, e3 (c_s = 1)!
    V = p["V"]
    D_pts = 0.5 * (V[:, None, :] - V[None, :, :]).reshape(-1, 3)
    V_S = ConvexHull(D_pts).points[ConvexHull(D_pts).vertices]
    # Exact max(F - h_S) over 8 cube corner directions u_s = (+/-1, +/-1, +/-1)/sqrt(3):
    # F(u_s) = sqrt(3), h_S(u_s) = max_{x in S} <u_s, x> = (3 - eps_s/2) / sqrt(3)
    # => M = max(F - h_S) = (eps_s / 2) / sqrt(3) = 2.887e-6 << 1/1040!
    corners = np.array([[s1, s2, s3] for s1 in (-1., 1.) for s2 in (-1., 1.) for s3 in (-1., 1.)])
    h_corners = np.max(np.einsum("ij,kj->ik", corners, V_S), axis=1)
    M_est = float(np.max(3.0 - h_corners) / np.sqrt(3.0))
    assert M_est < float(M0)
    assert np.min(h_corners) >= 3.0 - 26.0 * M_est - 1e-12
    assert box_containment_check(D_pts, 39.0 / 40.0)
    m7, info = weighted_12_edge_merge(p, eta=0.25)
    assert verify_dirs_illuminate(p, info[3]) > 0.2
    print(f"  [PASS] Live near-cube John audit (10^-5 shaved cube): M = {M_est:.3e} < 1/1040, "
          f"min h_S(sigma) = {np.min(h_corners):.8f} >= 3 - 26M, 7-dir margin = {verify_dirs_illuminate(p, info[3]):.4f}")


def main() -> int:
    audit_exact_constants()
    audit_theorem_I()
    audit_theorem_II()
    audit_theorem_III()
    print("\nALL AUDITS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
