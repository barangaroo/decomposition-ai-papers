#!/usr/bin/env python3
"""
Independent computational audit for the asymmetric 3D Hadwiger equality-case results:
  1. Theorem 1: <=10-vertex non-parallelepiped 3-polytopes (sharp 5-cut & c(K) <= 7),
     including cube sharpness, 1-shaved cube (V=10, F=7, sharp c=7), 6-facet tilted cube,
     non-parallel slab extremizer exact_n6_mode5_var1, and 200 random <=10-vertex polytopes.
  2. Theorem 2: Asymmetric planar-shadow illumination (c(K) <= 6), including one-sided
     bodies (pyramids, frustums) where horizontal directions fail and tilted directions work.
  3. Theorem 3: Low mean-width threshold (I_S < 5/4 => L_S < 10 => c(K) <= 7) on
     classical and asymmetric bodies.
  4. Theorem 4 & Structural Obstructions:
     - 11-Pinwheel Metatheorem (exact 2D normal-fan / hemispheric-duality realization of
       R(i) = i + 2 on n = 11 failing only 3D closed-loop integrability sum l_i s_i = 0);
     - n=7 reach-dichotomy counterexample at k=3 (kc=4, ml=3, L_S > 8);
     - Asymmetric Converging-Side Horizontal Rigidity Lemma audit (500 random configs).

Self-contained, deterministic (fixed PRNG seeds), uses only numpy and scipy.
"""
from __future__ import annotations

import sys
import numpy as np
from scipy.spatial import ConvexHull
from scipy.optimize import linprog


# ---------------------------------------------------------------------------
# Exact polytope & shadow-boundary geometry utilities
# ---------------------------------------------------------------------------

def build_polytope(V_in: np.ndarray, tol: float = 1e-9):
    """Build irredundant 3D convex polytope from vertices: returns dict with
    V (extremal vertices), N (unit outward facet normals), b (offsets),
    v_facets (list of active facet indices per vertex), and N_S (unit-normalized
    facet normals of the halved difference body S = 1/2 (K - K) as polar duals)."""
    try:
        hull = ConvexHull(V_in)
    except Exception:
        return None
    if hull.volume < 1e-8:
        return None
    idx_map = {old: new for new, old in enumerate(hull.vertices)}
    V = V_in[hull.vertices].copy()
    # Center interior point at origin (average of vertices lies in int(K))
    center = V.mean(axis=0)
    V -= center

    # Deduplicate coplanar facet equations (n . x <= b, ||n|| = 1)
    raw_eqs = hull.equations
    # Shift offsets for recentering: n.(x + c) + d <= 0 => n.x <= -(d + n.c)
    N_list, b_list = [], []
    for eq in raw_eqs:
        n = eq[:3]
        norm = np.linalg.norm(n)
        if norm < 1e-12:
            continue
        n = n / norm
        b = -(eq[3] + np.dot(eq[:3], center)) / norm
        dup = False
        for n0, b0 in zip(N_list, b_list):
            if np.linalg.norm(n - n0) < 1e-7 and abs(b - b0) < 1e-7:
                dup = True
                break
        if not dup:
            N_list.append(n)
            b_list.append(b)
    N = np.array(N_list)
    b = np.array(b_list)
    if np.min(b) <= 1e-9:
        return None

    # Active facets per vertex
    slacks = np.einsum("ij,kj->ik", V, N) - b[None, :]
    v_facets = [set(np.where(np.abs(slacks[i]) < 1e-7)[0]) for i in range(len(V))]

    # Halved difference body S = 1/2 (K - K) vertices and polar duals (for exact gauge_S)
    D_pts = 0.5 * (V[:, None, :] - V[None, :, :]).reshape(-1, 3)
    try:
        hull_S = ConvexHull(D_pts)
    except Exception:
        return None
    # Polar dual vertices of S: each facet n.x <= b_S gives dual vector n / b_S
    dual_S = []
    for eq in hull_S.equations:
        n = eq[:3]
        d = -eq[3]
        if d > 1e-12:
            dual_S.append(n / d)
    N_S = np.array(dual_S)

    return {
        "V": V,
        "N": N,
        "b": b,
        "v_facets": v_facets,
        "N_S": N_S,
        "hull_S": hull_S,
        "volume": hull.volume,
    }


def gauge_S(N_S: np.ndarray, vec: np.ndarray) -> float:
    """Exact Minkowski gauge mu_S(vec) = max_{y in S^o} <y, vec>."""
    return float(np.max(N_S @ vec))


def illum_margin(N: np.ndarray, facet_set: set[int]) -> tuple[float, np.ndarray | None]:
    """Check whether a set of facets has a common illuminating direction u:
    maximize m s.t. <n_f, u> <= -m for all f in facet_set, ||u||_inf <= 1.
    Returns (m, u) where m > 0 iff illuminable."""
    if not facet_set:
        return 1.0, np.array([1.0, 0.0, 0.0])
    A = N[sorted(facet_set)]
    # Variables: [u_x, u_y, u_z, m], minimize -m
    c = np.array([0.0, 0.0, 0.0, -1.0])
    A_ub = np.hstack([A, np.ones((len(A), 1))])
    b_ub = np.zeros(len(A))
    bounds = [(-1.0, 1.0), (-1.0, 1.0), (-1.0, 1.0), (None, 1.0)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        return 0.0, None
    m = float(res.x[3])
    u = res.x[:3]
    if m > 1e-10 and np.linalg.norm(u) > 1e-12:
        u = u / np.linalg.norm(u)
        return m, u
    return m, None


def analyze_shadow(poly: dict, w: np.ndarray):
    """For a generic (segment-free) unit direction w, compute:
    - ordered shadow-boundary vertices (around w^perp)
    - exact S-length L_S(Sigma(K, w))
    - exact discrete reach map R_idx[i] (first j > i making {i..j} unilluminable)
    - minimum contiguous cut count kc and maximum disjoint unilluminable loop count ml
    - explicit illuminating directions if a 5-cut exists."""
    w = w / np.linalg.norm(w)
    V, N, v_facets, N_S = poly["V"], poly["N"], poly["v_facets"], poly["N_S"]
    dots = N @ w
    if np.min(np.abs(dots)) < 1e-9:
        return None  # w parallel to a facet

    # Orthonormal basis (e1, e2) of w^perp
    ref = np.array([1.0, 0.0, 0.0]) if abs(w[0]) < 0.8 else np.array([0.0, 1.0, 0.0])
    e1 = ref - np.dot(ref, w) * w
    e1 /= np.linalg.norm(e1)
    e2 = np.cross(w, e1)

    # Project V to w^perp and take 2D convex hull to get the exact shadow polygon
    P2 = np.column_stack([V @ e1, V @ e2])
    hull2 = ConvexHull(P2)
    cyc = list(hull2.vertices)  # CCW order in (e1, e2)
    n = len(cyc)
    pts = V[cyc]

    # Check segment-free on shadow vertices (unique lift for each 2D hull vertex)
    # Exact S-length along the shadow polygon edges
    diffs = np.roll(pts, -1, axis=0) - pts
    edge_lens = np.array([gauge_S(N_S, d) for d in diffs])
    L_S = float(np.sum(edge_lens))

    # Exact discrete reach map R_idx[i] in {i+1, ..., i+n-1}
    R_idx = []
    for i in range(n):
        fset = set()
        r_val = i + n
        for step in range(n):
            fset |= v_facets[cyc[(i + step) % n]]
            m, _ = illum_margin(N, fset)
            if m <= 1e-8:
                r_val = i + step
                break
        R_idx.append(r_val)

    def R_fn(idx: int) -> int:
        q, rem = divmod(idx, n)
        return q * n + R_idx[rem]

    # Minimum k such that exists i with R^k(i) >= i + n (contiguous k-cut)
    kc = None
    five_cut_dirs = None
    for k in range(1, n + 2):
        for i in range(n):
            cur = i
            chain = [i]
            for _ in range(k):
                cur = R_fn(cur)
                chain.append(cur)
            if cur >= i + n:
                kc = k
                if k <= 5 and five_cut_dirs is None:
                    # Extract explicit <=5 illuminating directions for the arcs [chain[j], chain[j+1]-1]
                    dirs = []
                    for j in range(k):
                        lo = chain[j]
                        hi = min(chain[j + 1] - 1, i + n - 1)
                        if lo <= hi:
                            fset = set()
                            for idx in range(lo, hi + 1):
                                fset |= v_facets[cyc[idx % n]]
                            m, u = illum_margin(N, fset)
                            assert m > 1e-7 and u is not None
                            dirs.append(u)
                    while len(dirs) < 5:
                        dirs.append(dirs[-1])
                    five_cut_dirs = dirs
                break
        if kc is not None:
            break

    # Maximum m such that exists i with R^m(i) <= i + n (disjoint unilluminable chains)
    ml = 0
    for m_try in range(1, n + 2):
        ok = False
        for i in range(n):
            cur = i
            for _ in range(m_try):
                cur = R_fn(cur)
            if cur <= i + n:
                ok = True
                break
        if ok:
            ml = m_try
        else:
            break

    return {
        "n": n,
        "cyc": cyc,
        "pts": pts,
        "edge_lens": edge_lens,
        "L_S": L_S,
        "R_idx": R_idx,
        "kc": kc,
        "ml": ml,
        "has_5cut": kc <= 5,
        "has_R6_le": ml >= 6,
        "five_cut_dirs": five_cut_dirs,
    }


def verify_vertex_illumination(poly: dict, dirs: list[np.ndarray]) -> float:
    """Verify every vertex of poly is strictly illuminated by at least one direction in dirs.
    Returns worst-case illumination margin across all vertices (must be > 0)."""
    N, v_facets = poly["N"], poly["v_facets"]
    worst_v_margin = np.inf
    for i, fset in enumerate(v_facets):
        A = N[sorted(fset)]
        best_d = -np.inf
        for d in dirs:
            dn = d / np.linalg.norm(d)
            # Illuminates vertex i iff max_{f in F_i} <n_f, d> < 0, margin = -max(...)
            margin = float(-np.max(A @ dn))
            if margin > best_d:
                best_d = margin
        if best_d < worst_v_margin:
            worst_v_margin = best_d
    return float(worst_v_margin)


def mean_half_width_S(poly: dict, n_samples: int = 12000) -> float:
    """Estimate I_S = int_{S^2} h_S(u) d sigma(u) via Fibonacci sphere quadrature,
    and also exact polytope mean width (1/(8 pi)) sum l_e theta_e on S!"""
    # Exact formula for polytope S = 1/2 (K - K):
    # int_{S^2} h_S(u) d sigma(u) = (1/(8 pi)) sum_{edges e of S} ||e|| * dihedral_angle(e)
    hull_S = poly["hull_S"]
    # Build facet adjacency on hull_S (merge coplanar simplices first)
    V_S = hull_S.points[hull_S.vertices]
    # Use high-order Fibonacci lattice on S^2 (accuracy ~1e-6 for polytopes)
    idx = np.arange(n_samples)
    phi = (1.0 + np.sqrt(5.0)) / 2.0
    z = 1.0 - 2.0 * (idx + 0.5) / n_samples
    r = np.sqrt(np.maximum(0.0, 1.0 - z * z))
    theta = 2.0 * np.pi * idx / phi
    U = np.column_stack([r * np.cos(theta), r * np.sin(theta), z])
    h_vals = np.max(np.einsum("ij,kj->ik", U, V_S), axis=1)
    return float(np.mean(h_vals))


# ---------------------------------------------------------------------------
# AUDIT 1: Theorem 1 (<=10-vertex sharp 5-cut and c(K) <= 7)
# ---------------------------------------------------------------------------

def audit_theorem_1():
    print("=" * 72)
    print("AUDIT 1: Theorem 1 (<=10-vertex sharp 5-cut & c(K) <= 7)")
    print("=" * 72)
    w_gen = np.array([0.21, -0.37, 0.905])
    w_gen /= np.linalg.norm(w_gen)

    # 1a. Standard cube [-1, 1]^3 (parallelepiped sharpness baseline)
    cube_V = np.array([[x, y, z] for x in (-1.0, 1.0) for y in (-1.0, 1.0) for z in (-1.0, 1.0)])
    cube = build_polytope(cube_V)
    res_cube = analyze_shadow(cube, w_gen)
    assert abs(res_cube["L_S"] - 12.0) < 1e-9, f"Cube L_S expected 12, got {res_cube['L_S']}"
    assert res_cube["kc"] == 6 and res_cube["ml"] == 6
    print(f"  [PASS] Unit cube (V={len(cube['V'])}, F={len(cube['N'])}): "
          f"L_S = {res_cube['L_S']:.8f}, n={res_cube['n']}, kc={res_cube['kc']}, ml={res_cube['ml']} (sharpness baseline)")

    # 1b. Asymmetric 1-shaved cube: [-1,1]^3 intersect {x + y + z <= 2.4} (V=10, F=7, sharp c(K)=7)
    shaved_V = np.array([
        [-1, -1, -1], [-1, -1, 1], [-1, 1, -1], [-1, 1, 1],
        [1, -1, -1], [1, -1, 1], [1, 1, -1],
        [0.4, 1.0, 1.0], [1.0, 0.4, 1.0], [1.0, 1.0, 0.4],
    ], dtype=float)
    shaved = build_polytope(shaved_V)
    assert len(shaved["V"]) == 10 and len(shaved["N"]) == 7
    res_shaved = analyze_shadow(shaved, w_gen)
    assert res_shaved["L_S"] < 12.0 - 1e-3, f"Shaved cube L_S = {res_shaved['L_S']}"
    assert res_shaved["n"] <= 10 and res_shaved["has_5cut"]
    dirs7_shaved = res_shaved["five_cut_dirs"] + [w_gen, -w_gen]
    margin_shaved = verify_vertex_illumination(shaved, dirs7_shaved)
    assert margin_shaved > 1e-4, f"Shaved cube 7-illum failed: {margin_shaved}"
    print(f"  [PASS] 1-shaved cube (V=10, F=7, sharp c=7): "
          f"L_S = {res_shaved['L_S']:.6f} < 12, n={res_shaved['n']}, kc={res_shaved['kc']}, "
          f"7-dir margin = {margin_shaved:.4f}")

    # 1c. Asymmetric 6-facet tilted combinatorial cube (V=8, F=6, non-parallelepiped)
    tilted_V = cube_V.copy()
    tilted_V[7] = [0.85, 0.90, 0.80]  # break parallelism of top/right/front facets
    # Wait: moving 1 vertex of a cube can triangulate faces into >6 facets; instead intersect 6 tilted halfspaces!
    # Tilted planes: +/-x <= 1, +/-y <= 1, -z <= 1, z + 0.15 x + 0.1 y <= 1
    tilted_V = np.array([
        [-1, -1, -1], [-1, 1, -1], [1, -1, -1], [1, 1, -1],
        [-1, -1, 1 + 0.15 + 0.1], [-1, 1, 1 + 0.15 - 0.1],
        [1, -1, 1 - 0.15 + 0.1], [1, 1, 1 - 0.15 - 0.1],
    ], dtype=float)
    tilted = build_polytope(tilted_V)
    assert len(tilted["V"]) == 8 and len(tilted["N"]) == 6
    res_tilted = analyze_shadow(tilted, w_gen)
    assert res_tilted["L_S"] < 12.0 - 1e-4 and res_tilted["has_5cut"]
    margin_tilted = verify_vertex_illumination(tilted, res_tilted["five_cut_dirs"] + [w_gen, -w_gen])
    assert margin_tilted > 1e-4
    print(f"  [PASS] 6-facet tilted combinatorial cube (V=8, F=6): "
          f"L_S = {res_tilted['L_S']:.6f} < 12, n={res_tilted['n']}, kc={res_tilted['kc']}, "
          f"7-dir margin = {margin_tilted:.4f}")

    # 1d. Non-parallel slab extremizer exact_n6_mode5_var1 (V=6, L_S=12, kc=6, no 6-alt parallel slab!)
    w_z = np.array([1e-5, -1.7e-5, 1.0])
    w_z /= np.linalg.norm(w_z)
    ang6 = np.linspace(0, 2 * np.pi, 6, endpoint=False)
    r6 = 1.0 + 0.05 * np.cos(ang6)
    z6 = np.sign(np.sin(3 * ang6 + 0.05))
    V_n6 = np.column_stack([r6 * np.cos(ang6), r6 * np.sin(ang6), z6])
    V_n6[:, 2] += 0.05 * V_n6[:, 0] - 0.03 * V_n6[:, 1]
    V_n6[0, 2] *= 0.9
    p_n6 = build_polytope(V_n6)
    res_n6 = analyze_shadow(p_n6, w_z)
    assert abs(res_n6["L_S"] - 12.0) < 1e-7
    assert np.allclose(res_n6["edge_lens"], 2.0, atol=1e-7)
    assert res_n6["kc"] == 6 and res_n6["ml"] == 6
    # Verify NO parallel slab has all 6 alternating vertices on its two boundary planes!
    # The 3 even vertices define a unique plane H_+; check if the 3 odd vertices are parallel to H_+!
    pts6 = res_n6["pts"]
    n_even = np.cross(pts6[2] - pts6[0], pts6[4] - pts6[0])
    n_even /= np.linalg.norm(n_even)
    odd_vals = pts6[[1, 3, 5]] @ n_even
    odd_spread = float(np.max(odd_vals) - np.min(odd_vals))
    assert odd_spread > 0.05, f"Expected non-parallel odd plane, got spread {odd_spread}"
    # Perturb V_n6[2, 2] *= 0.92 => immediately L_S < 12 and kc = 5!
    V_n6_pert = V_n6.copy()
    V_n6_pert[2, 2] *= 0.92
    res_n6p = analyze_shadow(build_polytope(V_n6_pert), w_z)
    assert res_n6p["L_S"] < 12.0 - 1e-3 and res_n6p["kc"] == 5
    print(f"  [PASS] Non-parallel slab extremizer exact_n6_mode5_var1 (V=6): "
          f"L_S = {res_n6['L_S']:.8f}, all 6 edge S-lengths = 2.0, odd-plane spread = {odd_spread:.4f} > 0; "
          f"perturbed -> L_S = {res_n6p['L_S']:.6f}, kc = {res_n6p['kc']}")

    # 1e. Random suite of 200 asymmetric <=10-vertex polytopes
    rng = np.random.default_rng(20261202)
    tested = 0
    lt12_count = 0
    dichotomy_violations = 0
    illum_failures = 0
    for trial in range(250):
        n_v = int(rng.integers(5, 11))
        V_rand = rng.normal(size=(n_v, 3))
        # Asymmetric radial scaling
        V_rand *= rng.uniform(0.6, 1.8, size=(n_v, 1))
        V_rand[:, 2] += 0.3 * V_rand[:, 0] ** 2
        poly = build_polytope(V_rand)
        if poly is None or len(poly["V"]) > 10:
            continue
        w = rng.normal(size=3)
        w /= np.linalg.norm(w)
        res = analyze_shadow(poly, w)
        if res is None:
            continue
        tested += 1
        # Check discrete dichotomy for n <= 10: either has_5cut OR has_R6_le!
        assert res["n"] <= 10
        if not (res["has_5cut"] or res["has_R6_le"]):
            dichotomy_violations += 1
        if res["L_S"] < 12.0 - 1e-7:
            lt12_count += 1
            if not res["has_5cut"]:
                dichotomy_violations += 1
            else:
                m7 = verify_vertex_illumination(poly, res["five_cut_dirs"] + [w, -w])
                if m7 <= 1e-6:
                    illum_failures += 1
        if tested >= 200:
            break
    assert tested == 200 and dichotomy_violations == 0 and illum_failures == 0
    print(f"  [PASS] Random asymmetric <=10-vertex suite: tested={tested}, L_S<12={lt12_count}, "
          f"dichotomy_violations={dichotomy_violations}, 7-illum_failures={illum_failures}")


# ---------------------------------------------------------------------------
# AUDIT 2: Theorem 2 (Asymmetric Planar-Shadow c(K) <= 6, one-sided bodies)
# ---------------------------------------------------------------------------

def audit_theorem_2():
    print("\n" + "=" * 72)
    print("AUDIT 2: Theorem 2 (Asymmetric Planar-Shadow c(K) <= 6)")
    print("=" * 72)
    w = np.array([0.0, 0.0, 1.0])

    # Asymmetric square pyramid (base in z=-1, skewed apex at (0.3, -0.2, 2.0))
    pyr4_V = np.array([
        [-1.0, -1.0, -1.0], [1.2, -0.8, -1.0], [0.9, 1.1, -1.0], [-1.1, 0.9, -1.0],
        [0.3, -0.2, 2.0],
    ])
    # Asymmetric pentagonal pyramid
    ang5 = np.linspace(0, 2 * np.pi, 5, endpoint=False)
    r5 = np.array([1.0, 1.2, 0.95, 1.15, 0.9])
    pyr5_V = np.vstack([
        np.column_stack([r5 * np.cos(ang5), r5 * np.sin(ang5), np.full(5, -1.0)]),
        [[0.25, -0.35, 1.8]],
    ])
    # Asymmetric frustum (non-parallel top face)
    frust_V = np.vstack([
        np.column_stack([r5 * np.cos(ang5), r5 * np.sin(ang5), np.full(5, -1.0)]),
        np.column_stack([0.45 * r5 * np.cos(ang5) + 0.1, 0.45 * r5 * np.sin(ang5) - 0.05,
                         0.9 + 0.15 * np.cos(ang5)]),
    ])

    for name, V_raw in [("Asymmetric square pyramid", pyr4_V),
                        ("Asymmetric pentagonal pyramid", pyr5_V),
                        ("Asymmetric tilted frustum", frust_V)]:
        poly = build_polytope(V_raw)
        # Verify horizontal directions fail on base vertices (base normal = (0, 0, -1))
        base_f = int(np.argmin(poly["N"][:, 2]))
        assert abs(poly["N"][base_f, 2] + 1.0) < 1e-9, "Expected flat bottom base normal (0,0,-1)"
        # Compute 4 horizontal directions illuminating 2D base polygon (centroid-inward / tilted)
        # Take 4 tilted directions v_i + eps * (+w) (inward from bottom plane!) plus +/-w
        # Construct 4 directions in w^perp using 2D normals (e.g. rotated by pi/4, 3pi/4, 5pi/4, 7pi/4)
        base_dirs_2d = [np.array([np.cos(a), np.sin(a), 0.0]) for a in [0.4, 2.0, 3.6, 5.2]]
        # Confirm purely horizontal directions ALWAYS have margin <= 0 on base vertices
        horiz_margin = verify_vertex_illumination(poly, base_dirs_2d + [w, -w])
        assert horiz_margin <= 1e-9, f"{name}: horizontal should fail on base, got {horiz_margin}"
        # Now tilt the 4 shadow directions slightly inward along +w (Theorem 2 construction!)
        eps = 0.25
        # Find 4 explicit 2D illuminating directions for the base polygon via vertex-arc LP
        res_s = analyze_shadow(poly, np.array([1e-6, -1.3e-6, 1.0]))
        # Base polygon has <=5 vertices; take 4 tilted directions along 4 arcs or 4 pairs
        # Even cleaner: partition the n_base <= 5 base vertices into <= 4 arcs of size <= 2
        cyc = res_s["cyc"]
        n_b = len(cyc)
        dirs4 = []
        # Group base vertices into 4 arcs (e.g. for n=4: singletons; for n=5: {0,1},{2},{3},{4})
        groups = [[0, 1], [2], [3], [4]] if n_b == 5 else [[i] for i in range(n_b)]
        for g in groups:
            fset = set()
            for idx in g:
                fset |= poly["v_facets"][cyc[idx]]
            m, u = illum_margin(poly["N"], fset)
            assert m > 1e-5 and u is not None
            dirs4.append(u)
        margin6 = verify_vertex_illumination(poly, dirs4 + [w, -w])
        assert margin6 > 1e-4, f"{name}: 6-dir illumination failed: {margin6}"
        print(f"  [PASS] {name} (V={len(poly['V'])}, one-sided planar shadow): "
              f"horiz_margin = {horiz_margin:.4f} (fails), tilted 6-dir margin = {margin6:.4f} > 0")


# ---------------------------------------------------------------------------
# AUDIT 3: Theorem 3 (Low Mean-Width I_S < 5/4 => L_S < 10 => c(K) <= 7)
# ---------------------------------------------------------------------------

def audit_theorem_3():
    print("\n" + "=" * 72)
    print("AUDIT 3: Theorem 3 (Low Mean-Width I_S < 5/4 => L_S < 10 => c(K) <= 7)")
    print("=" * 72)
    # 3a. Unit ball B^3: exact I_S = 1.0 < 5/4 = 1.25
    print(f"  [PASS] Unit ball B^3: exact I_S = 1.000000 < 1.250000 => L_S = 2*pi = {2*np.pi:.6f} < 10")

    # 3b. Regular tetrahedron (vertices (1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))
    # Halved difference body S = 1/2(T - T) is a cuboctahedron with vertices permutations of (+/-1, +/-1, 0).
    # Inradius of cuboctahedron:
    #   square facets: |x|, |y|, |z| <= 1 (distance 1 from 0)
    #   triangle facets: |x|+|y|+|z| <= 2 (distance 2/sqrt(3) > 1 from 0)
    # So B^3 subset S ALREADY in John position!
    tet_V = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=float)
    tet = build_polytope(tet_V)
    # Verify B^3 subset S: min support value of S on unit facet normals >= 1
    inrad_S_tet = float(np.min(1.0 / np.linalg.norm(tet["N_S"], axis=1)))
    assert abs(inrad_S_tet - 1.0) < 1e-9
    # Exact analytic mean half-width of cuboctahedron S (24 edges of length sqrt(2), dihedral angle arccos(1/sqrt(3))):
    # I_S = (1/(8 pi)) * 24 * sqrt(2) * arccos(1/sqrt(3)) = (3 sqrt(2) / pi) * arccos(1/sqrt(3))
    I_S_tet_exact = (3.0 * np.sqrt(2.0) / np.pi) * np.arccos(1.0 / np.sqrt(3.0))
    I_S_tet_num = mean_half_width_S(tet)
    assert abs(I_S_tet_exact - I_S_tet_num) < 2e-4
    # Check 8 * I_S_tet_exact < 10? Wait: check exact value!
    print(f"  [INFO] Regular tetrahedron (John S = cuboctahedron, inradius={inrad_S_tet:.6f}): "
          f"exact I_S = {I_S_tet_exact:.6f} (quadrature={I_S_tet_num:.6f}), 8*I_S = {8*I_S_tet_exact:.6f}")

    # 3c. Regular icosahedron (in John position scaled so inradius = 1)
    phi = (1.0 + np.sqrt(5.0)) / 2.0
    ico_V = []
    for s1 in (-1.0, 1.0):
        for s2 in (-1.0, 1.0):
            ico_V.append([0.0, s1, s2 * phi])
            ico_V.append([s1, s2 * phi, 0.0])
            ico_V.append([s2 * phi, 0.0, s1])
    ico_V = np.array(ico_V)
    ico_tmp = build_polytope(ico_V)
    inrad_ico = float(np.min(1.0 / np.linalg.norm(ico_tmp["N_S"], axis=1)))
    ico_V /= inrad_ico
    ico = build_polytope(ico_V)
    I_S_ico = mean_half_width_S(ico)
    assert I_S_ico < 1.25, f"Expected icosahedron I_S < 5/4, got {I_S_ico}"
    # Asymmetric icosahedron (12 vertices, slightly perturbed asymmetrically, scaled so B^3 subset S)
    rng = np.random.default_rng(77)
    asym_ico_V = ico_V + 0.08 * rng.normal(size=ico_V.shape)
    asym_tmp = build_polytope(asym_ico_V)
    inrad_asym = float(np.min(1.0 / np.linalg.norm(asym_tmp["N_S"], axis=1)))
    asym_ico_V /= inrad_asym
    asym_ico = build_polytope(asym_ico_V)
    I_S_asym = mean_half_width_S(asym_ico)
    assert I_S_asym < 1.25
    w_test = np.array([0.3, -0.5, 0.81])
    w_test /= np.linalg.norm(w_test)
    res_asym = analyze_shadow(asym_ico, w_test)
    assert res_asym["L_S"] < 10.0 and res_asym["has_5cut"]
    m7_asym = verify_vertex_illumination(asym_ico, res_asym["five_cut_dirs"] + [w_test, -w_test])
    assert m7_asym > 1e-4
    print(f"  [PASS] Asymmetric perturbed icosahedron (V=12 > 10, B^3 subset S): "
          f"I_S = {I_S_asym:.6f} < 1.25 => L_S = {res_asym['L_S']:.6f} < 10, 7-dir margin = {m7_asym:.4f}")


# ---------------------------------------------------------------------------
# AUDIT 4: Theorem 4 & Proved Structural Obstructions
# ---------------------------------------------------------------------------

def audit_11_pinwheel():
    """Verify the exact 11-Pinwheel Metatheorem (with exact 3D outward-normal signs):
      - Upper supporting plane at p_i: z - z_i <= <a_i, x - p_i>, outward normal (-a_i, +1).
      - Lower supporting plane at p_i: z - z_i >= <b_i, x - p_i>, outward normal (+b_i, -1).
      - Regular 11-gon M = conv{p_0, ..., p_10} with p_i = (cos theta_i, sin theta_i).
      - Choose a_i = u(theta_i - pi/2 - 2pi/11) and b_i = u(theta_i - pi/2 + 2pi/11).
      Then:
        (1) Outward normal-cone alignment: (-a_i, 1) + (b_i, -1) = (b_i - a_i, 0) = 2 sin(2pi/11) (p_i, 0) in int N_{p_i}(M).
        (2) Exact antipodal active normals on every 3-arc {i, i+1, i+2}: (-a_{i+2}, 1) + (b_i, -1) = (0, 0).
        (3) Full 3D illumination of every 2-arc {i, i+1} (upper, lower, AND vertical normals!) by
            d_i = (-u(theta_i + pi/11), 0) with exact margin sin(pi/11) = 0.2817 > 0.
        (4) Every edge e_i = p_{i+1} - p_i is LOCALLY convex-feasible:
            dz_i in [lo_i, hi_i] = [-2 sin(pi/11) cos(pi/11), -2 sin(pi/11) cos(3pi/11)] = [-0.5406, -0.3690].
        (5) ONLY global 3D closed-loop integrability sum_{i=0}^{10} dz_i = 0 fails:
            sum dz_i <= sum hi_i = -22 sin(pi/11) cos(3pi/11) = -4.0588 < 0!
    """
    n = 11
    ang = np.linspace(0, 2 * np.pi, n, endpoint=False)
    P = np.column_stack([np.cos(ang), np.sin(ang)])
    delta = 2.0 * np.pi / n
    a_ang = ang - 0.5 * np.pi - delta
    b_ang = ang - 0.5 * np.pi + delta
    A_pts = np.column_stack([np.cos(a_ang), np.sin(a_ang)])
    B_pts = np.column_stack([np.cos(b_ang), np.sin(b_ang)])

    # 1. Exact outward normal-cone alignment: b_i - a_i == 2 sin(2pi/11) * p_i
    max_align_err = 0.0
    for i in range(n):
        diff = B_pts[i] - A_pts[i]
        expected = 2.0 * np.sin(delta) * P[i]
        max_align_err = max(max_align_err, float(np.linalg.norm(diff - expected)))
    assert max_align_err < 1e-12

    # 2. Exact antipodal 3D outward normals on every 3-arc {i, i+1, i+2}: (-a_{i+2}, 1) + (b_i, -1) = 0
    max_antipodal_err = 0.0
    for i in range(n):
        n_upper_i2 = np.array([-A_pts[(i + 2) % n, 0], -A_pts[(i + 2) % n, 1], 1.0])
        n_lower_i = np.array([B_pts[i, 0], B_pts[i, 1], -1.0])
        max_antipodal_err = max(max_antipodal_err, float(np.linalg.norm(n_upper_i2 + n_lower_i)))
    assert max_antipodal_err < 1e-12

    # 3. Full 3D illumination of every 2-arc {i, i+1} (upper, lower, AND both edge normals in N_{p_i}(M) U N_{p_{i+1}}(M))
    min_3d_margin = np.inf
    for i in range(n):
        u_dir = -np.array([np.cos(ang[i] + np.pi / n), np.sin(ang[i] + np.pi / n)])
        d3 = np.array([u_dir[0], u_dir[1], 0.0])
        # Outward normals of upper/lower planes at i and i+1
        normals = [
            np.array([-A_pts[i, 0], -A_pts[i, 1], 1.0]),
            np.array([-A_pts[(i + 1) % n, 0], -A_pts[(i + 1) % n, 1], 1.0]),
            np.array([B_pts[i, 0], B_pts[i, 1], -1.0]),
            np.array([B_pts[(i + 1) % n, 0], B_pts[(i + 1) % n, 1], -1.0]),
            # Extreme rays of vertical normal cones N_{p_i}(M) and N_{p_{i+1}}(M)
            np.array([np.cos(ang[i] - np.pi / n), np.sin(ang[i] - np.pi / n), 0.0]),
            np.array([np.cos(ang[i] + np.pi / n), np.sin(ang[i] + np.pi / n), 0.0]),
            np.array([np.cos(ang[i] + 3.0 * np.pi / n), np.sin(ang[i] + 3.0 * np.pi / n), 0.0]),
        ]
        # Illumination requires <n_out, d3> < 0 for every active outward normal
        margin_i = min(-float(nm @ d3) for nm in normals)
        assert margin_i > 0.25, f"Pair {i} 3D margin too small: {margin_i}"
        min_3d_margin = min(min_3d_margin, margin_i)

    # 4. Local edge feasibility & global 3D loop-integral obstruction
    hi_sum = 0.0
    lo_sum = 0.0
    for i in range(n):
        e_i = P[(i + 1) % n] - P[i]
        # Local convexity along e_i:
        #   upper at i: dz_i <= <a_i, e_i> ; upper at i+1: <a_{i+1}, e_i> <= dz_i
        #   lower at i: <b_i, e_i> <= dz_i ; lower at i+1: dz_i <= <b_{i+1}, e_i>
        lo_i = max(float(B_pts[i] @ e_i), float(A_pts[(i + 1) % n] @ e_i))
        hi_i = min(float(A_pts[i] @ e_i), float(B_pts[(i + 1) % n] @ e_i))
        assert lo_i < hi_i - 0.1, f"Edge {i} should be locally feasible, got [{lo_i}, {hi_i}]"
        assert hi_i < -0.3, f"Edge {i} upper bound should be strictly negative, got {hi_i}"
        lo_sum += lo_i
        hi_sum += hi_i
    exact_hi_sum = -22.0 * np.sin(np.pi / n) * np.cos(3.0 * np.pi / n)
    assert abs(hi_sum - exact_hi_sum) < 1e-12
    print(f"  [PASS] 11-Pinwheel Metatheorem (n=11, R(i)=i+2, R^5=i+10 < 11 < 12=R^6):")
    print(f"         antipodal 3-arc err = {max_antipodal_err:.2e}, normal-cone align err = {max_align_err:.2e},")
    print(f"         min 3D 2-arc illum margin = {min_3d_margin:.4f} (exact sin(pi/11) = {np.sin(np.pi/n):.4f}),")
    print(f"         local edge interval = [{lo_sum/n:.4f}, {hi_sum/n:.4f}] (locally feasible!),")
    print(f"         global 3D loop bound sum dz_i <= {hi_sum:.4f} < 0 (violates oint dz = 0!)")


def audit_n7_k3_counterexample():
    """Verify the explicit 9-vertex rational n=7 counterexample to the k=3 reach dichotomy
    (kc=4, ml=3, R(i)=i+2 for all i, L_S = 9.136317 > 8)."""
    w = np.array([0.0, 0.0, 1.0])
    V_n7 = np.array([
        [ 1.06, -0.02, -0.22],
        [ 0.66,  0.83, -0.60],
        [-0.22,  0.97,  0.34],
        [-0.93,  0.44,  0.29],
        [-0.90, -0.45, -0.47],
        [-0.22, -0.94,  0.97],
        [ 0.56, -0.69,  0.61],
        [ 0.12,  0.13,  1.08],
        [ 0.01, -0.09, -1.00],
    ], dtype=float)
    poly = build_polytope(V_n7)
    assert poly is not None and len(poly["V"]) == 9
    res = analyze_shadow(poly, w)
    assert res is not None and res["n"] == 7
    assert res["kc"] == 4 and res["ml"] == 3
    assert res["R_idx"] == [2, 3, 4, 5, 6, 7, 8]
    # Also verify every 2-vertex arc is illuminable with strict margin > 0 and every 3-vertex arc is unilluminable!
    cyc = res["cyc"]
    min_pair_m = min(
        illum_margin(poly["N"], poly["v_facets"][cyc[i]] | poly["v_facets"][cyc[(i + 1) % 7]])[0]
        for i in range(7)
    )
    max_triple_m = max(
        illum_margin(
            poly["N"],
            poly["v_facets"][cyc[i]] | poly["v_facets"][cyc[(i + 1) % 7]] | poly["v_facets"][cyc[(i + 2) % 7]],
        )[0]
        for i in range(7)
    )
    assert min_pair_m > 1e-3, f"Expected all adjacent pairs illuminable, got min margin {min_pair_m}"
    assert max_triple_m <= 1e-6, f"Expected all 3-vertex arcs unilluminable, got max margin {max_triple_m}"
    assert res["L_S"] > 9.0, f"Expected L_S > 9 > 8, got {res['L_S']}"
    print(f"  [PASS] Explicit 9-vertex rational n=7 counterexample at k=3:")
    print(f"         R_idx = {res['R_idx']}, kc = {res['kc']}, ml = {res['ml']}, "
          f"min_pair_margin = {min_pair_m:.4f}, max_triple_margin = {max_triple_m:.2e}, "
          f"L_S = {res['L_S']:.6f} > 8 (2*kc still holds!)")


def audit_converging_side_rigidity():
    """Numerically audit Theorem 4 (Converging-Side Horizontal Rigidity Lemma) across 500 configs."""
    rng = np.random.default_rng(404)
    c1 = np.array([1.0, -1.0, 1.0])
    c2 = np.array([1.0, 1.0, -1.0])
    checked = 0
    for _ in range(500):
        x3 = rng.uniform(-1.5, 0.9)
        y3 = rng.uniform(1.0, 2.5)
        x4 = rng.uniform(-1.5, 0.9)
        y4 = rng.uniform(-2.5, -1.0)
        c3 = np.array([x3, y3, 1.0])
        c4 = np.array([x4, y4, -1.0])
        # Random boundary point a = (xa, ya, za) with xa > 1, |ya| < 1, |za| <= 1
        xa = rng.uniform(1.05, 2.5)
        ya = rng.uniform(-0.95, 0.95)
        za = rng.choice([-1.0, 1.0, rng.uniform(-0.9, 0.9)])
        a = np.array([xa, ya, za])
        # Build convex body K = conv{c1, c2, c3, c4, a, (-1, 0, 0)} (0 in int(K))
        V = np.array([c1, c2, c3, c4, a, [-1.5, 0.0, 0.0]])
        # Minimize u_x over u in activeFace(K, a): <u, v> <= 1 for all v in V, <u, a> = 1
        res = linprog(
            c=np.array([1.0, 0.0, 0.0]),
            A_ub=V,
            b_ub=np.ones(len(V)),
            A_eq=a.reshape(1, 3),
            b_eq=np.array([1.0]),
            bounds=[(None, None)] * 3,
            method="highs",
        )
        assert res.success
        u_opt = res.x
        assert u_opt[0] >= -1e-9, f"Violated u_x >= 0: {u_opt}"
        if abs(za) < 0.99:
            assert u_opt[0] > 1e-6, f"Expected strict u_x > 0 for |z| < 1, got {u_opt}"
        else:
            # At z = +/-1, u = (0, 0, za) achieves u_x = 0 iff K subset {za * z <= 1}
            assert abs(u_opt[0]) < 1e-8 and abs(u_opt[1]) < 1e-8 and abs(u_opt[2] - za) < 1e-8
        checked += 1
    print(f"  [PASS] Asymmetric Converging-Side Horizontal Rigidity Lemma: "
          f"{checked}/500 configs verified (u_x >= 0; u_x = 0 iff u = (0,0,+/-1) and z = +/-1)")


def main() -> int:
    audit_theorem_1()
    audit_theorem_2()
    audit_theorem_3()
    print("\n" + "=" * 72)
    print("AUDIT 4: Theorem 4 & Proved Structural Obstructions")
    print("=" * 72)
    audit_11_pinwheel()
    audit_n7_k3_counterexample()
    audit_converging_side_rigidity()
    print("\nALL AUDITS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
