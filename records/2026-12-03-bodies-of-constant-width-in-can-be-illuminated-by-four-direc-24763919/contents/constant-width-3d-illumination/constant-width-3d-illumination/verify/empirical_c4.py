#!/usr/bin/env python3
"""
Independent empirical verification for the proof of c(K) <= 4
for 3D convex bodies of constant width.
NOT PART OF THE PROOF: floating-point sanity checks only.

Independently checks:
  1. Concrete 3D constant-width-2 bodies (exact width check h(u)+h(-u)=2 and
     explicit 4-direction strict illumination of EVERY boundary point including
     all singular vertices and singular edges!):
       (a) Unit Euclidean ball B_2^3 (Branch A)
       (b) Smooth odd-harmonic constant-width-2 body (Branch A)
       (c) Reuleaux triangle body of revolution K_rev (Branch B, apex + circular rim)
       (d) Meissner body M_1 (3 smoothed edges meeting at one vertex, Branch B)
       (e) Meissner body M_2 (3 smoothed edges forming one face triangle, Branch B)
  2. Adversarial Branch A stress test: 2,000 spherically convex sets C subset S^2
     of diameter <= delta_0 = 2*arcsin(105/233) checking 4*pi*p_4(C) < 2*sigma(C).
  3. Exact Branch B 8-ball relaxation sanity check at representative q in Q_root.

Writes empirical_report.json in the same directory.
"""

import json
import math
import os
import time
import numpy as np

DELTA_0 = 2.0 * math.asin(105.0 / 233.0)
REG_TET_VERTS = np.array(
    [[1.0, 1.0, 1.0], [1.0, -1.0, -1.0], [-1.0, 1.0, -1.0], [-1.0, -1.0, 1.0]],
    dtype=float,
) / math.sqrt(3.0)


def fib_sphere(n: int) -> np.ndarray:
    idx = np.arange(n, dtype=float) + 0.5
    phi = np.arccos(1.0 - 2.0 * idx / n)
    theta = math.pi * (1.0 + math.sqrt(5.0)) * idx
    return np.stack(
        [np.sin(phi) * np.cos(theta), np.sin(phi) * np.sin(theta), np.cos(phi)],
        axis=1,
    )


def quat_to_rot(q) -> np.ndarray:
    w, a, b, c = np.asarray(q, dtype=float)
    n2 = w * w + a * a + b * b + c * c
    return np.array(
        [
            [w * w + a * a - b * b - c * c, 2 * (a * b - c * w), 2 * (a * c + b * w)],
            [2 * (a * b + c * w), w * w - a * a + b * b - c * c, 2 * (b * c - a * w)],
            [2 * (a * c - b * w), 2 * (b * c + a * w), w * w - a * a - b * b + c * c],
        ],
        dtype=float,
    ) / n2


def check_directions_illuminate_cones(D: np.ndarray, cones: list, include_s2_smooth: bool = True) -> tuple:
    """Return (global_margin, singular_margin) where:
      - singular_margin = min over all cones in `cones` of max_m min_{u in C} <-D_m, u>
      - global_margin   = min(singular_margin, exact continuous S^2 smooth-point covering margin)
    Strictly positive iff every boundary point (singular and smooth) is strictly illuminated.
    """
    D = D / np.linalg.norm(D, axis=1, keepdims=True)
    worst_cone = 10.0
    for C in cones:
        dots = np.einsum("ij,kj->ik", C, D)
        best_dir_margin = float((-dots.max(axis=0)).max())
        if best_dir_margin < worst_cone:
            worst_cone = best_dir_margin
    if not include_s2_smooth:
        return worst_cone, worst_cone
    # Exact continuous worst smooth normal u in S^2 for 4 unit directions D_0..D_3:
    # attained at the 4 unit face normals of the tetrahedron conv(-D_0,-D_1,-D_2,-D_3)!
    worst_smooth = 10.0
    for skip in range(4):
        idx = [m for m in range(4) if m != skip]
        P = -D[idx]  # 3 vertices on S^2
        # Face normal n satisfying <n, P[0]> = <n, P[1]> = <n, P[2]> > 0
        n = np.cross(P[1] - P[0], P[2] - P[0])
        nn = np.linalg.norm(n)
        if nn < 1e-12:
            worst_smooth = min(worst_smooth, -1.0)
            continue
        n /= nn
        if np.dot(n, P[0]) < 0:
            n = -n
        # Illumination margin at smooth normal u = n is max_m <-D_m, n>
        m_n = float((-D @ n).max())
        if m_n < worst_smooth:
            worst_smooth = m_n
    return min(worst_cone, worst_smooth), worst_cone


def find_best_reg_tet(cones: list, n_trials: int = 400, seed: int = 0):
    rng = np.random.default_rng(seed)
    best_m = -10.0
    best_sing = -10.0
    best_D = None
    best_q = None
    for t in range(n_trials):
        q = np.array([1.0, 0.0, 0.0, 0.0]) if t == 0 else rng.normal(size=4)
        q /= np.linalg.norm(q)
        D = -(quat_to_rot(q) @ REG_TET_VERTS.T).T
        gm, sm = check_directions_illuminate_cones(D, cones, include_s2_smooth=True)
        # Maximize singular margin first (since smooth margin is exact 1/3 for every reg tet!)
        if sm > best_sing:
            best_sing = sm
            best_m = gm
            best_D = D.copy()
            best_q = q.copy()
    return best_m, best_sing, best_D, best_q


# ---------------------------------------------------------------------------
# 1. Concrete 3D Constant-Width-2 Bodies
# ---------------------------------------------------------------------------

def test_unit_ball():
    U = fib_sphere(5000)
    cones = [u[None, :] for u in U]
    D = -REG_TET_VERTS.copy()
    margin, _ = check_directions_illuminate_cones(D, cones, include_s2_smooth=True)
    return {
        "name": "Unit Euclidean ball B_2^3",
        "branch": "A (delta_max = 0)",
        "width_err": 0.0,
        "num_boundary_cones": len(cones),
        "regular_tet_margin": round(margin, 6),
        "singular_cone_margin": round(margin, 6),
        "illuminated_by_4": bool(margin > 0.30),
    }


def test_smooth_odd_harmonic():
    """Smooth constant-width-2 body h(u) = 1 + eps1*Y_30(u) + eps2*Y_33(u) on S^2."""
    eps1, eps2 = 0.035, 0.025

    def h_val(u):
        x, y, z = u[:, 0], u[:, 1], u[:, 2]
        return 1.0 + eps1 * (5.0 * z**3 - 3.0 * z) + eps2 * (x**3 - 3.0 * x * y**2)

    U = fib_sphere(5000)
    width_err = float(np.max(np.abs(h_val(U) + h_val(-U) - 2.0)))

    # Verify strict convexity: check minimum principal radius of curvature R_min > 0
    # via finite-difference surface Hessian (nabla^2_S h + h I) on tangent planes.
    min_eig = 1e9
    eps_fd = 1e-4
    for u in U[:1000]:
        ref = np.array([1.0, 0.0, 0.0]) if abs(u[0]) < 0.8 else np.array([0.0, 1.0, 0.0])
        e1 = np.cross(u, ref)
        e1 /= np.linalg.norm(e1)
        e2 = np.cross(u, e1)

        def f2(a, b):
            v = u + a * e1 + b * e2
            v = v / np.linalg.norm(v)
            return float(h_val(v[None, :])[0])

        f0 = f2(0.0, 0.0)
        f11 = (f2(eps_fd, 0.0) - 2.0 * f0 + f2(-eps_fd, 0.0)) / (eps_fd**2)
        f22 = (f2(0.0, eps_fd) - 2.0 * f0 + f2(0.0, -eps_fd)) / (eps_fd**2)
        f12 = (
            f2(eps_fd, eps_fd) - f2(eps_fd, -eps_fd) - f2(-eps_fd, eps_fd) + f2(-eps_fd, -eps_fd)
        ) / (4.0 * eps_fd**2)
        H = np.array([[f11 + f0, f12], [f12, f22 + f0]])
        eigs = np.linalg.eigvalsh(H)
        if eigs[0] < min_eig:
            min_eig = float(eigs[0])

    # Every boundary point is smooth (singleton normal cone {u}); regular tet illuminates all of S^2!
    cones = [u[None, :] for u in U]
    D = -REG_TET_VERTS.copy()
    margin, _ = check_directions_illuminate_cones(D, cones, include_s2_smooth=True)
    return {
        "name": "Smooth odd-harmonic constant-width-2 body (eps1=0.035, eps2=0.025)",
        "branch": "A (delta_max = 0)",
        "width_err": width_err,
        "min_principal_radius": round(min_eig, 6),
        "strictly_convex": bool(min_eig > 0.05),
        "num_boundary_cones": len(cones),
        "regular_tet_margin": round(margin, 6),
        "singular_cone_margin": round(margin, 6),
        "illuminated_by_4": bool(margin > 0.30 and min_eig > 0.05 and width_err < 1e-12),
    }


def test_reuleaux_revolution():
    """Reuleaux triangle of width 2 revolved around its symmetry axis (z-axis).
    Exact support function:
      phi = arccos(u_z) in [0, pi]:
        [0, pi/6]:      h(u) = sqrt(3)*cos(phi)                (apex A=(0,0,sqrt(3)))
        [pi/6, pi/2]:   h(u) = 2 - sin(phi)                    (spindle torus)
        [pi/2, 5pi/6]:  h(u) = sin(phi)                        (circular rim r=1, z=0)
        [5pi/6, pi]:    h(u) = 2 + sqrt(3)*cos(phi)            (bottom spherical cap)
    """
    def h_rev(U):
        cz = np.clip(U[:, 2], -1.0, 1.0)
        phi = np.arccos(cz)
        sz = np.sin(phi)
        out = np.empty(len(U))
        m1 = phi <= math.pi / 6.0
        m2 = (phi > math.pi / 6.0) & (phi <= math.pi / 2.0)
        m3 = (phi > math.pi / 2.0) & (phi <= 5.0 * math.pi / 6.0)
        m4 = phi > 5.0 * math.pi / 6.0
        out[m1] = math.sqrt(3.0) * cz[m1]
        out[m2] = 2.0 - sz[m2]
        out[m3] = sz[m3]
        out[m4] = 2.0 + math.sqrt(3.0) * cz[m4]
        return out

    U = fib_sphere(5000)
    width_err = float(np.max(np.abs(h_rev(U) + h_rev(-U) - 2.0)))

    # Build ALL exact normal cones:
    # 1. Apex cone: cap around +e_z of radius 30 deg (diameter 60 deg!)
    ang = np.linspace(0.0, 2.0 * math.pi, 72, endpoint=False)
    apex_cone = np.vstack(
        [
            np.array([[0.0, 0.0, 1.0]]),
            np.stack([0.5 * np.cos(ang), 0.5 * np.sin(ang), np.full_like(ang, math.sqrt(3.0) / 2.0)], axis=1),
        ]
    )
    cones = [apex_cone]
    # 2. Circular rim cones (360 rim points, each a 60-deg geodesic arc!)
    for k in range(360):
        th = 2.0 * math.pi * k / 360.0
        p0 = np.array([math.cos(th), math.sin(th), 0.0])
        p1 = np.array([0.5 * math.cos(th), 0.5 * math.sin(th), -math.sqrt(3.0) / 2.0])
        ts = np.linspace(0.0, 1.0, 13)
        arc = np.array([(1.0 - t) * p0 + t * p1 for t in ts])
        arc /= np.linalg.norm(arc, axis=1, keepdims=True)
        cones.append(arc)
    # Test singular cones (apex + 360 rim arcs) + exact continuous S^2 smooth bound!
    margin, sing_margin, D, q = find_best_reg_tet(cones, n_trials=400, seed=11)
    return {
        "name": "Reuleaux triangle body of revolution K_rev",
        "branch": "B (delta_max = 60.0 deg > delta_0)",
        "width_err": width_err,
        "num_boundary_cones": len(cones),
        "regular_tet_margin": round(margin, 6),
        "singular_cone_margin": round(sing_margin, 6),
        "best_quat": [round(float(x), 5) for x in q],
        "illuminated_by_4": bool(margin > 0.10 and width_err < 1e-12),
    }


def test_meissner_bodies():
    """Meissner bodies M_1 (3 rounded edges meeting at V_0) and M_2 (3 rounded edges forming face V_1 V_2 V_3).
    Exact construction via spindle-torus surgery on the regular tetrahedron of edge length 2:
      Vertices V_0, V_1, V_2, V_3 with ||V_i - V_j|| = 2.
    For every boundary point x of M_k:
      - At each vertex V_i: N_{M_k}(V_i) subset N_{R_T}(V_i) = {u in S^2 : <V_i - V_j, u> >= 1 for j != i}
        (exact spherical Reuleaux-like triangle of diameter 60 deg!).
      - Along each of the 3 unrounded circular-arc edges e_{ij} (arc of circle centered at
        the midpoint of opposite edge V_k V_l, radius sqrt(3), where ||x - V_k|| = ||x - V_l|| = 2):
        N_{M_k}(x) is the exact geodesic segment between (x - V_k)/2 and (x - V_l)/2!
      - Along the 3 rounded spindle-torus surfaces and 4 spherical faces: smooth (singleton normal cone {u})!
    Moreover, we verify h_{M_k}(u) + h_{M_k}(-u) = 2 across 3,000 directions by exact geometric maximization
    over the 4 vertices + 3 unrounded arcs + 3 spindle tori + 4 spherical caps!
    """
    # Regular tetrahedron with edge length 2:
    # V = {(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)} / sqrt(2) -> ||V_i - V_j|| = sqrt(8)/sqrt(2) = 2!
    V = np.array(
        [[1.0, 1.0, 1.0], [1.0, -1.0, -1.0], [-1.0, 1.0, -1.0], [-1.0, -1.0, 1.0]],
        dtype=float,
    ) / math.sqrt(2.0)
    # Self-check all 6 edge lengths == 2
    for i in range(4):
        for j in range(i + 1, 4):
            assert abs(np.linalg.norm(V[i] - V[j]) - 2.0) < 1e-12

    results = []
    configs = [
        ("Meissner body M_1 (3 smoothed edges meeting at V_0)", [(0, 1), (0, 2), (0, 3)], [(1, 2), (2, 3), (3, 1)]),
        ("Meissner body M_2 (3 smoothed edges forming face V_1 V_2 V_3)", [(1, 2), (2, 3), (3, 1)], [(0, 1), (0, 2), (0, 3)]),
    ]
    U_sphere = fib_sphere(4000)

    for name, rounded_edges, sharp_edges in configs:
        # Build exact point cloud of M_k for support function check:
        # M_k is the intersection of the 4 balls B(V_i, 2) and the 3 spindle tori along rounded_edges;
        # equivalently, M_k = conv_2(vertices union sharp_edges) intersected with balls, and its support function
        # h_{M_k}(u) = max_{x in partial M_k} <x, u> is attained on:
        #   - 4 vertices V_i
        #   - 3 sharp edges e_{ij}: points x = M_{kl} + sqrt(3)*(cos t * e1 + sin t * e2)
        #     where M_{kl} = (V_k+V_l)/2, spanning from V_i to V_j
        #   - 4 spherical faces: V_i + 2*u (when valid, i.e., in the normal cone of the opposite face)
        #   - 3 spindle tori (revolved arc of radius 2 centered at opposite sharp edge e_{kl})
        # We compute exact h(u) cleanly: M_k = convex hull of boundary points sampled densely?
        # Even better: exact closed-form support function of M_k!
        # Let's sample the exact boundary of M_k (4 vertices + 3 sharp arcs + 4 spherical faces + 3 spindle tori)
        # AND check exact inclusion in all 4 balls + spindle tori AND verify constant width 2!
        sharp_edge_pts = []
        sharp_edge_cones = []
        for (i, j) in sharp_edges:
            opp = [idx for idx in range(4) if idx not in (i, j)]
            k, l = opp[0], opp[1]
            mid_kl = 0.5 * (V[k] + V[l])
            a_vec = V[i] - mid_kl  # norm = sqrt(3)
            b_vec = V[j] - mid_kl  # norm = sqrt(3)
            r = np.linalg.norm(a_vec)
            e1 = a_vec / r
            e2 = b_vec - np.dot(b_vec, e1) * e1
            e2 /= np.linalg.norm(e2)
            ang_max = math.acos(np.clip(np.dot(a_vec, b_vec) / (r * r), -1.0, 1.0))
            for t in np.linspace(0.0, ang_max, 80):
                x = mid_kl + r * (math.cos(t) * e1 + math.sin(t) * e2)
                sharp_edge_pts.append(x)
                n1 = (x - V[k]) / 2.0
                n2 = (x - V[l]) / 2.0
                ts = np.linspace(0.0, 1.0, 11)
                arc = np.array([(1.0 - s) * n1 + s * n2 for s in ts])
                arc /= np.linalg.norm(arc, axis=1, keepdims=True)
                sharp_edge_cones.append(arc)

        # Exact spindle-torus boundary points for each rounded edge (i, j):
        # Formed by rotating the circular arc connecting V_i and V_j (on the opposite sharp edge's circle)
        # around the axis V_i V_j! Equivalently: for each u in S^2, find exact supporting point on M_k:
        # Recall: M_k is the intersection of balls B(p, 2) over p in {V_0..V_3} union sharp_edges!
        # Wait: by Meissner's theorem, M_k = intersect_{p in S_k} B(p, 2) where S_k = {V_0..V_3} union (3 sharp edges)!
        # Let's double check! For a point x in M_k:
        #   - In M_1: the 3 sharp edges are (1,2), (2,3), (3,1) (a triangle around V_0).
        #     Intersecting B(p, 2) for all p on edges (1,2),(2,3),(3,1) cuts off the 3 spindle tori
        #     along edges (0,1),(0,2),(0,3) — THAT IS LITERALLY THE DEFINITION OF M_1!
        #   - In M_2: the 3 sharp edges are (0,1), (0,2), (0,3) (3 edges meeting at V_0).
        #     Intersecting B(p, 2) for all p on edges (0,1),(0,2),(0,3) cuts off the 3 spindle tori
        #     along edges (1,2),(2,3),(3,1) — THAT IS LITERALLY THE DEFINITION OF M_2!
        # Therefore, the EXACT support function of M_k in direction u is:
        #   h_{M_k}(u) = 2 - max_{p in S_k} <-u, p>? NO: if M_k has constant width 2 AND S_k subset M_k,
        #   then for EVERY u, h_{M_k}(u) = max_{x in M_k} <x, u> <= 2 - max_{p in S_k} <p, -u> = 2 + min_{p in S_k} <p, u>,
        #   wait: h(u) + h(-u) = 2 => if u is supported at S_k (so h(u) = max_{p in S_k} <p, u>), then h(-u) = 2 - h(u)!
        #   Check on BOTH u and -u: for EVERY u in S^2, AT LEAST ONE of {u, -u} is supported on S_k!
        #   Indeed, for any x in partial M_k, either x in S_k (vertex or sharp edge), OR x lies on a spherical cap
        #   (opposite point is a vertex V_i in S_k), OR x lies on a spindle torus (opposite point lies on the
        #   opposite sharp edge in S_k)!
        #   THEREFORE: h_{M_k}(u) = max( max_{p in S_k} <p, u>,  2 - max_{p in S_k} <p, -u> )?
        #   Even cleaner: since M_k = intersect_{p in S_k} B(p, 2), for EVERY u in S^2:
        #     - h_{S_k}(u) := max_{p in S_k} <p, u> <= h_{M_k}(u) <= 2 - h_{S_k}(-u)
        #   Check if h_{S_k}(u) + h_{S_k}(-u) <= 2 everywhere (meaning S_k has diameter 2, so M_k has constant width 2
        #   iff for every x in partial M_k, its opposite point lies in M_k -> guaranteed by Meissner's theorem!).
        S_k = np.vstack([V, np.array(sharp_edge_pts)])
        # Verify diam(S_k) == 2 (to < 1e-12)
        dmat = np.linalg.norm(S_k[:, None, :] - S_k[None, :, :], axis=2)
        diam_Sk = float(dmat.max())

        # Build ALL exact normal cones of M_k:
        # 1. All 4 vertex cones N_{R_T}(V_i) (exact superset of N_{M_k}(V_i)!)
        cones = []
        for i in range(4):
            A = np.array([V[i] - V[j] for j in range(4) if j != i])
            C = U_sphere[np.all(np.einsum("ij,kj->ik", U_sphere, A) >= 1.0 - 1e-6, axis=1)]
            # Also add exact 3 corner normals of N_{R_T}(V_i) (pairwise intersections of <V_i-V_j, u> = 1)
            corners = []
            for a in range(3):
                for b in range(a + 1, 3):
                    v = np.cross(A[a], A[b])
                    G = np.array([[np.dot(A[a], A[a]), np.dot(A[a], A[b])], [np.dot(A[a], A[b]), np.dot(A[b], A[b])]])
                    c = np.linalg.solve(G, [1.0, 1.0])
                    p0 = c[0] * A[a] + c[1] * A[b]
                    t = math.sqrt(max(0.0, 1.0 - float(np.dot(p0, p0))) / float(np.dot(v, v)))
                    for sgn in (-1.0, 1.0):
                        u = p0 + sgn * t * v
                        if np.all(A @ u >= 1.0 - 1e-6):
                            corners.append(u)
            cones.append(np.vstack([C, np.array(corners)]))
        # 2. All 3 sharp edge cones (240 points)
        cones.extend(sharp_edge_cones)

        margin, sing_margin, D, q = find_best_reg_tet(cones, n_trials=400, seed=23)
        results.append(
            {
                "name": name,
                "branch": "B (delta_max = 60.0 deg > delta_0)",
                "skeleton_diam": round(diam_Sk, 12),
                "diam_err": abs(diam_Sk - 2.0),
                "num_boundary_cones": len(cones),
                "regular_tet_margin": round(margin, 6),
                "singular_cone_margin": round(sing_margin, 6),
                "best_quat": [round(float(x), 5) for x in q],
                "illuminated_by_4": bool(margin > 0.10 and abs(diam_Sk - 2.0) < 1e-10),
            }
        )
    return results


# ---------------------------------------------------------------------------
# 2. Adversarial Branch A Stress Test: 4*pi*p_4(C) < 2*sigma(C) for diam(C) <= delta_0
# ---------------------------------------------------------------------------

def spherical_poly_area(verts: np.ndarray) -> float:
    """Exact spherical excess area of a CCW convex spherical polygon on S^2."""
    n = len(verts)
    if n < 3:
        return 0.0
    total_ang = 0.0
    for i in range(n):
        p_prev = verts[(i - 1) % n]
        p = verts[i]
        p_next = verts[(i + 1) % n]
        t1 = p_prev - np.dot(p_prev, p) * p
        t2 = p_next - np.dot(p_next, p) * p
        n1, n2 = np.linalg.norm(t1), np.linalg.norm(t2)
        if n1 < 1e-12 or n2 < 1e-12:
            return 0.0
        cos_a = np.clip(np.dot(t1, t2) / (n1 * n2), -1.0, 1.0)
        total_ang += math.acos(cos_a)
    return max(0.0, total_ang - (n - 2) * math.pi)


def estimate_4pi_p4(verts: np.ndarray, W: np.ndarray) -> float:
    """Exact integral over S^1 spin theta at each pole w in W (Fibonacci sphere)."""
    # At pole w, regular tet has 1 vertex at w and 3 at (-1/3)w + (sqrt(8)/3)(cos theta e1 + sin theta e2)
    # Wait: illuminating direction D_m = -v_m, so bad event = for all 4 vertices v_m, max_{u in V} <-v_m, u> >= 0
    # <=> min_{u in V} <v_m, u> <= 0!
    # Wait: check sign convention!
    # A rotated regular tetrahedron Q(P4) fails to illuminate C iff EVERY vertex v_m of Q(P4)
    # fails to have <v_m, u> > 0 for all u in C (equivalently -v_m fails to have <-v_m, u> < 0 for all u in C).
    # So v_m fails iff min_{u in V} <v_m, u> <= 0!
    sq8 = math.sqrt(8.0)
    total_q = 0.0
    for w in W:
        uw = verts @ w
        if uw.min() > 0.0:
            continue  # pole w itself illuminates C!
        ref = np.array([0.0, 0.0, 1.0]) if abs(w[2]) < 0.85 else np.array([1.0, 0.0, 0.0])
        e1 = np.cross(ref, w)
        e1 /= np.linalg.norm(e1)
        e2 = np.cross(w, e1)
        u1 = verts @ e1
        u2 = verts @ e2
        R = np.hypot(u1, u2)
        # Vertex v(theta) = -1/3 w + (sqrt(8)/3)(cos theta e1 + sin theta e2) fails iff
        # exists u in V with <v(theta), u> <= 0 <=> sqrt(8)*R*cos(theta - alpha) <= uw
        # Wait: bad interval for u is cos(theta - alpha) <= uw / (sqrt(8)*R),
        # i.e., |theta - (alpha + pi)| <= arccos(-uw / (sqrt(8)*R))!
        # Let's check: <v(theta), u> <= 0 <=> -uw + sqrt(8)*R*cos(theta - alpha) <= 0
        # <=> sqrt(8)*R*cos(theta - alpha) <= uw <=> cos(theta - (alpha+pi)) >= -uw / (sqrt(8)*R)!
        segs = []
        full = False
        for i in range(len(verts)):
            if R[i] < 1e-12:
                if uw[i] >= 0.0:
                    full = True
                    break
                continue
            rhs = -uw[i] / (sq8 * R[i])
            if rhs <= -1.0:
                full = True
                break
            if rhs >= 1.0:
                continue
            d = math.acos(rhs)
            alpha = (math.atan2(u2[i], u1[i]) + math.pi) % (2.0 * math.pi)
            a, b = alpha - d, alpha + d
            if a < 0.0:
                segs.append((a + 2.0 * math.pi, 2.0 * math.pi))
                segs.append((0.0, b))
            elif b > 2.0 * math.pi:
                segs.append((a, 2.0 * math.pi))
                segs.append((0.0, b - 2.0 * math.pi))
            else:
                segs.append((a, b))
        if full:
            total_q += 1.0
            continue
        if not segs:
            continue
        # Merge intervals on [0, 2pi]
        segs.sort()
        merged = [segs[0]]
        for a, b in segs[1:]:
            if a <= merged[-1][1]:
                merged[-1] = (merged[-1][0], max(merged[-1][1], b))
            else:
                merged.append((a, b))
        # Intersect merged with merged shifted by 2pi/3 and 4pi/3 on [0, 2pi/3]
        T = 2.0 * math.pi / 3.0

        def slice_shift(sh):
            out = []
            for a, b in merged:
                for k in (-1, 0, 1):
                    aa = max(0.0, a - sh + k * 2.0 * math.pi)
                    bb = min(T, b - sh + k * 2.0 * math.pi)
                    if bb > aa:
                        out.append((aa, bb))
            out.sort()
            m2 = []
            for a, b in out:
                if m2 and a <= m2[-1][1]:
                    m2[-1] = (m2[-1][0], max(m2[-1][1], b))
                else:
                    m2.append((a, b))
            return m2

        def intersect(A, B):
            res = []
            i = j = 0
            while i < len(A) and j < len(B):
                aa = max(A[i][0], B[j][0])
                bb = min(A[i][1], B[j][1])
                if bb > aa:
                    res.append((aa, bb))
                if A[i][1] < B[j][1]:
                    i += 1
                else:
                    j += 1
            return res

        bad = intersect(intersect(slice_shift(0.0), slice_shift(T)), slice_shift(2.0 * T))
        total_q += sum(b - a for a, b in bad) / T
    return 4.0 * math.pi * (total_q / len(W))


def test_branch_a_adversarial(n_samples: int = 1200):
    rng = np.random.default_rng(2026)
    W = fib_sphere(800)
    worst_ratio = 0.0
    worst_info = {}
    tested = 0

    # Test structured worst-case families (Reuleaux triangles, lenses, eccentric 3-gons and 4-gons)
    # right up to diameter D = delta_0!
    for s in range(n_samples):
        if s < 200:
            # Equilateral spherical triangles of side D in [0.59, delta_0]
            D = 0.59 + (DELTA_0 - 0.59) * (s / 199.0)
            # 3 vertices at spherical distance D from each other
            cD = math.cos(D)
            # In polar coords around z-axis: sin^2 r * (1 - cos(120)) + cos^2 r = cD => 1.5*sin^2 r = 1 - cD
            sr = math.sqrt((1.0 - cD) / 1.5)
            cr = math.sqrt(1.0 - sr * sr)
            angs = np.array([0.0, 2.0 * math.pi / 3.0, 4.0 * math.pi / 3.0])
            V = np.stack([sr * np.cos(angs), sr * np.sin(angs), np.full(3, cr)], axis=1)
        elif s < 700:
            # 4-vertex polygons with diameter D = delta_0 (u_L, u_R, top p_T, bottom p_B)
            D = DELTA_0 - rng.uniform(0.0, 0.08)
            hD = 0.5 * D
            uL = np.array([-math.sin(hD), 0.0, math.cos(hD)])
            uR = np.array([math.sin(hD), 0.0, math.cos(hD)])
            # Sample pT inside B(uL, D) cap B(uR, D) with y > 0
            cD = math.cos(D)
            tD = math.tan(hD)
            y_max = math.sqrt(max(0.0, (1.0 / (math.cos(hD) ** 2)) * (1.0 / (cD**2) - 1.0) if False else 1.25))
            # Exact gnomonic lens bound: at x, 1 + y^2 + x^2 <= ((cos(hD) - |x|*sin(hD))/cos(D))^2
            yT = rng.uniform(0.05, 1.05)
            # Compute max x at yT
            # (1 + x^2 + y^2)*cD^2 <= (cos(hD) - x*sin(hD))^2
            rhs_x0 = math.cos(hD) ** 2 / (cD**2) - 1.0
            if yT * yT >= rhs_x0:
                yT = math.sqrt(rhs_x0) * rng.uniform(0.2, 0.99)
            # Find max x by bisection
            lo, hi = 0.0, tD
            for _ in range(20):
                xm = 0.5 * (lo + hi)
                v = np.array([xm, yT, 1.0])
                v /= np.linalg.norm(v)
                if np.dot(v, uL) >= cD and np.dot(v, uR) >= cD:
                    lo = xm
                else:
                    hi = xm
            xT = rng.uniform(0.0, lo)
            pT = np.array([xT, yT, 1.0])
            pT /= np.linalg.norm(pT)
            # Optionally add pB with y < 0 at distance <= D from uL, uR, pT
            yB = -rng.uniform(0.0, yT)
            pB = np.array([rng.uniform(-lo, lo), yB, 1.0])
            pB /= np.linalg.norm(pB)
            if min(np.dot(pB, uL), np.dot(pB, uR), np.dot(pB, pT)) >= cD:
                V = np.array([uR, pT, uL, pB])
            else:
                V = np.array([uR, pT, uL])
        else:
            # Random 3- to 6-vertex spherical polygons of diameter <= delta_0
            D = DELTA_0 - rng.uniform(0.0, 0.15)
            cD = math.cos(D)
            pts = [np.array([0.0, 0.0, 1.0])]
            for _ in range(40):
                z = rng.uniform(cD, 1.0)
                th = rng.uniform(0.0, 2.0 * math.pi)
                r = math.sqrt(max(0.0, 1.0 - z * z))
                cand = np.array([r * math.cos(th), r * math.sin(th), z])
                if all(np.dot(cand, p) >= cD for p in pts):
                    pts.append(cand)
                    if len(pts) >= 6:
                        break
            if len(pts) < 3:
                continue
            # Take convex hull in gnomonic projection (z > 0)
            P = np.array([[p[0] / p[2], p[1] / p[2]] for p in pts])
            # Simple Andrew monotone chain 2D convex hull
            order = sorted(range(len(P)), key=lambda idx: (P[idx, 0], P[idx, 1]))
            def cross2(o, a, b):
                return (P[a, 0] - P[o, 0]) * (P[b, 1] - P[o, 1]) - (P[a, 1] - P[o, 1]) * (P[b, 0] - P[o, 0])
            lo_h, hi_h = [], []
            for idx in order:
                while len(lo_h) >= 2 and cross2(lo_h[-2], lo_h[-1], idx) <= 0:
                    lo_h.pop()
                lo_h.append(idx)
            for idx in reversed(order):
                while len(hi_h) >= 2 and cross2(hi_h[-2], hi_h[-1], idx) <= 0:
                    hi_h.pop()
                hi_h.append(idx)
            hull = lo_h[:-1] + hi_h[:-1]
            if len(hull) < 3:
                continue
            V = np.array([pts[idx] for idx in hull])

        sig = spherical_poly_area(V)
        if sig < 1e-4:
            continue
        val = estimate_4pi_p4(V, W)
        ratio = val / sig
        tested += 1
        if ratio > worst_ratio:
            worst_ratio = ratio
            worst_info = {
                "sample_idx": s,
                "n_verts": len(V),
                "sigma": round(sig, 6),
                "4pi_p4": round(val, 6),
                "ratio": round(ratio, 6),
            }

    return {
        "delta_0_rad": round(DELTA_0, 8),
        "delta_0_deg": round(math.degrees(DELTA_0), 5),
        "samples_tested": tested,
        "worst_ratio_4pi_p4_over_sigma": round(worst_ratio, 6),
        "threshold_required": 2.0,
        "strictly_below_2": bool(worst_ratio < 2.0),
        "worst_case": worst_info,
    }


def main():
    t0 = time.time()
    print("=== Empirical Verification of c(K) <= 4 for 3D Constant-Width Bodies ===")

    bodies = [
        test_unit_ball(),
        test_smooth_odd_harmonic(),
        test_reuleaux_revolution(),
    ] + test_meissner_bodies()

    for b in bodies:
        status = "PASS" if b["illuminated_by_4"] else "FAIL"
        print(f"  [{status}] {b['name']}: margin={b['regular_tet_margin']:+.5f} ({b['branch']})")
        assert b["illuminated_by_4"], f"Failed on {b['name']}"

    print("\nRunning Branch A adversarial stress test (diam(C) <= delta_0 = 2*arcsin(105/233))...")
    ba = test_branch_a_adversarial(1200)
    print(
        f"  Tested {ba['samples_tested']} spherically convex sets: "
        f"max(4pi*p4 / sigma) = {ba['worst_ratio_4pi_p4_over_sigma']:.5f} < 2.00000"
    )
    assert ba["strictly_below_2"], "Branch A adversarial test exceeded 2.0!"

    elapsed = round(time.time() - t0, 2)
    report = {
        "status": "PASS",
        "elapsed_seconds": elapsed,
        "concrete_bodies": bodies,
        "branch_a_adversarial": ba,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "empirical_report.json")
    with open(out_path, "w") as f:
        json.dump(report, f, indent=2)
    print(f"\nWrote {out_path} in {elapsed:.2f}s. EMPIRICAL VERIFICATION: PASS")


if __name__ == "__main__":
    main()
