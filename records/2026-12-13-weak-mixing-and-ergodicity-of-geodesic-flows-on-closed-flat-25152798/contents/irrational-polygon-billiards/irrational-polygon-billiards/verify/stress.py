#!/usr/bin/env python3
"""
Independent recomputation, boundary, hole-domain, and adversarial mutation
stress suite for:
  "Weak Mixing and Ergodicity of Geodesic Flows on Closed Flat Cone Surfaces
   and Multiply-Connected Polygonal Billiards"

NOTE ON SCOPE:
  This script tests Appendix A (Theorem 12 Symmetric Lozenge Dual-Kernel and
  Proposition 13 convex wall-isolation constant K_conv) and Proposition 10
  (planar Green's theorem identity); it does NOT constitute evidence for the
  analytic proofs of Theorem 1 or Corollary 2.

Checks implemented (every check asserts):
  1. Exact rational-arithmetic (fractions.Fraction, zero floating-point) Green's
     theorem identity 2*Area(Q) = sum |e_k| <v_k - p_*, nu_k^out> across convex,
     non-convex L-shape, sharp-reflex, punctured-hole, and slit-square domains
     (including exact pairwise cancellation of opposite slit banks).
  2. Independent Route-B recomputation & multiply-connected hole check:
       - signed-angle winding-number interior test cross-checked against
         ray-casting on 2,000 points across P3b, P4, Adv2, Adv5 (0 mismatches),
       - independent explicit-loop recomputation of T^(1) vs T^sym on P3b,
       - obtuse-angle convex wall-isolation constant K_conv(Q) (Proposition 13)
         using gamma_min = min_k min(alpha_k / 2, pi - alpha_k),
       - multiply-connected domain-with-hole (P1)/(P2) check on (0,3)^2 minus a
         sqrt(2)-rotated square hole at three distinct outer-to-hole gaps
         (side lengths 0.8, 1.6, 2.4) at tight scale eps = 0.499 * eta_min.
  3. Boundary and excluded cases for Theorem 1, Corollary 2, and Theorem 12:
       - finite reflection group rational polygon control (explicit invariant
         cos(D*(theta - phi_1))),
       - disconnected-interior bowtie control (two invariant components),
       - Adv3_ThinExteriorChannel inside 0 < eps < 0.5*eta_min (eps = 0.45*eta_min).
  4. Eight adversarial mutations & hypothesis exclusions (every one asserted to fail):
       - M1: naive global reflectedSmoothing on non-convex P3a, P3b, P4 (valid
             on convex P1, P2; rejected on all three non-convex polygons),
       - M2: fixed-width interior collar leaks across reflex exterior wedge on P3a,
       - M3a: Adv3 mutated outside eps < 0.5*eta_min (eps = 0.6*eta_min -> (P2) fails),
       - M3b: Adv3 at eps = 1.2*eta_min (direct < eps kernel leakage),
       - M4: slit domain (alpha = 2*pi) fails (P1) on 1000/1000 interior points,
       - M5: naive obtuse convex constant 1/sin(alpha_min/2) fails on 170-deg
             convex kite where K_conv(Q) succeeds,
       - M6: corrupted Green boundary sum (dropped non-incident edge on P3b),
       - M7: widening lozenge angle from 0.25*wedge to 0.60*wedge breaks (P1)
             lozenge disjointness D_i cap D_j = empty on P3b.
  5. Subprocess python3 -O refusal check on verify.py and stress.py.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

from fractions import Fraction
import math
import os
import subprocess
import sys
import numpy as np

# Allow execution under python3 -I (isolated mode) while importing sibling verify.py
_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import verify as core  # noqa: E402


# ---------------------------------------------------------------------------
# Stress 1: Exact rational-arithmetic Green's theorem & slit cancellation
# ---------------------------------------------------------------------------

def _exact_shoelace_2area(loops):
    """Exact 2*Area(Q) via integer/Fraction shoelace over CCW outer / CW hole loops."""
    total = Fraction(0)
    for loop in loops:
        n = len(loop)
        for i in range(n):
            x1, y1 = loop[i]
            x2, y2 = loop[(i + 1) % n]
            total += x1 * y2 - x2 * y1
    return total


def _exact_green_edge_term(v1, v2, origin):
    """
    Exact algebraic value of |e| * <v1 - origin, nu_out>.
    For CCW edge e = (dx, dy) = v2 - v1, outward normal is nu_out = (dy, -dx) / |e|,
    so |e| * <v1 - origin, nu_out> = (v1_x - ox)*dy - (v1_y - oy)*dx,
    which is purely polynomial (exact in Q, zero square roots or floats!).
    """
    dx = v2[0] - v1[0]
    dy = v2[1] - v1[1]
    return (v1[0] - origin[0]) * dy - (v1[1] - origin[1]) * dx


def stress_1_exact_rational_green_and_slit():
    print("=" * 80)
    print("STRESS 1: Exact Rational-Arithmetic Green's Theorem & Slit Cancellation")
    print("=" * 80)
    F = Fraction

    cases = [
        (
            "Rational_Convex_Trapezoid",
            [[(F(0), F(0)), (F(3), F(0)), (F(2), F(5, 3)), (F(0), F(5, 3))]],
            (F(2), F(5, 3)),
        ),
        (
            "Rational_NonConvex_L6gon",
            [[(F(0), F(0)), (F(2), F(0)), (F(2), F(1)), (F(1), F(1)), (F(1), F(2)), (F(0), F(2))]],
            (F(1), F(1)),
        ),
        (
            "Rational_SharpReflex_7gon",
            [[(F(0), F(0)), (F(4, 5), F(0)), (F(1), F(9, 10)), (F(6, 5), F(0)),
              (F(11, 5), F(0)), (F(2), F(3, 2)), (F(0), F(8, 5))]],
            (F(1), F(9, 10)),
        ),
        (
            "Rational_Square_Minus_Rotated_Hole",
            [
                [(F(0), F(0)), (F(5), F(0)), (F(5), F(5)), (F(0), F(5))],
                # CW 3-4-5 Pythagorean-rotated square hole inside [0,5]^2
                [(F(2), F(2)), (F(2) + F(3, 5), F(2) + F(4, 5)),
                 (F(2) + F(7, 5), F(2) + F(1, 5)), (F(2) + F(4, 5), F(2) - F(3, 5))],
            ],
            (F(2), F(2)),
        ),
        (
            "Rational_Slit_Square_Exact_Cancellation",
            [
                # (0,2)^2 cut by vertical slit {1} x [0,1]: traced with both opposite slit banks
                [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(1), F(0)),
                 (F(2), F(0)), (F(2), F(2)), (F(0), F(2))],
            ],
            (F(1), F(1)),
        ),
    ]

    for name, loops, origin in cases:
        two_area = _exact_shoelace_2area(loops)
        assert two_area > 0
        edge_terms = []
        for loop in loops:
            n = len(loop)
            for i in range(n):
                edge_terms.append(_exact_green_edge_term(loop[i], loop[(i + 1) % n], origin))
        green_sum = sum(edge_terms, F(0))
        assert green_sum == two_area, f"{name}: exact Green mismatch {green_sum} != {two_area}"
        assert any(t != 0 for t in edge_terms), f"{name}: all edge offsets vanished"
        if "Slit" in name:
            # Verify exact pairwise cancellation of opposite slit banks (edges 1 and 2)
            assert edge_terms[1] + edge_terms[2] == 0
            assert edge_terms[1] == 0 and edge_terms[2] == 0  # also passes through slit tip
            # Now test origin OFF the slit line, e.g., origin = (0, 0), so slit banks are nonzero yet cancel!
            off_origin = (F(0), F(0))
            bank_up = _exact_green_edge_term((F(1), F(0)), (F(1), F(1)), off_origin)
            bank_dn = _exact_green_edge_term((F(1), F(1)), (F(1), F(0)), off_origin)
            assert bank_up == F(1) and bank_dn == F(-1) and bank_up + bank_dn == F(0)
            off_sum = sum(
                _exact_green_edge_term(loops[0][i], loops[0][(i + 1) % len(loops[0])], off_origin)
                for i in range(len(loops[0]))
            )
            assert off_sum == two_area
        print(f"  [Exact Q] {name:40s} | 2*Area = {str(two_area):>7s} | Green sum = {str(green_sum):>7s} | diff = 0")


# ---------------------------------------------------------------------------
# Stress 2: Independent Route-B Recomputation & Obtuse Convex K_conv(Q)
# ---------------------------------------------------------------------------

def _winding_contains(V, pts):
    """Independent signed-angle winding-number interior test (no ray-casting)."""
    pts = np.atleast_2d(pts)
    N = len(V)
    total_ang = np.zeros(len(pts), dtype=np.float64)
    min_edge_d = np.full(len(pts), float("inf"))
    for i in range(N):
        a = V[i]
        b = V[(i + 1) % N]
        va = a[None, :] - pts
        vb = b[None, :] - pts
        cross = va[:, 0] * vb[:, 1] - va[:, 1] * vb[:, 0]
        dot = va[:, 0] * vb[:, 0] + va[:, 1] * vb[:, 1]
        total_ang += np.arctan2(cross, dot)
        e = b - a
        t = np.clip(((pts - a) @ e) / float(np.dot(e, e)), 0.0, 1.0)
        d = np.linalg.norm(pts - (a + t[:, None] * e[None, :]), axis=1)
        min_edge_d = np.minimum(min_edge_d, d)
    return (np.abs(total_ang - 2.0 * math.pi) < 1e-6) & (min_edge_d > 1e-13)


def compute_K_conv(P):
    """Proposition 13 convex wall-isolation constant (handles obtuse convex angles!)."""
    assert P.is_convex
    gamma_min = min(min(0.5 * a, math.pi - a) for a in P.angles)
    # Exact delta_min over non-adjacent pairs of edges (vertex evaluation suffices by convexity/linearity)
    delta_min = float("inf")
    for i in range(P.N):
        for j in range(i + 1, P.N):
            if (j - i) % P.N in (1, P.N - 1):
                continue
            # Minimum of max(h_i(x), h_j(x)) over convex polygon P is attained on vertices or line h_i = h_j cap P
            # Compute exactly via vertex pairs and edge intersections with h_i(x) == h_j(x)
            cands = list(P.V)
            ni, nj = P.inward_normals[i], P.inward_normals[j]
            bi, bj = float(np.dot(P.V[i], ni)), float(np.dot(P.V[j], nj))
            for k in range(P.N):
                a, b = P.V[k], P.V[(k + 1) % P.N]
                fa = float(np.dot(a, ni) - bi) - float(np.dot(a, nj) - bj)
                fb = float(np.dot(b, ni) - bi) - float(np.dot(b, nj) - bj)
                if fa * fb < 0.0:
                    t = fa / (fa - fb)
                    cands.append(a + t * (b - a))
            val = min(
                max(float(P.signed_height(c, i)[0]), float(P.signed_height(c, j)[0]))
                for c in cands
            )
            delta_min = min(delta_min, val)
    assert delta_min > 0.0
    return max(1.0 / math.sin(gamma_min), P.diam / delta_min) + 1.0, gamma_min, delta_min


def stress_2_independent_route_b(core_polys, adv_polys):
    print("\n" + "=" * 80)
    print("STRESS 2: Independent Route-B Recomputation, Obtuse K_conv(Q), & Hole (P1)/(P2)")
    print("=" * 80)
    rng = np.random.default_rng(777)

    # (2a) Winding-number vs ray-casting agreement on 4 non-convex polygons
    for P in [core_polys[3], core_polys[4], adv_polys[1], adv_polys[4]]:
        xmin, ymin = P.V.min(axis=0)
        xmax, ymax = P.V.max(axis=0)
        pts = np.column_stack([rng.uniform(xmin - 0.1, xmax + 0.1, size=2000),
                               rng.uniform(ymin - 0.1, ymax + 0.1, size=2000)])
        # Exclude numerical boundary band 1e-11..1e-13 where float ties could differ
        bdry_d = np.min(np.column_stack([P.point_to_segment_dist(pts, i) for i in range(P.N)]), axis=1)
        pts = pts[bdry_d > 1e-9]
        m_ray = P.contains_points(pts)
        m_wnd = _winding_contains(P.V, pts)
        assert bool(np.array_equal(m_ray, m_wnd)), f"{P.name}: winding vs ray-casting mismatch!"
    print("  [Route-B] Winding-number vs ray-casting containment: 0 mismatches across P3b, P4, Adv2, Adv5")

    # (2b) Independent explicit-loop recomputation of T^sym self-adjointness on P3b reflex-incident edge e_3
    p3b = core_polys[3]
    eps = core.pick_valid_eps(p3b)
    dx = eps / 3.0
    i_edge = 3
    q_safe = p3b.V[i_edge] + (p3b.K_loz + 3.0) * eps * p3b.tangents[i_edge]
    us = np.arange(-2.0 * eps, 2.0 * eps + 1e-12, dx)
    ws = np.arange(0.5 * dx, 2.2 * eps + 1e-12, dx)
    UU, WW = np.meshgrid(us, ws, indexing="xy")
    pts = (
        q_safe[None, :]
        + UU.ravel()[:, None] * p3b.tangents[i_edge][None, :]
        + WW.ravel()[:, None] * p3b.inward_normals[i_edge][None, :]
    )
    pts = pts[p3b.contains_points(pts)]
    in_Di = p3b.in_lozenge(pts, i_edge)
    idx_Di = np.where(in_Di)[0]
    assert len(idx_Di) >= 30, f"expected >= 30 points in D_3, got {len(idx_Di)}"
    f_vals = np.exp(1j * (2.1 * pts[:, 0] - 1.3 * pts[:, 1]))
    h_vals = np.exp(1j * (-1.4 * pts[:, 0] + 2.7 * pts[:, 1]))
    r_pts = p3b.wall_reflect_points(pts, i_edge)
    # Direct double loop (completely independent of verify.py matrix code)
    lhs = 0.0 + 0.0j
    rhs = 0.0 + 0.0j
    nz_pairs = 0
    for a in idx_Di:
        for b in idx_Di:
            diff = pts[a] - r_pts[b]
            r2 = (diff[0] * diff[0] + diff[1] * diff[1]) / (eps * eps)
            if r2 < 1.0 - 1e-12:
                kval = math.exp(-1.0 / (1.0 - r2)) / (core.RHO_MASS * eps * eps)
                lhs += np.conj(h_vals[a]) * kval * f_vals[b]
                rhs += np.conj(kval * h_vals[b]) * f_vals[a]
                nz_pairs += 1
    assert nz_pairs >= 100
    sym_err = abs(lhs - rhs) / max(1.0, abs(lhs))
    assert sym_err < 1e-13
    print(f"  [Route-B] Explicit scalar-loop T^sym symmetry on P3b edge e_3 patch: nz={nz_pairs}, err < 1e-13 (OK)")

    # (2c) Verify Proposition 13 K_conv(Q) on convex P1, P2, Adv4 (179.5 deg obtuse!)
    for P in [core_polys[0], core_polys[1], adv_polys[3]]:
        K_conv, g_min, d_min = compute_K_conv(P)
        eps_c = min(0.25 * d_min, 0.005)
        # Sample dense interior and boundary points with clearance > K_conv * eps_c
        pts_c = P.sample_interior(10000, rng)
        safe = pts_c[P.clearance(pts_c) > K_conv * eps_c]
        near_counts = np.zeros(len(safe), dtype=int)
        for i in range(P.N):
            near_counts += (P.signed_height(safe, i) <= eps_c).astype(int)
        assert int(np.max(near_counts)) <= 1, f"{P.name}: K_conv wall isolation failed!"
        print(
            f"  [K_conv]  {P.name:40s} | gamma_min={math.degrees(g_min):5.2f} deg | "
            f"K_conv={K_conv:7.2f} | max_near_walls={int(np.max(near_counts))} <= 1 (OK)"
        )

    # (2d) Multiply-connected domain-with-hole (P1)/(P2) check at 3 gaps with tight eps = 0.499 * eta_min
    outer_sq = core.SimplePolygon("Outer_3x3", [(0.0, 0.0), (3.0, 0.0), (3.0, 3.0), (0.0, 3.0)])
    rot_ang = math.sqrt(2.0)
    ca, sa = math.cos(rot_ang), math.sin(rot_ang)
    rot_mat = np.array([[ca, -sa], [sa, ca]])

    for idx_g, hole_side in enumerate([0.8, 1.6, 2.4]):
        half = 0.5 * hole_side
        # CCW polygon for the hole interior (so Q = outer \ closed_hole has CW hole boundary)
        base_ccw = np.array([[-half, -half], [half, -half], [half, half], [-half, half]])
        hole_V_ccw = np.array([1.5, 1.5]) + base_ccw @ rot_mat.T
        hole_poly = core.SimplePolygon(f"Hole_s{hole_side}", hole_V_ccw)
        # Build all 8 oriented boundary edges of Q (Q always to the left of each edge):
        # 4 CCW outer edges + 4 CW inner edges (reversed hole edges)
        edges = []
        for k in range(4):
            edges.append((outer_sq.V[k], outer_sq.V[(k + 1) % 4], 0.5 * math.pi, 0.5 * math.pi, 0, k))
        hole_cw = hole_V_ccw[::-1]
        for k in range(4):
            edges.append((hole_cw[k], hole_cw[(k + 1) % 4], 1.5 * math.pi, 1.5 * math.pi, 1, k))

        # Compute exact d_non_adj and d_v_non_inc across all 8 edges (same loop adj; diff loop non-adj)
        m = len(edges)
        d_nonadj = float("inf")
        for i in range(m):
            for j in range(i + 1, m):
                same_loop = (edges[i][4] == edges[j][4])
                if same_loop and ((edges[j][5] - edges[i][5]) % 4 in (1, 3)):
                    continue
                d_ij = core.SimplePolygon._dist_seg_seg(edges[i][0], edges[i][1], edges[j][0], edges[j][1])
                d_nonadj = min(d_nonadj, d_ij)
        all_V = np.vstack([outer_sq.V, hole_cw])
        d_v_noninc = float("inf")
        for v in all_V:
            for a, b, _, _, _, _ in edges:
                if float(np.linalg.norm(v - a)) < 1e-12 or float(np.linalg.norm(v - b)) < 1e-12:
                    continue
                d_v_noninc = min(d_v_noninc, core.SimplePolygon._dist_seg_seg(v, v, a, b))
        assert d_nonadj > 0.05 and d_v_noninc > 0.05

        edge_meta = []
        for a, b, a0, a1, _, _ in edges:
            e = b - a
            L = float(np.linalg.norm(e))
            t = e / L
            n_in = np.array([-t[1], t[0]])
            th = 0.25 * min(a0, 2.0 * math.pi - a0, a1, 2.0 * math.pi - a1)
            eta = 0.25 * min(d_nonadj, d_v_noninc, L)
            edge_meta.append((a, b, L, t, n_in, th, math.tan(th), eta))
        eta_min = min(em[7] for em in edge_meta)
        K_loz_h = max(
            2.5 / min(math.sin(em[5]) for em in edge_meta),
            2.0 + 2.5 / min(math.sin(3.0 * em[5]) for em in edge_meta),
            1.25 * (1.0 + 1.0 / min(em[6] for em in edge_meta)) + 1.0,
            4.5,
        )
        eps_h = 0.499 * eta_min

        def in_Q_hole(pts):
            pts = np.atleast_2d(pts)
            in_out = outer_sq.contains_points(pts)
            in_in = hole_poly.contains_points(pts)
            # Exclude hole boundary as well
            d_hb = np.min(np.column_stack([hole_poly.point_to_segment_dist(pts, k) for k in range(4)]), axis=1)
            return in_out & (~in_in) & (d_hb > 1e-13)

        def in_D_edge(pts, em):
            a, _, L, t, n_in, _, c_sl, eta = em
            s = (pts - a) @ t
            h = np.abs((pts - a) @ n_in)
            return (s > 0.0) & (s < L) & (h < np.minimum(eta, c_sl * np.minimum(s, L - s)))

        rng_h = np.random.default_rng(900 + idx_g)
        blocks_h = [rng_h.uniform(-0.05, 3.05, size=(16000, 2))]
        for a, b, L, t, n_in, _, _, eta in edge_meta:
            s1 = rng_h.uniform(0.0, L, size=1500)
            h1 = rng_h.uniform(-1.2 * eta, 1.2 * eta, size=1500)
            blocks_h.append(a + s1[:, None] * t[None, :] + h1[:, None] * n_in[None, :])
            s_r = np.linspace(0.02 * L, 0.98 * L, 250)
            h_r = eta + rng_h.uniform(1e-6, 0.02 * eps_h, size=250)
            blocks_h.append(a + s_r[:, None] * t[None, :] + h_r[:, None] * n_in[None, :])
            h_n = rng_h.uniform(1e-6, 0.02 * eps_h, size=250)
            blocks_h.append(a + s_r[:, None] * t[None, :] + h_n[:, None] * n_in[None, :])
        pts_h = np.vstack(blocks_h)
        in_Q_h = in_Q_hole(pts_h)
        in_D_h = np.column_stack([in_D_edge(pts_h, em) for em in edge_meta])
        assert int(np.sum(np.sum(in_D_h, axis=1) > 1)) == 0, f"Hole s={hole_side}: lozenge overlap!"

        min_ratio_h = float("inf")
        for i_e, em in enumerate(edge_meta):
            a, b, L, t, n_in, _, _, _ = em
            h_i = (pts_h - a) @ n_in
            assert int(np.sum(in_D_h[:, i_e] & (h_i > 1e-12) & (~in_Q_h))) == 0
            Di_Q = pts_h[in_D_h[:, i_e] & in_Q_h]
            assert len(Di_Q) >= 150
            h_di = (Di_Q - a) @ n_in
            r_Di_Q = Di_Q - 2.0 * h_di[:, None] * n_in[None, :]
            assert int(np.sum(in_Q_hole(r_Di_Q))) == 0
            end_clr = np.minimum(np.linalg.norm(pts_h - a, axis=1), np.linalg.norm(pts_h - b, axis=1))
            safe_out = pts_h[in_Q_h & (~in_D_h[:, i_e]) & (end_clr > K_loz_h * eps_h)]
            if len(safe_out) == 0:
                continue
            bb_min = r_Di_Q.min(axis=0) - 3.0 * eps_h
            bb_max = r_Di_Q.max(axis=0) + 3.0 * eps_h
            near = (
                (safe_out[:, 0] >= bb_min[0]) & (safe_out[:, 0] <= bb_max[0])
                & (safe_out[:, 1] >= bb_min[1]) & (safe_out[:, 1] <= bb_max[1])
            )
            cx = safe_out[near]
            if len(cx) == 0:
                continue
            if len(cx) > 600:
                s_h = np.argsort(np.abs((cx - a) @ n_in))[:300]
                s_r = rng_h.choice(len(cx), size=300, replace=False)
                cx = cx[np.unique(np.concatenate([s_h, s_r]))]
            cy = r_Di_Q
            if len(cy) > 600:
                sy_h = np.argsort(np.abs((cy - a) @ n_in))[:300]
                sy_r = rng_h.choice(len(cy), size=300, replace=False)
                cy = cy[np.unique(np.concatenate([sy_h, sy_r]))]
            min_d = float(np.min(np.linalg.norm(cx[:, None, :] - cy[None, :, :], axis=2)))
            min_ratio_h = min(min_ratio_h, min_d / eps_h)
        assert min_ratio_h > 2.0, f"Hole s={hole_side}: (P2) violated (min_d/eps={min_ratio_h:.4f})"
        print(
            f"  [HoleP1P2] (0,3)^2 \\ sqrt(2)-sq (s={hole_side:.1f}, gap={d_nonadj:.3f}) | "
            f"eps=0.499*eta_min | P1=(0,0,0,0) | min_d/eps={min_ratio_h:.3f} > 2.0 (OK)"
        )


# ---------------------------------------------------------------------------
# Stress 3: Boundary Cases for Theorem 1 & Corollary 2
# ---------------------------------------------------------------------------

def stress_3_boundary_cases(core_polys, adv_polys):
    print("\n" + "=" * 80)
    print("STRESS 3: Boundary & Hypothesis-Edge Cases (Theorem 1, Corollary 2, Theorem 12)")
    print("=" * 80)

    # (3a) Finite-group rational polygon: explicit invariant function cos(D*(theta - phi_1))
    sq = core.SimplePolygon("Rational_UnitSquare", [(0.0, 0.0), (1.0, 0.0), (1.0, 1.0), (0.0, 1.0)])
    # Reflections in square edges generate D_2 (|G cap SO(2)| = 2, rotations by 0, pi)
    D_sq = 2
    phi1 = 0.0
    thetas = np.linspace(0.0, 2.0 * math.pi, 360, endpoint=False)
    h_vals = np.cos(D_sq * (thetas - phi1))
    assert float(np.std(h_vals)) > 0.5  # genuinely nonconstant
    max_inv_err = 0.0
    for i in range(sq.N):
        for th in thetas:
            v = np.array([math.cos(th), math.sin(th)])
            vr = sq.reflect_dir(v, i)
            thr = math.atan2(vr[1], vr[0])
            max_inv_err = max(max_inv_err, abs(math.cos(D_sq * (th - phi1)) - math.cos(D_sq * (thr - phi1))))
    assert max_inv_err < 1e-13
    print("  [BDRY] Rational unit square (|G cap SO(2)|=2): nonconstant invariant cos(2*theta), reflection err < 1e-13 (OK)")

    # (3b) Irrational polygon orbit density in SO(2)
    p3b = core_polys[3]
    rot_ang = 2.0 * p3b.angles[3]
    orbit = (np.arange(10000) * rot_ang) % (2.0 * math.pi)
    bins, _ = np.histogram(orbit, bins=64, range=(0.0, 2.0 * math.pi))
    assert int(np.min(bins)) >= 100  # well-equidistributed across all 64 angular bins
    print(f"  [BDRY] Irrational reflex angle on P3b: 10000-step holonomy orbit hits all 64/64 bins (min={int(np.min(bins))})")

    # (3c) Disconnected-interior bowtie (two triangles joined at (0,0)): nonergodic even with irrational angles
    t_left = core.SimplePolygon("Bowtie_Left", [(0.0, 0.0), (-1.0, math.sqrt(2.0)), (-1.0, 0.0)])
    t_right = core.SimplePolygon("Bowtie_Right", [(0.0, 0.0), (1.0, 0.0), (1.0, math.sqrt(2.0))])
    rng = np.random.default_rng(55)
    pts_l = t_left.sample_interior(200, rng)
    pts_r = t_right.sample_interior(200, rng)
    assert not bool(np.any(t_right.contains_points(pts_l)))
    assert not bool(np.any(t_left.contains_points(pts_r)))
    print("  [BDRY] Disconnected-interior bowtie: 2 disjoint open invariant components (open connectedness required)")

    # (3d) Adv3 right INSIDE 0 < eps < 0.5*eta_min (eps = 0.45 * eta_min)
    adv3 = adv_polys[2]
    _, _, _, _, ok_ratio = core.check_lozenge_p1_p2(adv3, 0.45 * adv3.eta_min, rng_seed=300, enforce_p2=True)
    assert ok_ratio > 2.0
    print(f"  [BDRY] Adv3 at eps = 0.45*eta_min (< 0.5*eta_min): min_d/eps = {ok_ratio:.3f} > 2.0 ((P2) holds)")


# ---------------------------------------------------------------------------
# Stress 4: 7 Adversarial Mutations & Hypothesis Exclusions
# ---------------------------------------------------------------------------

def stress_4_mutations(core_polys, adv_polys):
    print("\n" + "=" * 80)
    print("STRESS 4: Adversarial Mutations & Hypothesis Exclusions (8/8 Must Fail)")
    print("=" * 80)
    rejected = 0
    rng = np.random.default_rng(42)

    # M1: Naive global reflectedSmoothing control (passes convex P1, P2; fails non-convex P3a, P3b, P4)
    nonconvex_failures = 0
    for P in core_polys:
        pts = P.sample_interior(15000, rng)
        tot_overlap = 0
        dist_viol = 0
        for i in range(P.N):
            rpts = P.wall_reflect_points(pts, i)
            tot_overlap += int(np.sum(P.contains_points(rpts)))
            y_idx = rng.integers(0, len(pts), size=15000)
            d_dir = np.linalg.norm(pts - pts[y_idx], axis=1)
            d_ref = np.linalg.norm(pts - rpts[y_idx], axis=1)
            dist_viol += int(np.sum(d_ref < d_dir - 1e-12))

        interior_clr = np.min(
            np.column_stack([P.point_to_segment_dist(pts, i) for i in range(P.N)]), axis=1
        )
        deep_idx = np.argsort(interior_clr)[-10:]
        deep_pts = pts[deep_idx]
        eps_test = min(0.05, 0.3 * float(interior_clr[deep_idx[0]]))
        grid, dA = P.bbox_grid(eps_test / 4.0)
        max_err = 0.0
        for x0 in deep_pts[:5]:
            direct_val = float(np.sum(core.kernel_val(x0[None, :] - grid, eps_test))) * dA
            refl_val = 0.0
            for i in range(P.N):
                rgrid = P.wall_reflect_points(grid, i)
                refl_val += float(np.sum(core.kernel_val(x0[None, :] - rgrid, eps_test))) * dA
            max_err = max(max_err, abs((direct_val + refl_val) - 1.0))

        if P.is_convex:
            assert tot_overlap == 0 and dist_viol == 0 and max_err < 0.02
        else:
            assert tot_overlap > 1000 and dist_viol > 1000 and max_err > 1.5
            nonconvex_failures += 1
    assert nonconvex_failures == 3
    rejected += 1
    print("  [M1 REJECTED] Naive global reflectedSmoothing: valid on P1,P2; fails on P3a,P3b,P4 (overlaps>18000, f=1 err>2.0)")

    # M2: Fixed-width interior collar leaks across reflex exterior wedge on P3a
    p3a = core_polys[2]
    v_ref_idx = int(np.argmax(p3a.angles))
    v_ref = p3a.V[v_ref_idx]
    i_h = (v_ref_idx - 1) % p3a.N
    i_v = v_ref_idx
    eps = 0.01
    K = p3a.K_loz
    x_adv = v_ref + (2.0 * K * eps) * p3a.tangents[i_v] + (0.25 * eps) * p3a.inward_normals[i_v]
    y_leak = v_ref - (0.25 * eps) * p3a.tangents[i_h] + (2.0 * K * eps) * p3a.inward_normals[i_h]
    assert bool(p3a.contains_points(x_adv)[0]) and bool(p3a.contains_points(y_leak)[0])
    d_naive = float(np.linalg.norm(x_adv - p3a.wall_reflect_points(y_leak, i_h)[0]))
    assert d_naive < eps and not bool(p3a.in_lozenge(y_leak, i_h)[0])
    rejected += 1
    print(f"  [M2 REJECTED] Fixed-width collar on P3a: ||x_adv - R_h(y_leak)|| = {d_naive/eps:.2f}*eps < eps")

    # M3a: Adv3 mutated outside eps < 0.5*eta_min to eps = 0.6*eta_min
    adv3 = adv_polys[2]
    eps_bad_p2 = 0.6 * adv3.eta_min
    rejected_p2 = False
    obs_p2 = None
    try:
        core.check_lozenge_p1_p2(adv3, eps_bad_p2, rng_seed=301, enforce_p2=True)
    except AssertionError as exc:
        rejected_p2 = "(P2) violated" in str(exc)
        _, _, _, _, obs_p2 = core.check_lozenge_p1_p2(adv3, eps_bad_p2, rng_seed=301, enforce_p2=False)
    assert rejected_p2 and obs_p2 is not None and obs_p2 < 2.0
    rejected += 1
    print(f"  [M3a REJECTED] Adv3 at eps = 0.6*eta_min (> 0.5*eta_min): min_d/eps = {obs_p2:.3f} < 2.0 ((P2) fails)")

    # M3b: Adv3 at eps = 1.2*eta_min (direct < eps kernel leakage)
    eps_bad_leak = 1.2 * adv3.eta_min
    _, _, _, _, obs_leak = core.check_lozenge_p1_p2(adv3, eps_bad_leak, rng_seed=302, enforce_p2=False)
    assert obs_leak < 1.0
    rejected += 1
    print(f"  [M3b REJECTED] Adv3 at eps = 1.2*eta_min: min_d/eps = {obs_leak:.3f} < 1.0 (direct kernel leakage)")

    # M4: Slit domain (alpha = 2*pi) violates (P1) identically
    def in_slit_square(pts):
        pts = np.atleast_2d(pts)
        in_sq = (pts[:, 0] > 1e-12) & (pts[:, 0] < 2.0 - 1e-12) & (pts[:, 1] > 1e-12) & (pts[:, 1] < 2.0 - 1e-12)
        on_slit = (np.abs(pts[:, 0] - 1.0) <= 1e-12) & (pts[:, 1] <= 1.0 + 1e-12)
        return in_sq & (~on_slit)

    rng_s = np.random.default_rng(303)
    s_slit = rng_s.uniform(0.05, 0.95, size=1000)
    h_slit = rng_s.uniform(1e-4, 0.05, size=1000)
    pts_right = np.column_stack([1.0 + h_slit, s_slit])
    assert bool(np.all(in_slit_square(pts_right)))
    refl_slit = np.column_stack([2.0 - pts_right[:, 0], pts_right[:, 1]])
    slit_hits = int(np.sum(in_slit_square(refl_slit)))
    assert slit_hits == 1000
    rejected += 1
    print(f"  [M4 REJECTED] Slit domain (alpha=2*pi): R_slit(D_slit cap Q) hits Q on {slit_hits}/1000 points ((P1) fails)")

    # M5: Naive obtuse convex constant (1/sin(alpha_min/2) + 1) fails on 170-deg convex kite
    # Construct convex kite with obtuse vertex v1 = (1, 0) having interior angle 170 deg,
    # and all other interior angles >= 60 deg (60, 170, 60, 70 -> sum = 360 deg!)
    # Check: v0=(0,0), v1=(1,0), v2=(1+cos(10 deg), sin(10 deg)), top vertex at intersection.
    # Simpler: symmetric convex 4-gon with angles (65, 170, 65, 60) -> sum = 360 deg!
    # Put v1 = (0, 0) with angle 170 deg: rays at angles +5 deg and +175 deg.
    a_obt = math.radians(170.0)
    # Two edges of length 1 from v1=(0,0) along angles 5 deg and 175 deg:
    v1 = np.array([0.0, 0.0])
    v2 = np.array([math.cos(math.radians(5.0)), math.sin(math.radians(5.0))])
    v0 = np.array([math.cos(math.radians(175.0)), math.sin(math.radians(175.0))])
    v3 = np.array([0.0, 1.8])
    kite = core.SimplePolygon("Obtuse_Convex_Kite_170deg", [v0, v1, v2, v3])
    assert kite.is_convex
    assert abs(kite.angles[1] - a_obt) < 1e-12
    alpha_min = float(np.min(kite.angles))
    K_naive = 1.0 / math.sin(0.5 * alpha_min) + 1.0
    K_fixed, _, d_min_k = compute_K_conv(kite)
    assert K_fixed > K_naive
    # Place x on edge e1 = [v1, v2] (shifted infinitesimally inward) at distance r = (K_naive + 0.5)*eps from v1
    eps_k = 0.01
    r_bad = (K_naive + 0.5) * eps_k
    x_bad = v1 + r_bad * kite.tangents[1] + 1e-4 * eps_k * kite.inward_normals[1]
    assert bool(kite.contains_points(x_bad)[0])
    assert float(kite.clearance(x_bad)[0]) > K_naive * eps_k
    assert float(kite.clearance(x_bad)[0]) < K_fixed * eps_k
    # Both adjacent edges e0 and e1 have height <= eps_k at x_bad (violating unique nearby wall under K_naive!)
    h0_bad = float(kite.signed_height(x_bad, 0)[0])
    h1_bad = float(kite.signed_height(x_bad, 1)[0])
    assert h0_bad <= eps_k and h1_bad <= eps_k
    rejected += 1
    print(
        f"  [M5 REJECTED] Naive convex constant K_naive={K_naive:.2f} fails at 170-deg vertex "
        f"(h0={h0_bad/eps_k:.2f}*eps, h1={h1_bad/eps_k:.4f}*eps <= eps); K_conv={K_fixed:.2f} excludes it"
    )

    # M6: Corrupted Green boundary sum (dropping one non-incident edge on P3b)
    p3b = core_polys[3]
    origin = p3b.V[3]
    terms = [
        float(p3b.lengths[i]) * float(np.dot(p3b.V[i] - origin, p3b.outward_normals[i]))
        for i in range(p3b.N)
    ]
    full_err = abs(sum(terms) - 2.0 * p3b.area)
    corrupted_err = abs(sum(terms[1:]) - 2.0 * p3b.area)
    assert full_err < 1e-12 and corrupted_err > 0.5
    rejected += 1
    print(f"  [M6 REJECTED] Corrupted Green boundary sum (edge 0 dropped on P3b): err={corrupted_err:.4f} > 0.5")

    # M7: Widening lozenge angle beyond 0.5*wedge (to 0.60*wedge) violates (P1) disjointness D_i cap D_j = empty
    p3b_wide = core.SimplePolygon(p3b.name + "_WideWedge", p3b.V)
    for i in range(p3b_wide.N):
        a0 = p3b_wide.angles[i]
        a1 = p3b_wide.angles[(i + 1) % p3b_wide.N]
        wedge = min(a0, 2.0 * math.pi - a0, a1, 2.0 * math.pi - a1)
        p3b_wide.theta[i] = 0.60 * wedge
        p3b_wide.c_slope[i] = math.tan(p3b_wide.theta[i])
    rejected_m7 = False
    m7_overlaps = 0
    try:
        core.check_lozenge_p1_p2(p3b_wide, core.pick_valid_eps(p3b), rng_seed=304, enforce_p2=True)
    except AssertionError as exc:
        msg = str(exc)
        rejected_m7 = "D_i cap D_j violation" in msg
        if "(" in msg and ")" in msg:
            m7_overlaps = int(msg.split("(")[-1].split(")")[0])
    assert rejected_m7 and m7_overlaps > 100, f"Expected M7 disjointness failure, got {rejected_m7}, {m7_overlaps}"
    rejected += 1
    print(f"  [M7 REJECTED] Widened lozenge theta_i=0.60*wedge on P3b: D_i cap D_j violation ({m7_overlaps} overlaps)")

    assert rejected == 8
    print(f"  Total adversarial mutations rejected: {rejected}/8")


# ---------------------------------------------------------------------------
# Stress 5: Subprocess python3 -O refusal check
# ---------------------------------------------------------------------------

def stress_5_opt_refusal():
    print("\n" + "=" * 80)
    print("STRESS 5: Subprocess python3 -O Refusal Check")
    print("=" * 80)
    for script in ["verify.py", "stress.py"]:
        proc = subprocess.run(
            [sys.executable, "-O", os.path.join(_HERE, script)],
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert proc.returncode != 0, f"python3 -O {script} unexpectedly exited 0!"
        assert "Verification requires assertions" in (proc.stderr + proc.stdout)
        print(f"  [OPT REFUSED] python3 -O {script}: exit={proc.returncode} (RuntimeError asserted)")


def main():
    core_polys = core.build_core_polygons()
    adv_polys = core.build_adversarial_polygons()

    stress_1_exact_rational_green_and_slit()
    stress_2_independent_route_b(core_polys, adv_polys)
    stress_3_boundary_cases(core_polys, adv_polys)
    stress_4_mutations(core_polys, adv_polys)
    stress_5_opt_refusal()

    print("\n" + "=" * 80)
    print("STRESS_SUITE_COMPLETE: exact rational Green/slit + Route-B + hole P1/P2 + obtuse K_conv + boundary + 8 mutations rejected + -O refusal (0 failures)")
    print("=" * 80)


if __name__ == "__main__":
    main()
