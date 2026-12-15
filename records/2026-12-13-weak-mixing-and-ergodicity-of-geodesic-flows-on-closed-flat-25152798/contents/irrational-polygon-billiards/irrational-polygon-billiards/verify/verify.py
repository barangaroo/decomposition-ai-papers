#!/usr/bin/env python3
"""
Auxiliary numerical sanity and algebraic verification suite for:
  "Weak Mixing and Ergodicity of Geodesic Flows on Closed Flat Cone Surfaces
   and Multiply-Connected Polygonal Billiards"

NOTE ON SCOPE:
  Theorem 1 and Corollary 2 in the accompanying paper are proved analytically
  on paper and do NOT depend on this script. This script performs auxiliary
  floating-point numerical sanity checks and algebraic checks for Appendix A
  (Theorem 12, Symmetric Lozenge Dual-Kernel) and Proposition 10 (planar Green's
  theorem identity) across 11 simple polygons (5 core + 6 adversarial geometries)
  and 1 multiply-connected rotated-hole domain; it is NOT a formal proof of
  Theorem 1, Corollary 2, or Theorem 12. Every summary line is printed only
  after all assertions pass.

Checks implemented (every check asserts):
  1. Symmetric Lozenge geometry (P1) and zero-leakage isolation (P2) under the
     mandatory small-scale bound 0 < eps < 0.5 * eta_min on all 11 polygons.
  2. Worst-case seam gluing (P3) at q = v_i + (K_loz + 0.02)*eps*t_i and
     high-density local-patch adjoint checks (P4)-(P5) (dx <= eps / 3,
     assert nz_tot >= 200, assert nz_safe_tot >= 100) on all 11 polygons:
       - T^(1) == T^sym on safe and SpatiallyZero((K_loz + 2)*eps) inputs,
       - global L^2 self-adjointness of T^sym on unsupported inputs h,
       - genuine non-self-adjointness and non-X-skew-adjointness of T^(1) on
         unsupported inputs near the reflex vertex of P3b,
       - exact X and Y skew-adjointness of T^(1) against SpatiallyZero g.
  3. Annular vertex-cutoff O(1) energy scaling (lambda = 2.5), Green's theorem
     non-vanishing of affine reflection offsets across all 11 polygons, and
     a multiply-connected square minus sqrt(2)-rotated square hole.
  4. Angular Fourier Cauchy-Riemann cancellation across reflex seam e_3 of P3b
     (both analytic crossing mode and genuine S_eps^loz smoothed field) and
     weak-mixing spectral telescope / localized energy inequality (lambda = 0, 2.5).
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import math
import warnings
import numpy as np

warnings.filterwarnings("ignore", category=RuntimeWarning)

_TRAPEZOID = getattr(np, "trapezoid", None) or np.trapz


# ---------------------------------------------------------------------------
# Polygon geometry utilities (2D simple polygon in CCW vertex order)
# ---------------------------------------------------------------------------

class SimplePolygon:
    def __init__(self, name, vertices):
        self.name = name
        self.V = np.asarray(vertices, dtype=np.float64)
        self.N = len(self.V)
        assert self.N >= 3, f"{name}: need at least 3 vertices"

        x, y = self.V[:, 0], self.V[:, 1]
        self.area = 0.5 * float(np.sum(x * np.roll(y, -1) - np.roll(x, -1) * y))
        assert self.area > 0.0, f"{name}: vertices not CCW (area={self.area})"

        self.E = np.roll(self.V, -1, axis=0) - self.V
        self.lengths = np.linalg.norm(self.E, axis=1)
        assert float(np.min(self.lengths)) > 1e-12, f"{name}: degenerate edge"
        self.tangents = self.E / self.lengths[:, None]
        self.inward_normals = np.stack([-self.tangents[:, 1], self.tangents[:, 0]], axis=1)
        self.outward_normals = -self.inward_normals

        # Interior angles alpha_i in (0, 2*pi)
        self.angles = np.zeros(self.N)
        for i in range(self.N):
            u = self.tangents[i]
            w = -self.tangents[(i - 1) % self.N]
            cross = u[0] * w[1] - u[1] * w[0]
            dot = u[0] * w[0] + u[1] * w[1]
            ang = math.atan2(cross, dot)
            if ang <= 0.0:
                ang += 2.0 * math.pi
            self.angles[i] = ang

        # Verify angle sum equals (N - 2)*pi for simple polygon
        assert abs(float(np.sum(self.angles)) - (self.N - 2) * math.pi) < 1e-9, (
            f"{name}: angle sum mismatch"
        )

        self.is_convex = bool(np.all(self.angles < math.pi - 1e-12))
        self.has_reflex = bool(np.any(self.angles > math.pi + 1e-12))
        self.diam = max(
            float(np.linalg.norm(self.V[i] - self.V[j]))
            for i in range(self.N)
            for j in range(i + 1, self.N)
        )
        self._build_lozenges()

    @staticmethod
    def _dist_seg_seg(a1, a2, b1, b2):
        """Exact Euclidean distance between two closed line segments."""
        def orient(p, q, r):
            return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])

        o1, o2 = orient(a1, a2, b1), orient(a1, a2, b2)
        o3, o4 = orient(b1, b2, a1), orient(b1, b2, a2)
        if o1 * o2 < 0.0 and o3 * o4 < 0.0:
            return 0.0

        def pt_seg(p, s1, s2):
            d = s2 - s1
            dd = float(np.dot(d, d))
            if dd < 1e-30:
                return float(np.linalg.norm(p - s1))
            t = max(0.0, min(1.0, float(np.dot(p - s1, d)) / dd))
            return float(np.linalg.norm(p - (s1 + t * d)))

        return min(
            pt_seg(a1, b1, b2),
            pt_seg(a2, b1, b2),
            pt_seg(b1, a1, a2),
            pt_seg(b2, a1, a2),
        )

    def _build_lozenges(self):
        min_nonadj = float("inf")
        for i in range(self.N):
            for j in range(i + 1, self.N):
                if (j - i) % self.N in (1, self.N - 1):
                    continue
                d = self._dist_seg_seg(
                    self.V[i], self.V[(i + 1) % self.N],
                    self.V[j], self.V[(j + 1) % self.N],
                )
                min_nonadj = min(min_nonadj, d)
        assert min_nonadj > 1e-12, f"{self.name}: non-adjacent edges touch or cross"
        self.min_nonadj_dist = min_nonadj

        min_v_noninc = float("inf")
        for k in range(self.N):
            for i in range(self.N):
                if k in (i, (i + 1) % self.N):
                    continue
                d = self._dist_seg_seg(
                    self.V[k], self.V[k],
                    self.V[i], self.V[(i + 1) % self.N],
                )
                min_v_noninc = min(min_v_noninc, d)
        assert min_v_noninc > 1e-12, f"{self.name}: vertex touches non-incident edge"
        self.min_v_noninc = min_v_noninc

        self.theta = np.zeros(self.N)
        self.c_slope = np.zeros(self.N)
        self.eta = np.zeros(self.N)
        for i in range(self.N):
            a0 = self.angles[i]
            a1 = self.angles[(i + 1) % self.N]
            wedge = min(a0, 2.0 * math.pi - a0, a1, 2.0 * math.pi - a1)
            self.theta[i] = 0.25 * wedge
            self.c_slope[i] = math.tan(self.theta[i])
            self.eta[i] = 0.25 * min(min_nonadj, min_v_noninc, float(self.lengths[i]))

        self.eta_min = float(np.min(self.eta))

        # Safety factor K_loz matching Theorem 12 (using min_i sin(3*theta_i)
        # across all edges so angles in (2*pi/3, 4*pi/3) are handled safely).
        min_sin_th = float(np.min(np.sin(self.theta)))
        min_sin_3th = float(np.min(np.sin(3.0 * self.theta)))
        min_c = float(np.min(self.c_slope))
        self.K_loz = max(
            2.5 / min_sin_th,
            2.0 + 2.5 / min_sin_3th,
            1.25 * (1.0 + 1.0 / min_c) + 1.0,
            4.5,
        )
        # Mandatory small-scale upper bound for (P2)-(P5): 0 < eps < 0.5 * eta_min
        self.eps_limit = 0.5 * self.eta_min

    def point_to_segment_dist(self, pts, i):
        pts = np.atleast_2d(pts)
        a = self.V[i]
        e = self.E[i]
        L2 = float(np.dot(e, e))
        t = np.clip(((pts - a) @ e) / L2, 0.0, 1.0)
        proj = a + t[:, None] * e[None, :]
        return np.linalg.norm(pts - proj, axis=1)

    def contains_points(self, pts):
        """Vectorized ray-casting strict interior test."""
        pts = np.atleast_2d(pts)
        px, py = pts[:, 0], pts[:, 1]
        inside = np.zeros(len(pts), dtype=bool)
        for i in range(self.N):
            x1, y1 = self.V[i]
            x2, y2 = self.V[(i + 1) % self.N]
            cond = (y1 > py) != (y2 > py)
            x_int = x1 + (py - y1) * (x2 - x1) / np.where(cond, (y2 - y1), 1.0)
            inside ^= cond & (px < x_int)
        for i in range(self.N):
            d = self.point_to_segment_dist(pts, i)
            inside &= d > 1e-13
        return inside

    def clearance(self, pts):
        pts = np.atleast_2d(pts)
        dists = np.linalg.norm(pts[:, None, :] - self.V[None, :, :], axis=2)
        return np.min(dists, axis=1)

    def endpoint_clearance(self, pts, i):
        pts = np.atleast_2d(pts)
        d0 = np.linalg.norm(pts - self.V[i], axis=1)
        d1 = np.linalg.norm(pts - self.V[(i + 1) % self.N], axis=1)
        return np.minimum(d0, d1)

    def signed_height(self, pts, i):
        pts = np.atleast_2d(pts)
        return (pts - self.V[i]) @ self.inward_normals[i]

    def proj_param(self, pts, i):
        pts = np.atleast_2d(pts)
        return (pts - self.V[i]) @ self.tangents[i]

    def in_lozenge(self, pts, i):
        pts = np.atleast_2d(pts)
        s = self.proj_param(pts, i)
        h = np.abs(self.signed_height(pts, i))
        L = self.lengths[i]
        d_end = np.minimum(s, L - s)
        return (s > 0.0) & (s < L) & (h < np.minimum(self.eta[i], self.c_slope[i] * d_end))

    def wall_reflect_points(self, pts, i):
        pts = np.atleast_2d(pts)
        h = self.signed_height(pts, i)
        return pts - 2.0 * h[:, None] * self.inward_normals[i][None, :]

    def reflect_dir(self, v, i):
        v = np.asarray(v, dtype=np.float64)
        return v - 2.0 * float(np.dot(v, self.inward_normals[i])) * self.inward_normals[i]

    def affine_reflection_offset(self, i, origin):
        vi = self.V[i] - origin
        return 2.0 * float(np.dot(vi, self.inward_normals[i])) * self.inward_normals[i]

    def sample_interior(self, n, rng):
        xmin, ymin = self.V.min(axis=0)
        xmax, ymax = self.V.max(axis=0)
        collected = []
        total = 0
        while total < n:
            batch = np.column_stack([
                rng.uniform(xmin, xmax, size=max(n * 2, 2000)),
                rng.uniform(ymin, ymax, size=max(n * 2, 2000)),
            ])
            pts = batch[self.contains_points(batch)]
            if len(pts):
                collected.append(pts)
                total += len(pts)
        return np.vstack(collected)[:n]

    def bbox_grid(self, dx):
        xmin, ymin = self.V.min(axis=0)
        xmax, ymax = self.V.max(axis=0)
        xs = np.arange(xmin + 0.5 * dx, xmax, dx)
        ys = np.arange(ymin + 0.5 * dx, ymax, dx)
        XX, YY = np.meshgrid(xs, ys, indexing="xy")
        pts = np.column_stack([XX.ravel(), YY.ravel()])
        mask = self.contains_points(pts)
        return pts[mask], dx * dx


# ---------------------------------------------------------------------------
# Smooth radial C^\infty_c bump kernel rho_eps and vertex cutoff
# ---------------------------------------------------------------------------

def _bump_raw(r2):
    out = np.zeros_like(r2)
    m = r2 < 1.0 - 1e-12
    out[m] = np.exp(-1.0 / (1.0 - r2[m]))
    return out


def _compute_rho_norm():
    r = np.linspace(0.0, 1.0, 20001)
    vals = _bump_raw(r * r) * (2.0 * math.pi * r)
    return float(_TRAPEZOID(vals, r))


RHO_MASS = _compute_rho_norm()


def kernel_val(diff, eps):
    r2 = np.sum(diff * diff, axis=-1) / (eps * eps)
    return _bump_raw(r2) / (RHO_MASS * eps * eps)


def kernel_grad(diff, eps):
    r2 = np.sum(diff * diff, axis=-1) / (eps * eps)
    out = np.zeros_like(diff)
    m = r2 < 1.0 - 1e-12
    u = 1.0 - r2[m]
    coeff = -2.0 * np.exp(-1.0 / u) / (u * u * RHO_MASS * (eps ** 4))
    out[m] = coeff[:, None] * diff[m]
    return out


def vertex_cutoff_and_grad(poly, pts, R):
    pts = np.atleast_2d(pts)
    M = len(pts)

    def trans(s):
        out = np.zeros_like(s)
        out[s >= 1.0] = 1.0
        m = (s > 1e-12) & (s < 1.0 - 1e-12)
        a = np.exp(-1.0 / s[m])
        b = np.exp(-1.0 / (1.0 - s[m]))
        out[m] = a / (a + b)
        return out

    def trans_deriv(s):
        out = np.zeros_like(s)
        m = (s > 1e-12) & (s < 1.0 - 1e-12)
        sm = s[m]
        a = np.exp(-1.0 / sm)
        b = np.exp(-1.0 / (1.0 - sm))
        da = a / (sm * sm)
        db = -b / ((1.0 - sm) ** 2)
        out[m] = (da * b - a * db) / ((a + b) ** 2)
        return out

    factors = np.ones((poly.N, M))
    fgrads = np.zeros((poly.N, M, 2))
    for k in range(poly.N):
        diff = pts - poly.V[k]
        r = np.linalg.norm(diff, axis=1)
        s = (r - R) / R
        factors[k] = trans(s)
        df = trans_deriv(s) / R
        safe_r = np.where(r > 1e-14, r, 1.0)
        fgrads[k] = (df / safe_r)[:, None] * diff

    val = np.prod(factors, axis=0)
    grad = np.zeros((M, 2))
    for k in range(poly.N):
        other = np.ones(M)
        for j in range(poly.N):
            if j != k:
                other *= factors[j]
        grad += other[:, None] * fgrads[k]
    return val, grad


# ---------------------------------------------------------------------------
# Polygon suites: 5 core polygons + 6 adversarial polygons (Adv1..Adv6)
# ---------------------------------------------------------------------------

def build_core_polygons():
    alpha1 = math.sqrt(2.0)
    top_right_x = 2.0 - 1.0 / math.tan(alpha1)
    p1 = SimplePolygon(
        "P1_Convex_Trapezoid_ParallelSides",
        [(0.0, 0.0), (2.0, 0.0), (top_right_x, 1.0), (0.0, 1.0)],
    )
    p2 = SimplePolygon(
        "P2_Convex_5gon_Generic",
        [(0.0, 0.0), (1.5, 0.0), (2.0, 0.9), (0.85, 1.75), (-0.25, 0.95)],
    )
    p3a = SimplePolygon(
        "P3a_NonConvex_L6gon_Reflex3pi2",
        [(0.0, 0.0), (2.0, 0.0), (2.0 - 1.0 / math.tan(math.sqrt(2.0)), 1.0),
         (1.0, 1.0), (1.0, 2.0), (0.0, 2.0)],
    )
    irrat_tilt = math.sqrt(2.0) - 1.2
    y_tilt = 1.0 - 0.5 * math.tan(irrat_tilt)
    p3b = SimplePolygon(
        "P3b_NonConvex_L6gon_IrrationalReflex",
        [(0.0, 0.0), (2.0, 0.0), (2.0, y_tilt), (1.0, 1.0), (1.0, 2.0), (0.0, 2.0)],
    )
    p4 = SimplePolygon(
        "P4_Adversarial_SharpReflex_CollinearBottom",
        [(0.0, 0.0), (0.8, 0.0), (1.0, 0.9), (1.2, 0.0), (2.2, 0.0),
         (2.0, 1.5), (0.0, 1.5 + 0.1 * math.sqrt(2.0))],
    )
    return [p1, p2, p3a, p3b, p4]


def build_adversarial_polygons():
    adv1 = SimplePolygon(
        "Adv1_UltraSharpReflex_356deg",
        [(0.0, 0.0), (0.96, 0.0), (1.0, 1.095), (1.04, 0.0), (2.0, 0.0),
         (2.0, 1.6), (0.0, 1.6 + 0.07 * math.sqrt(2.0))],
    )
    adv2 = SimplePolygon(
        "Adv2_ThinInteriorWaist",
        [(0.0, 0.0), (3.0, 0.0), (3.0, 1.4), (1.8, 1.4), (1.5, 0.05),
         (1.2, 1.4), (0.0, 1.4 + 0.05 * math.sqrt(2.0))],
    )
    adv3 = SimplePolygon(
        "Adv3_ThinExteriorChannel",
        [(0.0, 0.0), (2.0, 0.0), (2.0, 0.48), (0.6, 0.48), (0.6, 0.52),
         (2.0, 0.52), (2.0, 1.0 + 0.05 * math.sqrt(2.0)), (0.0, 1.0)],
    )
    dy_half = math.tan(math.radians(0.5))
    adv4 = SimplePolygon(
        "Adv4_Near180_And_SharpAcute",
        [(0.0, 0.0), (1.0, 0.0), (2.0, dy_half), (0.15, 0.36 + 0.01 * math.sqrt(2.0))],
    )
    adv5 = SimplePolygon(
        "Adv5_TwinReflexNotch",
        [(0.0, 0.0), (0.65, 0.0), (0.80, 0.72), (0.95, 0.0), (1.45, 0.0),
         (1.65, 0.65), (1.85, 0.0), (2.6, 0.0), (1.85, 0.95),
         (1.3, 3.1 + 0.03 * math.sqrt(2.0)), (0.75, 0.95)],
    )
    adv6 = SimplePolygon(
        "Adv6_True180p5_Reflex",
        [(0.0, 0.0), (1.0, 0.0), (2.0, dy_half),
         (2.0, 1.2 + 0.02 * math.sqrt(2.0)),
         (1.0, 1.2 + 0.01 * math.sqrt(2.0) - math.tan(math.radians(0.9))),
         (0.0, 1.2)],
    )
    return [adv1, adv2, adv3, adv4, adv5, adv6]


def pick_valid_eps(P):
    """Choose a valid scale eps strictly satisfying eps < 0.5 * eta_min and ensuring
    every edge has safe interior points (2 * (K_loz + 0.5) * eps < min_edge_len)."""
    min_L = float(np.min(P.lengths))
    eps_edge = min_L / (2.0 * (P.K_loz + 3.0) + 4.0)
    return min(0.45 * P.eta_min, eps_edge, 0.012)


# ---------------------------------------------------------------------------
# Suite 1: Lozenge Geometry (P1) & Zero-Leakage Isolation (P2)
# ---------------------------------------------------------------------------

def check_lozenge_p1_p2(P, eps, rng_seed=123, enforce_p2=True):
    """Tests (P1) and (P2) on polygon P at scale eps."""
    rng = np.random.default_rng(rng_seed)
    K = P.K_loz
    xmin, ymin = P.V.min(axis=0)
    xmax, ymax = P.V.max(axis=0)

    blocks = [
        np.column_stack([
            rng.uniform(xmin - 0.05, xmax + 0.05, size=25000),
            rng.uniform(ymin - 0.05, ymax + 0.05, size=25000),
        ])
    ]
    for k in range(P.N):
        rad = rng.uniform(0.05 * eps, min(P.diam, 3.0 * K * eps), size=3000)
        ang = rng.uniform(0.0, 2.0 * math.pi, size=3000)
        blocks.append(P.V[k] + np.column_stack([rad * np.cos(ang), rad * np.sin(ang)]))

    for i in range(P.N):
        L = float(P.lengths[i])
        s1 = rng.uniform(0.0, L, size=3000)
        h1 = rng.uniform(-1.2 * P.eta[i], 1.2 * P.eta[i], size=3000)
        blocks.append(
            P.V[i] + s1[:, None] * P.tangents[i][None, :] + h1[:, None] * P.inward_normals[i][None, :]
        )
        s_roof = np.linspace(0.02 * L, 0.98 * L, 400)
        h_roof = P.eta[i] + rng.uniform(1e-6, 0.05 * eps, size=400)
        blocks.append(
            P.V[i] + s_roof[:, None] * P.tangents[i][None, :] + h_roof[:, None] * P.inward_normals[i][None, :]
        )
        h_near = rng.uniform(1e-6, 0.05 * eps, size=400)
        blocks.append(
            P.V[i] + s_roof[:, None] * P.tangents[i][None, :] + h_near[:, None] * P.inward_normals[i][None, :]
        )

    pts = np.vstack(blocks)
    in_D = np.column_stack([P.in_lozenge(pts, i) for i in range(P.N)])
    in_Q = P.contains_points(pts)

    disjoint_viol = int(np.sum(np.sum(in_D, axis=1) > 1))
    interior_escape_viol = 0
    exterior_escape_viol = 0
    dist_viol = 0
    min_leak_ratio = float("inf")

    for i in range(P.N):
        h_i = P.signed_height(pts, i)
        interior_escape_viol += int(np.sum(in_D[:, i] & (h_i > 1e-12) & (~in_Q)))
        Di_Q = pts[in_D[:, i] & in_Q]
        assert len(Di_Q) >= 200, f"{P.name} edge {i}: too few points in D_i cap Q"
        r_Di_Q = P.wall_reflect_points(Di_Q, i)
        exterior_escape_viol += int(np.sum(P.contains_points(r_Di_Q)))

        idx1 = rng.integers(0, len(Di_Q), size=10000)
        idx2 = rng.integers(0, len(Di_Q), size=10000)
        d_dir = np.linalg.norm(Di_Q[idx1] - Di_Q[idx2], axis=1)
        d_ref = np.linalg.norm(Di_Q[idx1] - r_Di_Q[idx2], axis=1)
        dist_viol += int(np.sum(d_ref < d_dir - 1e-12))

        end_clr = P.endpoint_clearance(pts, i)
        safe_out = pts[in_Q & (~in_D[:, i]) & (end_clr > K * eps)]
        if len(safe_out) == 0:
            continue

        bb_min = r_Di_Q.min(axis=0) - 3.5 * eps
        bb_max = r_Di_Q.max(axis=0) + 3.5 * eps
        near_mask = (
            (safe_out[:, 0] >= bb_min[0]) & (safe_out[:, 0] <= bb_max[0])
            & (safe_out[:, 1] >= bb_min[1]) & (safe_out[:, 1] <= bb_max[1])
        )
        cand_x = safe_out[near_mask]
        if len(cand_x) == 0:
            continue

        if len(cand_x) > 1200:
            s_end = np.argsort(P.endpoint_clearance(cand_x, i))[:400]
            s_h = np.argsort(np.abs(P.signed_height(cand_x, i)))[:400]
            s_rnd = rng.choice(len(cand_x), size=400, replace=False)
            cand_x = cand_x[np.unique(np.concatenate([s_end, s_h, s_rnd]))]

        cand_y = r_Di_Q
        if len(cand_y) > 1200:
            sy_end = np.argsort(P.endpoint_clearance(cand_y, i))[:400]
            sy_h = np.argsort(np.abs(P.signed_height(cand_y, i)))[:400]
            sy_rnd = rng.choice(len(cand_y), size=400, replace=False)
            cand_y = cand_y[np.unique(np.concatenate([sy_end, sy_h, sy_rnd]))]

        dmat = np.linalg.norm(cand_x[:, None, :] - cand_y[None, :, :], axis=2)
        min_d = float(np.min(dmat))
        min_leak_ratio = min(min_leak_ratio, min_d / eps)

    assert disjoint_viol == 0, f"{P.name}: D_i cap D_j violation ({disjoint_viol})"
    assert interior_escape_viol == 0, f"{P.name}: D_i^+ outside Q ({interior_escape_viol})"
    assert exterior_escape_viol == 0, f"{P.name}: R_i(D_i cap Q) inside Q ({exterior_escape_viol})"
    assert dist_viol == 0, f"{P.name}: dist_le_reflected_dist violation ({dist_viol})"
    if enforce_p2:
        assert min_leak_ratio > 2.0, (
            f"{P.name}: (P2) violated at eps={eps:.6f} (eps/eta_min={eps/P.eta_min:.3f}): "
            f"min_d/eps={min_leak_ratio:.4f} <= 2.0"
        )
    return disjoint_viol, interior_escape_viol, exterior_escape_viol, dist_viol, min_leak_ratio


def suite_1_lozenge_p1_p2(all_polys):
    print("=" * 80)
    print("SUITE 1: Lozenge Geometry (P1) & Zero-Leakage Isolation (P2) on ALL 11 Polygons")
    print("         Enforces 0 < eps < 0.5 * eta_min and endpoint-clearance > K_loz * eps")
    print("=" * 80)
    min_ratio = float("inf")
    max_ratio = 0.0
    for idx, P in enumerate(all_polys):
        eps = pick_valid_eps(P)
        assert eps < P.eps_limit
        dv, iv, ev, rv, ratio = check_lozenge_p1_p2(P, eps, rng_seed=100 + idx, enforce_p2=True)
        min_ratio = min(min_ratio, ratio)
        max_ratio = max(max_ratio, ratio)
        print(
            f"  {P.name:44s} | K={P.K_loz:6.2f} eps/eta={eps/P.eta_min:.2f} | "
            f"P1=({dv},{iv},{ev},{rv}) | min_d/eps={ratio:5.2f} > 2.0 | OK"
        )
    assert min_ratio > 2.0
    print(f"  Summary: 11/11 polygons satisfy (P1)=(0,0,0,0) and min_d/eps in [{min_ratio:.2f}, {max_ratio:.2f}] > 2.0")


# ---------------------------------------------------------------------------
# Suite 2: Worst-Case Seam Gluing (P3) & High-Density Local Adjoints (P4)-(P5)
# ---------------------------------------------------------------------------

def suite_2_seam_and_adjoints(all_polys):
    print("\n" + "=" * 80)
    print("SUITE 2: Worst-Case Seam Gluing (P3) & High-Density Local Adjoints (P4)-(P5)")
    print("         Enforces dx <= eps / 3, assert nz_tot >= 200, and unsupported h test")
    print("=" * 80)

    v0 = np.array([math.cos(0.73), math.sin(0.73)])
    t0 = np.array([-v0[1], v0[0]])

    def f_eval(pts, v, b):
        phase = 2.3 * pts[:, 0] - 1.7 * pts[:, 1] + 0.7 * b
        return np.exp(1j * phase) * (v[0] + 0.3j * v[1]) * (1.0 + 0.2 * pts[:, 0] * pts[:, 1])

    def h_unsupp_eval(pts, v, b):
        phase = -1.9 * pts[:, 0] + 2.4 * pts[:, 1] - 0.6 * b
        return np.exp(1j * phase) * (v[1] + 0.4j * v[0]) * (0.8 - 0.15 * pts[:, 0] + 0.25 * pts[:, 1])

    p3b_asymmetry_verified = False
    nz_min = 10 ** 9
    nz_max = 0
    seam_max = 0.0
    tsym_max = 0.0
    xy_max = 0.0

    for P in all_polys:
        eps = pick_valid_eps(P)
        assert eps < P.eps_limit
        K = P.K_loz
        A = (K + 2.0) * eps

        def g_supp_eval(pts, v, b):
            c = P.clearance(pts)
            val = np.exp(1j * (-1.1 * pts[:, 0] + 2.9 * pts[:, 1] - 0.4 * b)) * (v[1] - 0.5j * v[0])
            return np.where(c >= A, val, 0.0 + 0.0j)

        max_seam_err = 0.0
        circle_angles = np.linspace(0.0, 2.0 * math.pi, 180, endpoint=False)
        unit_circle = np.column_stack([np.cos(circle_angles), np.sin(circle_angles)])

        for i in range(P.N):
            s_near = (K + 0.02) * eps
            seam_qs = [
                0.5 * (P.V[i] + P.V[(i + 1) % P.N]),
                P.V[i] + s_near * P.tangents[i],
                P.V[(i + 1) % P.N] - s_near * P.tangents[i],
            ]
            for q in seam_qs:
                assert float(P.endpoint_clearance(q, i)[0]) > K * eps
                ring = q[None, :] + (1.249 * eps) * unit_circle
                assert bool(np.all(P.in_lozenge(ring, i))), f"{P.name} edge {i}: B(q, 1.249*eps) escaped D_i"
                for j in range(P.N):
                    if j == i:
                        continue
                    assert not bool(np.any(P.in_lozenge(ring, j))), f"{P.name} edge {i}: ring touched D_{j}"

                x_in = q + 0.24 * eps * P.inward_normals[i]
                x_out = P.wall_reflect_points(x_in, i)[0]
                h_loc = eps / 12.0
                u_vals = np.arange(-1.5 * eps, 1.5 * eps + 1e-12, h_loc)
                w_vals = np.arange(0.5 * h_loc, 1.5 * eps, h_loc)
                UU, WW = np.meshgrid(u_vals, w_vals, indexing="xy")
                loc_pts = (
                    q[None, :]
                    + UU.ravel()[:, None] * P.tangents[i][None, :]
                    + WW.ravel()[:, None] * P.inward_normals[i][None, :]
                )
                loc_pts = loc_pts[P.contains_points(loc_pts)]
                dA_loc = h_loc * h_loc
                v_ref = P.reflect_dir(v0, i)

                val_in = np.sum(kernel_val(x_in - loc_pts, eps) * f_eval(loc_pts, v0, 0)) * dA_loc
                val_out = np.sum(kernel_val(x_out - loc_pts, eps) * f_eval(loc_pts, v_ref, 1)) * dA_loc
                for j in range(P.N):
                    m_j = P.in_lozenge(loc_pts, j)
                    if np.any(m_j):
                        pts_j = loc_pts[m_j]
                        rj = P.wall_reflect_points(pts_j, j)
                        val_in += np.sum(
                            kernel_val(x_in - rj, eps) * f_eval(pts_j, P.reflect_dir(v0, j), 1)
                        ) * dA_loc
                        val_out += np.sum(
                            kernel_val(x_out - rj, eps) * f_eval(pts_j, P.reflect_dir(v_ref, j), 0)
                        ) * dA_loc
                max_seam_err = max(max_seam_err, abs(val_in - val_out))

        dx = eps / 3.2
        assert dx <= eps / 3.0 + 1e-15

        v_focus = int(np.argmax(P.angles)) if P.has_reflex else 0
        incident_edges = [(v_focus - 1) % P.N, v_focus]

        patch_sets = []
        v_pt = P.V[v_focus]
        rad_v = 2.5 * eps
        xs_v = np.arange(v_pt[0] - rad_v, v_pt[0] + rad_v + 1e-12, dx)
        ys_v = np.arange(v_pt[1] - rad_v, v_pt[1] + rad_v + 1e-12, dx)
        XX, YY = np.meshgrid(xs_v, ys_v, indexing="xy")
        pts_v = np.column_stack([XX.ravel(), YY.ravel()])
        patch_sets.append(pts_v[P.contains_points(pts_v)])

        for ei in incident_edges:
            L = float(P.lengths[ei])
            s_safe = min(0.5 * L, (K + 3.0) * eps)
            q_safe = (
                P.V[ei] + s_safe * P.tangents[ei]
                if ei == v_focus
                else P.V[(ei + 1) % P.N] - s_safe * P.tangents[ei]
            )
            us = np.arange(-2.2 * eps, 2.2 * eps + 1e-12, dx)
            ws = np.arange(0.5 * dx, 2.5 * eps + 1e-12, dx)
            UU, WW = np.meshgrid(us, ws, indexing="xy")
            pts_e = (
                q_safe[None, :]
                + UU.ravel()[:, None] * P.tangents[ei][None, :]
                + WW.ravel()[:, None] * P.inward_normals[ei][None, :]
            )
            patch_sets.append(pts_e[P.contains_points(pts_e)])

        grid = np.vstack(patch_sets)
        _, uniq_idx = np.unique(np.round(grid * 1e9).astype(np.int64), axis=0, return_index=True)
        grid = grid[np.sort(uniq_idx)]
        clr_grid = P.clearance(grid)
        safe_mask = clr_grid >= (K + 1.0) * eps

        nz_tot = 0
        nz_safe_tot = 0
        max_T1_vs_Tsym_safe = 0.0
        max_Tsym_unsupp_sym = 0.0
        max_X_skew_supp = 0.0
        max_Y_skew_supp = 0.0
        max_T1_unsupp_sym = 0.0
        max_T1_unsupp_Xskew = 0.0

        for i in incident_edges:
            in_Di = P.in_lozenge(grid, i)
            idx_Di = np.where(in_Di)[0]
            assert len(idx_Di) >= 20, f"{P.name} edge {i}: too few patch points in D_i"
            r_grid_i = P.wall_reflect_points(grid, i)

            v1 = P.reflect_dir(v0, i)
            t1 = np.array([v1[1], -v1[0]])
            assert float(np.linalg.norm(P.reflect_dir(t0, i) - t1)) < 1e-13

            f0 = f_eval(grid, v0, 0)
            f1 = f_eval(grid, v1, 1)
            h0 = h_unsupp_eval(grid, v0, 0)
            h1 = h_unsupp_eval(grid, v1, 1)
            g0 = g_supp_eval(grid, v0, 0)
            g1 = g_supp_eval(grid, v1, 1)

            diff_all_Di = grid[:, None, :] - r_grid_i[None, idx_Di, :]
            K_val = kernel_val(diff_all_Di, eps)
            K_grd = kernel_grad(diff_all_Di, eps)

            nz_tot += int(np.sum(K_val > 0.0))
            nz_safe_tot += int(np.sum(K_val[safe_mask, :] > 0.0))

            T1_f0 = K_val @ f1[idx_Di]
            T1_f1 = K_val @ f0[idx_Di]
            Tsym_f0 = np.where(in_Di, T1_f0, 0.0)
            Tsym_f1 = np.where(in_Di, T1_f1, 0.0)

            T1_h0 = K_val @ h1[idx_Di]
            T1_h1 = K_val @ h0[idx_Di]
            Tsym_h0 = np.where(in_Di, T1_h0, 0.0)
            Tsym_h1 = np.where(in_Di, T1_h1, 0.0)

            T1_g0 = K_val @ g1[idx_Di]
            T1_g1 = K_val @ g0[idx_Di]
            Tsym_g0 = np.where(in_Di, T1_g0, 0.0)
            Tsym_g1 = np.where(in_Di, T1_g1, 0.0)

            max_T1_vs_Tsym_safe = max(
                max_T1_vs_Tsym_safe,
                float(np.max(np.abs(T1_f0[safe_mask] - Tsym_f0[safe_mask]))),
                float(np.max(np.abs(T1_f1[safe_mask] - Tsym_f1[safe_mask]))),
                float(np.max(np.abs(T1_g0 - Tsym_g0))),
                float(np.max(np.abs(T1_g1 - Tsym_g1))),
            )

            lhs_sym = np.vdot(h0, Tsym_f0) + np.vdot(h1, Tsym_f1)
            rhs_sym = np.vdot(Tsym_h0, f0) + np.vdot(Tsym_h1, f1)
            max_Tsym_unsupp_sym = max(
                max_Tsym_unsupp_sym,
                abs(lhs_sym - rhs_sym) / max(1.0, abs(lhs_sym)),
            )

            lhs_t1 = np.vdot(h0, T1_f0) + np.vdot(h1, T1_f1)
            rhs_t1 = np.vdot(T1_h0, f0) + np.vdot(T1_h1, f1)
            max_T1_unsupp_sym = max(
                max_T1_unsupp_sym,
                abs(lhs_t1 - rhs_t1) / max(1.0, abs(lhs_t1)),
            )

            KX0 = np.einsum("ijk,k->ij", K_grd, v0)
            KX1 = np.einsum("ijk,k->ij", K_grd, v1)
            XT1_f0, XT1_f1 = KX0 @ f1[idx_Di], KX1 @ f0[idx_Di]
            XT1_g0, XT1_g1 = KX0 @ g1[idx_Di], KX1 @ g0[idx_Di]
            XT1_h0, XT1_h1 = KX0 @ h1[idx_Di], KX1 @ h0[idx_Di]

            pair_X = (np.vdot(g0, XT1_f0) + np.vdot(g1, XT1_f1)) + (
                np.vdot(XT1_g0, f0) + np.vdot(XT1_g1, f1)
            )
            scale_X = max(1.0, abs(np.vdot(g0, XT1_f0)) + abs(np.vdot(g1, XT1_f1)))
            max_X_skew_supp = max(max_X_skew_supp, abs(pair_X) / scale_X)

            pair_X_unsupp = (np.vdot(h0, XT1_f0) + np.vdot(h1, XT1_f1)) + (
                np.vdot(XT1_h0, f0) + np.vdot(XT1_h1, f1)
            )
            scale_Xu = max(1.0, abs(np.vdot(h0, XT1_f0)) + abs(np.vdot(h1, XT1_f1)))
            max_T1_unsupp_Xskew = max(max_T1_unsupp_Xskew, abs(pair_X_unsupp) / scale_Xu)

            KY0 = np.einsum("ijk,k->ij", K_grd, t0)
            KY1 = np.einsum("ijk,k->ij", K_grd, t1)
            YT1_f0, YT1_f1 = KY0 @ f1[idx_Di], KY1 @ f0[idx_Di]
            YT1_g0, YT1_g1 = KY0 @ g1[idx_Di], KY1 @ g0[idx_Di]
            pair_Y = (np.vdot(g0, YT1_f0) + np.vdot(g1, YT1_f1)) + (
                np.vdot(YT1_g0, f0) + np.vdot(YT1_g1, f1)
            )
            scale_Y = max(1.0, abs(np.vdot(g0, YT1_f0)) + abs(np.vdot(g1, YT1_f1)))
            max_Y_skew_supp = max(max_Y_skew_supp, abs(pair_Y) / scale_Y)

        assert nz_tot >= 200, f"{P.name}: vacuous grid (nz_tot={nz_tot} < 200)"
        assert nz_safe_tot >= 100, f"{P.name}: vacuous safe grid (nz_safe_tot={nz_safe_tot} < 100)"
        assert max_seam_err < 1e-11, f"{P.name}: seam err {max_seam_err}"
        assert max_T1_vs_Tsym_safe < 1e-13, f"{P.name}: T1-Tsym safe err {max_T1_vs_Tsym_safe}"
        assert max_Tsym_unsupp_sym < 1e-12, f"{P.name}: Tsym unsupp sym err {max_Tsym_unsupp_sym}"
        assert max_X_skew_supp < 1e-11, f"{P.name}: X skew err {max_X_skew_supp}"
        assert max_Y_skew_supp < 1e-11, f"{P.name}: Y skew err {max_Y_skew_supp}"

        if P.name == "P3b_NonConvex_L6gon_IrrationalReflex":
            assert max_T1_unsupp_sym > 1e-5
            assert max_T1_unsupp_Xskew > 1e-4
            p3b_asymmetry_verified = True

        nz_min = min(nz_min, nz_tot)
        nz_max = max(nz_max, nz_tot)
        seam_max = max(seam_max, max_seam_err)
        tsym_max = max(tsym_max, max_Tsym_unsupp_sym)
        xy_max = max(xy_max, max_X_skew_supp, max_Y_skew_supp)

        print(
            f"  {P.name:44s} | nz={nz_tot:5d} | seam<1e-11 | T1-Tsym=0 | "
            f"Tsym(h)<1e-12 | X/Y<1e-11 | T1(h)>{1e-6 if max_T1_unsupp_sym > 1e-6 else 0:.0e}"
        )

    assert p3b_asymmetry_verified
    print(
        f"  Summary: 11/11 polygons satisfy (P3)-(P5), nz in [{nz_min}, {nz_max}], "
        f"seam < 1e-11, Tsym(h) < 1e-12, X/Y skew < 1e-11, P3b T1(h) asymmetry confirmed"
    )


# ---------------------------------------------------------------------------
# Suite 3: Cutoff O(1) Energy, Green's Theorem, & Multiply-Connected Hole
# ---------------------------------------------------------------------------

def suite_3_cutoff_green_and_holes(core_polys, all_polys):
    print("\n" + "=" * 80)
    print("SUITE 3: Cutoff O(1) Energy (lambda=2.5), Green's Theorem Offsets, & Rotated Hole")
    print("=" * 80)
    v0 = np.array([math.cos(0.41), math.sin(0.41)])
    lam = 2.5

    for P in core_polys:
        area_ratios = []
        energy_vals = []
        for R in [0.06, 0.03, 0.015]:
            if 2.0 * R >= 0.9 * min(P.min_v_noninc, float(np.min(P.lengths))):
                continue
            dx = R / 8.0
            grid, dA = P.bbox_grid(dx)
            clr = P.clearance(grid)
            area_2R = float(np.sum(clr <= 2.0 * R)) * dA
            exact_area_2R = 0.5 * float(np.sum(P.angles)) * ((2.0 * R) ** 2)
            area_ratios.append(area_2R / exact_area_2R)

            chi, gchi = vertex_cutoff_and_grad(P, grid, R)
            fval = np.exp(1j * lam * (grid @ v0))
            Aw = (gchi @ v0) * fval
            grad_w = gchi * fval[:, None] + (chi * 1j * lam * fval)[:, None] * v0[None, :]
            E_mask = (clr >= R) & (clr <= 2.0 * R)
            norm_Aw = math.sqrt(float(np.sum(np.abs(Aw) ** 2)) * dA / P.area)
            norm_E_grad = math.sqrt(float(np.sum(np.sum(np.abs(grad_w[E_mask]) ** 2, axis=1))) * dA / P.area)
            energy_vals.append(math.sqrt(norm_Aw * norm_E_grad))

        assert len(energy_vals) == 3
        assert all(0.95 <= r <= 1.05 for r in area_ratios)
        assert max(energy_vals) / min(energy_vals) < 1.05
        print(
            f"  [Cutoff] {P.name:42s} | area_ratio={[round(r, 4) for r in area_ratios]} | "
            f"O(1)_energy={[round(e, 4) for e in energy_vals]}"
        )

    for P in all_polys:
        irrat = [
            k for k in range(P.N)
            if not any(abs((P.angles[k] / math.pi) * q - round((P.angles[k] / math.pi) * q)) < 1e-6 for q in range(1, 13))
        ]
        assert len(irrat) >= 1, f"{P.name}: expected irrational vertex"
        reflex_irrat = [k for k in irrat if P.angles[k] > math.pi]
        v_star = reflex_irrat[0] if reflex_irrat else irrat[0]
        origin = P.V[v_star]

        d_norms = [float(np.linalg.norm(P.affine_reflection_offset(i, origin))) for i in range(P.N)]
        inc_d = max(d_norms[v_star], d_norms[(v_star - 1) % P.N])
        green_sum = sum(
            float(P.lengths[i]) * float(np.dot(P.V[i] - origin, P.outward_normals[i]))
            for i in range(P.N)
        )
        green_err = abs(green_sum - 2.0 * P.area)
        max_d = max(d_norms)
        u_rot = P.reflect_dir(P.reflect_dir(np.array([1.0, 0.0]), v_star), (v_star - 1) % P.N)
        rot_angle = math.atan2(u_rot[1], u_rot[0]) % (2.0 * math.pi)
        hol_err = min(
            abs(((rot_angle - (2.0 * P.angles[v_star]) % (2 * math.pi) + math.pi) % (2 * math.pi)) - math.pi),
            abs(((rot_angle - (-2.0 * P.angles[v_star]) % (2 * math.pi) + math.pi) % (2 * math.pi)) - math.pi),
        )
        assert inc_d < 1e-13 and max_d > 0.1 and green_err < 1e-12 and hol_err < 1e-12
    print(f"  [Green]  All {len(all_polys)} polygons verified: inc |d_k| < 1e-13, max |d_k| > 0.1, Green/hol err < 1e-12.")

    # Multiply-connected domain: (0,3)^2 minus sqrt(2)-rotated square hole of side 0.8
    outer = np.array([[0.0, 0.0], [3.0, 0.0], [3.0, 3.0], [0.0, 3.0]])
    alpha = math.sqrt(2.0)
    c, s = math.cos(alpha), math.sin(alpha)
    rot = np.array([[c, -s], [s, c]])
    base_sq = np.array([[-0.4, -0.4], [-0.4, 0.4], [0.4, 0.4], [0.4, -0.4]])  # CW
    inner = np.array([1.5, 1.5]) + base_sq @ rot.T
    t_in = inner[1] - inner[0]
    t_in /= np.linalg.norm(t_in)
    p_star = inner[0] + (-inner[0, 1] / t_in[1]) * t_in

    edges = [(outer[k], outer[(k + 1) % 4]) for k in range(4)] + [
        (inner[k], inner[(k + 1) % 4]) for k in range(4)
    ]
    d_norms = []
    green_sum = 0.0
    for a, b in edges:
        e = b - a
        L = float(np.linalg.norm(e))
        t = e / L
        n_in = np.array([-t[1], t[0]])
        n_out = -n_in
        d_norms.append(float(np.linalg.norm(2.0 * float(np.dot(a - p_star, n_in)) * n_in)))
        green_sum += L * float(np.dot(a - p_star, n_out))
    exact_area = 9.0 - 0.64
    green_err = abs(green_sum - 2.0 * exact_area)
    assert d_norms[0] < 1e-13 and d_norms[4] < 1e-13 and max(d_norms) > 1.0 and green_err < 1e-12
    print(
        f"  [Hole]   (0,3)^2 minus sqrt(2)-rotated hole: all 8 vertex angles rational (90/270 deg), "
        f"max |d_k|={max(d_norms):.4f}, Green err < 1e-12"
    )


# ---------------------------------------------------------------------------
# Suite 4: Angular Fourier CR Cancellation & Spectral Telescope on P3b
# ---------------------------------------------------------------------------

def suite_4_fourier_cr_and_spectral_telescope(p3b):
    print("\n" + "=" * 80)
    print("SUITE 4: Angular Fourier CR Cancellation & Spectral Telescope on P3b")
    print("         (Analytic crossing mode + genuine S_eps^loz smoothed field across e_3)")
    print("=" * 80)
    assert p3b.has_reflex
    q3 = np.array([1.0, 1.5])

    dx = 0.005
    grid, dA = p3b.bbox_grid(dx)
    r0 = 0.30

    def mode_derivs(z):
        d = z - q3[None, :]
        r2 = np.sum(d * d, axis=1) / (r0 * r0)
        m = r2 < 1.0 - 1e-12
        gx = np.zeros(len(z), dtype=np.complex128)
        gy = np.zeros(len(z), dtype=np.complex128)
        u = 1.0 - r2[m]
        bump = np.exp(-1.0 / u)
        db = -bump / (u * u)
        poly = 1.0 + 0.7 * d[m, 0] + 0.5j * d[m, 1] + 0.4 * d[m, 0] * d[m, 1]
        gx[m] = db * (2.0 * d[m, 0] / (r0 * r0)) * poly + bump * (0.7 + 0.4 * d[m, 1])
        gy[m] = db * (2.0 * d[m, 1] / (r0 * r0)) * poly + bump * (0.5j + 0.4 * d[m, 0])
        return 0.5 * (gx - 1j * gy), 0.5 * (gx + 1j * gy)

    dz0, dzbar0 = mode_derivs(grid)
    dz1, dzbar1 = mode_derivs(p3b.wall_reflect_points(grid, 3))
    norm_dz0 = float(np.sum(np.abs(dz0) ** 2)) * dA
    norm_dzb0 = float(np.sum(np.abs(dzbar0) ** 2)) * dA
    norm_dz = norm_dz0 + float(np.sum(np.abs(dz1) ** 2)) * dA
    norm_dzb = norm_dzb0 + float(np.sum(np.abs(dzbar1) ** 2)) * dA
    rel_s0 = abs(norm_dz0 - norm_dzb0) / norm_dz
    rel_dbl = abs(norm_dz - norm_dzb) / norm_dz
    assert rel_s0 > 1e-2 and rel_dbl < 1e-8
    print(f"  Analytic seam-crossing mode across e_3: single-sheet={rel_s0:.4f}, double < 1e-8 (OK)")

    eps_s = 0.015
    assert eps_s < p3b.eps_limit and float(p3b.clearance(q3)[0]) > p3b.K_loz * eps_s
    h_s = 0.003
    xs = np.arange(q3[0] - 0.12 + 0.5 * h_s, q3[0], h_s)
    ys = np.arange(q3[1] - 0.12 + 0.5 * h_s, q3[1] + 0.12, h_s)
    XX, YY = np.meshgrid(xs, ys, indexing="xy")
    Q_loc = np.column_stack([XX.ravel(), YY.ravel()])
    Q_loc = Q_loc[np.linalg.norm(Q_loc - q3[None, :], axis=1) < 0.11]
    assert bool(np.all(p3b.contains_points(Q_loc))) and bool(np.all(p3b.in_lozenge(Q_loc, 3)))
    dA_s = h_s * h_s

    d_loc = Q_loc - q3[None, :]
    src_mask = np.linalg.norm(d_loc, axis=1) < 0.075
    Y_src = Q_loc[src_mask]
    d_src = d_loc[src_mask]
    f0_src = (1.0 + 4.0 * d_src[:, 0] - 6.0j * d_src[:, 1]) * np.exp(
        1j * 22.0 * d_src[:, 1] - 40.0 * np.sum(d_src * d_src, axis=1)
    )
    f1_src = (-0.6 + 5.0j * d_src[:, 0] + 4.0 * d_src[:, 1]) * np.exp(
        -1j * 18.0 * d_src[:, 1] - 40.0 * np.sum(d_src * d_src, axis=1)
    )

    R_Y_src = p3b.wall_reflect_points(Y_src, 3)
    Kg_dir = kernel_grad(Q_loc[:, None, :] - Y_src[None, :, :], eps_s) * dA_s
    Kg_ref = kernel_grad(Q_loc[:, None, :] - R_Y_src[None, :, :], eps_s) * dA_s

    gx0 = Kg_dir[:, :, 0] @ f0_src + Kg_ref[:, :, 0] @ f1_src
    gy0 = Kg_dir[:, :, 1] @ f0_src + Kg_ref[:, :, 1] @ f1_src
    gx1 = Kg_dir[:, :, 0] @ f1_src + Kg_ref[:, :, 0] @ f0_src
    gy1 = Kg_dir[:, :, 1] @ f1_src + Kg_ref[:, :, 1] @ f0_src

    dz_s0, dzb_s0 = 0.5 * (gx0 - 1j * gy0), 0.5 * (gx0 + 1j * gy0)
    dz_s1, dzb_s1 = 0.5 * (-gx1 - 1j * gy1), 0.5 * (-gx1 + 1j * gy1)
    n_dz_s0 = float(np.sum(np.abs(dz_s0) ** 2)) * dA_s
    n_dzb_s0 = float(np.sum(np.abs(dzb_s0) ** 2)) * dA_s
    n_dz_tot = n_dz_s0 + float(np.sum(np.abs(dz_s1) ** 2)) * dA_s
    n_dzb_tot = n_dzb_s0 + float(np.sum(np.abs(dzb_s1) ** 2)) * dA_s
    rel_loz_s0 = abs(n_dz_s0 - n_dzb_s0) / n_dz_tot
    rel_loz_dbl = abs(n_dz_tot - n_dzb_tot) / n_dz_tot
    assert rel_loz_s0 > 1e-2 and rel_loz_dbl < 1e-8
    print(f"  Genuine S_eps^loz smoothed field across e_3: single-sheet={rel_loz_s0:.4f}, double < 1e-8 (OK)")

    Z_all = np.vstack([grid, p3b.wall_reflect_points(grid, 3)])
    D_all = Z_all - q3[None, :]
    rad2 = np.sum(D_all * D_all, axis=1) / (r0 * r0)
    in_disk = rad2 < 1.0 - 1e-12
    D_d = D_all[in_disk]
    u = 1.0 - rad2[in_disk]
    bump = np.exp(-1.0 / u)
    dbx = (-bump / (u * u)) * (2.0 * D_d[:, 0] / (r0 * r0))
    dby = (-bump / (u * u)) * (2.0 * D_d[:, 1] / (r0 * r0))

    N_TH = 64
    thetas = np.linspace(0.0, 2.0 * math.pi, N_TH, endpoint=False)
    for lam in [0.0, 2.5]:
        phase = lam * (D_d[:, 0:1] * np.cos(thetas)[None, :] + D_d[:, 1:2] * np.sin(thetas)[None, :])
        amp = 1.0 + 0.3 * np.cos(2.0 * thetas) + 0.2j * np.sin(thetas)
        e_ph = np.exp(1j * phase) * amp[None, :]
        w_val = bump[:, None] * e_ph
        wx = (dbx[:, None] + bump[:, None] * (1j * lam * np.cos(thetas)[None, :])) * e_ph
        wy = (dby[:, None] + bump[:, None] * (1j * lam * np.sin(thetas)[None, :])) * e_ph

        W_h = np.fft.fft(w_val, axis=1) / N_TH
        Wx_h = np.fft.fft(wx, axis=1) / N_TH
        Wy_h = np.fft.fft(wy, axis=1) / N_TH
        dW_h = 0.5 * (Wx_h - 1j * Wy_h)
        dbW_h = 0.5 * (Wx_h + 1j * Wy_h)

        Aw_n2, gw_n2 = 0.0, 0.0
        D_j, C_j, w_n2 = {}, {}, {}
        for j in range(-20, 21):
            idx = j % N_TH
            D_j[j] = float(np.sum(np.abs(dW_h[:, idx]) ** 2)) * dA
            w_n2[j] = float(np.sum(np.abs(W_h[:, idx]) ** 2)) * dA
            gw_n2 += 2.0 * (
                float(np.sum(np.abs(dW_h[:, idx]) ** 2)) + float(np.sum(np.abs(dbW_h[:, idx]) ** 2))
            ) * dA
        for j in range(-18, 18):
            im, i0, ip = (j - 1) % N_TH, j % N_TH, (j + 1) % N_TH
            Aw_j = dW_h[:, im] + dbW_h[:, ip] - 1j * lam * W_h[:, i0]
            Aw_n2 += float(np.sum(np.abs(Aw_j) ** 2)) * dA
            C_j[j] = float(np.real(np.sum((1j * lam * W_h[:, ip]) * np.conj(dW_h[:, i0])))) * dA

        max_tel_err = 0.0
        max_lem_ratio = 0.0
        for j in range(-10, 11):
            i0, i1, i2 = j % N_TH, (j + 1) % N_TH, (j + 2) % N_TH
            Aw_j1 = dW_h[:, i0] + dbW_h[:, i2] - 1j * lam * W_h[:, i1]
            rhs_tel = (
                float(np.real(np.sum(Aw_j1 * np.conj(dW_h[:, i0] - dbW_h[:, i2])))) * dA
                + C_j[j] - C_j[j + 1]
            )
            max_tel_err = max(max_tel_err, abs((D_j[j] - D_j[j + 2]) - rhs_tel) / max(1e-12, gw_n2))
            lhs_lem = 0.5 * D_j[j] + D_j[j + 1]
            rhs_lem = math.sqrt(Aw_n2) * math.sqrt(gw_n2) + 0.5 * (lam ** 2) * w_n2[j + 1]
            max_lem_ratio = max(max_lem_ratio, lhs_lem / max(1e-15, rhs_lem))
        assert max_tel_err < 1e-7 and max_lem_ratio <= 1.0 + 1e-7
        print(f"  Spectral telescope (lambda={lam:.1f}): err < 1e-7, max(LHS/RHS)={max_lem_ratio:.4f} <= 1.0 (OK)")


def main():
    core_polys = build_core_polygons()
    adv_polys = build_adversarial_polygons()
    all_polys = core_polys + adv_polys

    print("Irrational Polygonal Billiards & Symmetric Lozenge Dual-Kernel Core Verifier")
    print(f"Polygon suites: {len(core_polys)} core + {len(adv_polys)} adversarial = {len(all_polys)} simple polygons\n")
    for P in all_polys:
        a_min = float(np.min(P.angles)) * 180.0 / math.pi
        a_max = float(np.max(P.angles)) * 180.0 / math.pi
        print(
            f"  {P.name:44s} | N={P.N:2d} | area={P.area:.4f} | "
            f"ang=[{a_min:6.2f}, {a_max:6.2f}] deg | eta_min={P.eta_min:.5f} | K_loz={P.K_loz:6.2f}"
        )
    print()

    suite_1_lozenge_p1_p2(all_polys)
    suite_2_seam_and_adjoints(all_polys)
    suite_3_cutoff_green_and_holes(core_polys, all_polys)
    suite_4_fourier_cr_and_spectral_telescope(core_polys[3])

    print("\n" + "=" * 80)
    print("VERIFICATION_CORE_COMPLETE: 11 polygons (5 core + 6 adversarial) + rotated hole + Fourier/telescope checks satisfied (0 failures)")
    print("=" * 80)


if __name__ == "__main__":
    main()
