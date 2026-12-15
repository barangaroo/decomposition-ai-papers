#!/usr/bin/env python3
"""
Adversarial stress suite for:
"Fixed-Dimension Perspective-Cone Reduction and Equality Cases of the
General Functional Mahler Inequality"

Covers:
  1. Independent recomputations and formula checks:
     - (1A) Independent recomputation of |K|^2 and |K^o|^2 for the slice simplex K in R^{n+1}
       (n = 1..6) via exact Gram determinant vs edge determinant.
     - (1B) Formula evaluation check: golden-section translation minimization of the closed-form
       shifted-extremizer product M(phi(. + z)) vs analytical Santaló point z* = -a.
     - (1C) Exact rational degree-comparison check for simplicial epigraph cones in R^{n+2}
       of simplex norms h_{Delta_n} (n = 1..6), confirming degree(denom) = n + 1 >= 2.
     - (1D) Independent geometric slice-identity check for two non-symmetric, non-polyhedral
       1D potentials (phi(x) = e^x - x and phi(x) = x^2/2 + x + I_{[-1,inf)}(x)): computes
       p, q, s and s^3 chi_C(V) chi_D(U) directly from phi and phi* by quadrature (no
       hand-derived I, J formulas) and independently constructs the projected 2D slice body K
       from boundary rays of C_phi, verifying (4/27)|K||K^o| == s^3 chi_C(V) chi_D(U) within 1e-4.
  2. Boundary and excluded cases:
     - (2A) Non-convex perturbation of phi_0 (positive interior bump leaving convex hull
       and conjugate phi^* unchanged) strictly violates M(phi) >= e^n (M(phi) < e^n),
       showing convexity is necessary.
     - (2B) Formula evaluation: shift boundary a_i -> -1^+ sends M(phi_0(x + a)) -> +infinity.
     - (2C) Formula evaluation: regular k-gonal cones in R^3 (k = 3, 4, 5, 6, 8, 12, 50, inf)
       show strict minimum M/e^3 = 1 uniquely at k = 3 (simplicial cone).
     - (2D) Local perturbations phi_0 + delta * x^2 for delta in {1e-3, 1e-2, 1e-1} all
       satisfy M(phi) > e^n and P(phi) > e^n strictly (direct quadrature).
  3. Live mutation tests (7 distinct corruptions passed directly into verify.py checkers,
     every one MUST be rejected):
     - M1: Corrupted ray in R rejected by V.verify_dual_basis_identity.
     - M2: Corrupted scaling exponent n+1 instead of n+2 rejected by V.verify_1d_slice_polygon.
     - M3: Shifted extremizer a != 0 falsely tested for M = e^n rejected by V.verify_affine_extremizer_case.
     - M4: Dropped vertex from 4-vertex trapezoid rejected by V.verify_1d_slice_polygon.
     - M5: Non-interior origin in polygon rejected by V.polygon_polar_vertices_exact.
     - M6: Multi-facet epigraph (k=3 positive b_i) rejected by V.verify_degree_one_facet_normals.
     - M7: Corrupted simplex Mahler constant rejected by V.verify_simplex_mahler_constant.
  4. Explicit `-O` optimization refusal check via subprocess on both verify.py and stress.py.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction
import math
import os
import subprocess
import sys
import time

# Allow importing verify helpers regardless of cwd or -I isolated mode
_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import verify as V


# ---------------------------------------------------------------------------
# 1. Independent recomputations & formula checks
# ---------------------------------------------------------------------------

def gram_simplex_volume_squared_exact(vertices):
    """Independent volume^2 formula via Gram determinant: vol^2 = det(E E^T) / (d!)^2."""
    d = len(vertices[0])
    p0 = vertices[0]
    E = [[vertices[i][j] - p0[j] for j in range(d)] for i in range(1, d + 1)]
    G = V.mat_mul(E, V.mat_transpose(E))
    return V.mat_det(G) / Fraction(math.factorial(d) ** 2)


def stress_independent_recomputation():
    # 1A. Recompute |K|^2 and |K^o|^2 via Gram determinant for n = 1..6 and assert equality
    for n in range(1, 7):
        rays, normals, R, Vmat, B, Binv = V.build_extremizer_cone_data(n)
        K_verts = [V.mat_vec(B, r)[:-1] for r in rays]
        Ko_verts = V.simplex_polar_vertices_exact(K_verts)
        vK = V.simplex_volume_exact(K_verts)
        vKo = V.simplex_volume_exact(Ko_verts)
        assert gram_simplex_volume_squared_exact(K_verts) == vK * vK
        assert gram_simplex_volume_squared_exact(Ko_verts) == vKo * vKo

    # 1B. Formula evaluation check: golden-section minimization of closed-form M(phi(. + z))
    for a in [-0.7, -0.3, 0.0, 0.5, 2.0]:
        def M_of_z(z):
            u = a + z
            return math.e * math.exp(u) / (1.0 + u)
        lo, hi = -1.0 - a + 1e-4, -a + 5.0
        gr = (math.sqrt(5.0) - 1.0) / 2.0
        for _ in range(100):
            c = hi - gr * (hi - lo)
            d = lo + gr * (hi - lo)
            if M_of_z(c) < M_of_z(d):
                hi = d
            else:
                lo = c
        z_num = 0.5 * (lo + hi)
        assert abs(z_num - (-a)) < 1e-7, f"Santaló point mismatch for a={a}: {z_num}"
        assert abs(M_of_z(z_num) - math.e) < 1e-12

    # 1C. Degree-comparison check for simplicial cones in R^{n+2} with k = n+1 >= 2 facets having b_i > 0
    for n in range(1, 7):
        normals = []
        for i in range(n):
            v = [Fraction(0)] * (n + 2)
            v[i] = Fraction(-1)
            v[n] = Fraction(1)
            normals.append(v)
        normals.append([Fraction(1)] * n + [Fraction(1), Fraction(0)])
        normals.append([Fraction(0)] * (n + 1) + [Fraction(1)])
        assert V.mat_det(V.mat_transpose(normals)) != 0
        e_r = [Fraction(0)] * n + [Fraction(1), Fraction(0)]
        deg_mu = sum(1 for v in normals if V.dot(e_r, v) != 0)
        assert deg_mu == n + 1 and deg_mu >= 2

    return True


def _float_mat_inv_3(M):
    A = [[float(M[i][j]) for j in range(3)] + [1.0 if i == j else 0.0 for j in range(3)] for i in range(3)]
    for col in range(3):
        piv = max(range(col, 3), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(3):
            if r != col:
                f = A[r][col]
                A[r] = [A[r][c] - f * A[col][c] for c in range(6)]
    return [row[3:] for row in A]


def _float_hull_area_and_polar(pts):
    pts = sorted(set(pts))
    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lower = []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 1e-15:
            lower.pop()
        lower.append(p)
    upper = []
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 1e-15:
            upper.pop()
        upper.append(p)
    hull = lower[:-1] + upper[:-1]
    k = len(hull)
    area_K = 0.5 * sum(hull[i][0] * hull[(i + 1) % k][1] - hull[(i + 1) % k][0] * hull[i][1] for i in range(k))
    assert area_K > 0
    polar = []
    for i in range(k):
        p1, p2 = hull[i], hull[(i + 1) % k]
        det = p1[0] * p2[1] - p1[1] * p2[0]
        assert det > 0
        polar.append(((p2[1] - p1[1]) / det, (p1[0] - p2[0]) / det))
    area_Ko = 0.5 * sum(polar[i][0] * polar[(i + 1) % k][1] - polar[(i + 1) % k][0] * polar[i][1] for i in range(k))
    assert area_Ko > 0
    return k, area_K, area_Ko


def stress_independent_nonpolyhedral_slice():
    """
    1D. Genuinely independent geometric slice-identity check for two non-symmetric,
    non-polyhedral 1D convex functions: computes p, q, s and s^3 chi_C(V) chi_D(U)
    directly from phi(x) and phi*(y) by quadrature (no closed-form I(t), J(r)),
    and independently builds the projected 2D slice body K from boundary rays of C_phi
    to verify (4/27)|K||K^o| == s^3 chi_C(V) chi_D(U).
    """
    def int_domain(fn, lo, panels=48):
        if lo is None:
            return (V.quad_0_inf(lambda u: fn(u), scale=2.0, panels=panels)
                    + V.quad_0_inf(lambda u: fn(-u), scale=2.0, panels=panels))
        return V.quad_0_inf(lambda u: fn(lo + u), scale=2.0, panels=panels)

    def check_one(name, phi, x_min, phi_star, y_min, boundary_xs, rec_rays):
        I1 = int_domain(lambda x: V.safe_exp(-phi(x)), x_min)
        p = 1.0 - int_domain(lambda x: phi(x) * V.safe_exp(-phi(x)), x_min) / I1
        J1 = int_domain(lambda y: V.safe_exp(-phi_star(y)), y_min)
        q = 1.0 - int_domain(lambda y: phi_star(y) * V.safe_exp(-phi_star(y)), y_min) / J1
        s = p + q
        assert s > 0
        eps = s
        Vt = [0.0, 1.0 / s, (p + eps) / s]
        U_vec = [0.0, q + eps, 1.0]
        assert abs(sum(a * b for a, b in zip(U_vec, Vt)) - 3.0) < 1e-12

        e1 = [1.0, 0.0, 0.0]
        e2 = [0.0, -Vt[2], Vt[1]]
        e3 = [u / 3.0 for u in U_vec]
        B = _float_mat_inv_3([[e1[i], e2[i], e3[i]] for i in range(3)])

        pts = []
        for x in boundary_xs:
            r = [x, phi(x), 1.0]
            Br = [sum(B[i][j] * r[j] for j in range(3)) for i in range(3)]
            assert Br[2] > 0
            pts.append((Br[0] / Br[2], Br[1] / Br[2]))
        for r in rec_rays:
            Br = [sum(B[i][j] * r[j] for j in range(3)) for i in range(3)]
            assert Br[2] > 0
            pts.append((Br[0] / Br[2], Br[1] / Br[2]))

        nv, area_K, area_Ko = _float_hull_area_and_polar(pts)
        geom_val = (4.0 / 27.0) * area_K * area_Ko
        assert geom_val > 1.0

        # Direct Laplace integral chi_C(V) = int_dom (phi(x) + p + eps)^{-2} dx
        chiC = int_domain(lambda x: 1.0 / ((phi(x) + p + eps) ** 2), x_min)
        chiD = int_domain(lambda y: 1.0 / ((phi_star(y) + q + eps) ** 2), y_min)
        laplace_val = (s ** 3) * chiC * chiD
        assert abs(geom_val - laplace_val) < 1e-4, (
            f"{name}: geom={geom_val:.6f} vs laplace={laplace_val:.6f}"
        )
        return (name, nv, geom_val, laplace_val)

    # Non-symmetric, non-polyhedral case 1: phi(x) = e^x - x on R
    xs1 = [-60.0 + 0.05 * k for k in range(1320)]  # [-60, 6]
    r1 = check_one(
        "e^x - x",
        lambda x: math.exp(x) - x if x < 50.0 else 1e20, None,
        lambda y: (y + 1.0) * math.log(y + 1.0) - (y + 1.0) if y > -1.0 else 0.0, -1.0,
        xs1, [[0.0, 1.0, 0.0], [-1.0, 1.0, 0.0]],
    )
    # Cross-check against verify.py's closed-form chain value for e^x - x
    assert abs(r1[3] - 1.625575) < 5e-5

    # Non-symmetric, non-polyhedral case 2: phi(x) = x^2/2 + x on [-1, inf)
    xs2 = [-1.0 + 0.01 * k for k in range(2500)] + [24.0 + 0.25 * k for k in range(320)]
    r2 = check_one(
        "x^2/2 + x on [-1,inf)",
        lambda x: 0.5 * x * x + x, -1.0,
        lambda y: 0.5 - y if y <= 0.0 else 0.5 * (y - 1.0) ** 2, None,
        xs2, [[0.0, 1.0, 0.0]],
    )
    return [r1, r2]


# ---------------------------------------------------------------------------
# 2. Boundary and excluded cases
# ---------------------------------------------------------------------------

def stress_boundary_and_excluded():
    # 2A. Excluded hypothesis: non-convex bump perturbation beats e^n
    int_dual = 1.0
    int_primal_nc = (
        V.quad_ab(lambda x: math.exp(-x), -1.0, -0.5, panels=8)
        + V.quad_ab(lambda x: math.exp(-x - 2.0), -0.5, 0.5, panels=8)
        + math.exp(-0.5)
    )
    M_nc = int_primal_nc * int_dual
    assert M_nc < math.e - 0.5, f"Non-convex counterexample failed: M_nc={M_nc}"

    # 2B. Formula evaluation: shift boundary a -> -1^+ diverges while P(phi) = e
    prev = 0.0
    for eps_a in [0.1, 0.01, 0.001, 1e-5]:
        a = -1.0 + eps_a
        M_shifted = math.e * math.exp(a) / (1.0 + a)
        assert M_shifted > prev
        prev = M_shifted
    assert prev > 1e4

    # 2C. Formula evaluation: regular k-gonal cones in R^3 have strict minimum at k = 3
    for k in [3, 4, 5, 6, 8, 12, 50]:
        val = (4.0 / 27.0) * (k * math.sin(math.pi / k)) ** 2
        if k == 3:
            assert abs(val - 1.0) < 1e-14
        else:
            assert val > 1.0 + 0.15, f"Regular {k}-gon cone should have ratio > 1, got {val}"
    lorentz = (4.0 / 27.0) * (math.pi ** 2)
    assert abs(lorentz - 4.0 * math.pi ** 2 / 27.0) < 1e-15 and lorentz > 1.46

    # 2D. Small smooth perturbations phi_delta(x) = x + delta * x^2 + I_{[-1,inf)}(x)
    for delta in [1e-3, 1e-2, 1e-1]:
        int_p = V.quad_0_inf(lambda u: math.exp(-((u - 1.0) + delta * (u - 1.0) ** 2)), scale=1.0)
        v1 = math.exp(-delta)
        v2 = V.quad_ab(lambda u: math.exp(-u * u / (4.0 * delta)), -2.0 * delta, 0.0, panels=16)
        v3 = V.quad_0_inf(lambda u: math.exp(-u * u / (4.0 * delta)), scale=math.sqrt(4.0 * delta))
        int_d = v1 + v2 + v3
        M_val = int_p * int_d
        assert M_val > math.e, f"Perturbation delta={delta} failed strictness: M={M_val}"
        def dual_at_z(z):
            d1 = math.exp(delta - 1.0 + (1.0 + z) * (1.0 - 2.0 * delta)) / (1.0 + z)
            d2 = V.quad_ab(
                lambda u: math.exp(-u * u / (4.0 * delta) + z * (u + 1.0)),
                -2.0 * delta, 0.0, panels=16,
            )
            d3 = V.quad_0_inf(
                lambda u: math.exp(-u * u / (4.0 * delta) + z * (u + 1.0)),
                scale=math.sqrt(4.0 * delta),
            )
            return d1 + d2 + d3
        lo, hi = -0.5, 0.5
        gr = (math.sqrt(5.0) - 1.0) / 2.0
        for _ in range(60):
            c = hi - gr * (hi - lo)
            d = lo + gr * (hi - lo)
            if dual_at_z(c) < dual_at_z(d):
                hi = d
            else:
                lo = c
        P_val = int_p * dual_at_z(0.5 * (lo + hi))
        assert P_val > math.e + 1e-6 * delta, f"P(phi_delta) not strictly > e for delta={delta}: {P_val}"

    return True


# ---------------------------------------------------------------------------
# 3. Live mutation tests (every corruption calls verify.py and MUST be rejected)
# ---------------------------------------------------------------------------

def expect_failure(label, fn):
    try:
        fn()
    except (AssertionError, ValueError, ZeroDivisionError):
        return label
    raise RuntimeError(f"MUTATION NOT REJECTED: {label}")


def stress_mutations():
    rejected = []

    # M1: Corrupted ray entry in R rejected by verify_dual_basis_identity
    def m1():
        rays, normals, R, Vmat, B, Binv = V.build_extremizer_cone_data(3)
        R_bad = [row[:] for row in R]
        R_bad[0][0] += Fraction(1, 100)
        V.verify_dual_basis_identity(R_bad, Vmat)
    rejected.append(expect_failure("M1: corrupted ray breaks V^T R = I", m1))

    # M2: Wrong homogeneity exponent (n+1 instead of n+2) rejected by verify_1d_slice_polygon
    def m2():
        V.verify_1d_slice_polygon(
            "mutated exponent",
            [[Fraction(1), Fraction(1), Fraction(0)],
             [Fraction(0), Fraction(1), Fraction(0)],
             [Fraction(-1, 2), Fraction(-1, 2), Fraction(1)]],
            Fraction(1, 2), Fraction(0), Fraction(2),
        )
    rejected.append(expect_failure("M2: wrong homogeneity exponent rejected", m2))

    # M3: Nonzero shift a != 0 falsely asserted to attain M(phi) = e^n
    def m3():
        V.verify_affine_extremizer_case(
            1, [[Fraction(1)]], [Fraction(1, 10)], Fraction(0), expect_eq=True
        )
    rejected.append(expect_failure("M3: shifted extremizer fails M = e^n", m3))

    # M4: Dropped vertex from 4-vertex trapezoid rejected by verify_1d_slice_polygon
    def m4():
        V.verify_1d_slice_polygon(
            "dropped trapezoid vertex",
            [[Fraction(1), Fraction(1), Fraction(0)],
             [Fraction(-1), Fraction(1), Fraction(0)],
             [Fraction(1), Fraction(0), Fraction(1)]],
            Fraction(1), Fraction(0), Fraction(3, 2),
        )
    rejected.append(expect_failure("M4: dropped vertex from trapezoid rejected", m4))

    # M5: Polygon not containing origin in interior rejected by polygon_polar_vertices_exact
    def m5():
        bad_tri = [(Fraction(1), Fraction(1)), (Fraction(3), Fraction(1)), (Fraction(2), Fraction(3))]
        V.polygon_polar_vertices_exact(bad_tri)
    rejected.append(expect_failure("M5: non-interior origin polygon rejected", m5))

    # M6: Simplex norm cone (k = 3 positive b_i) rejected by verify_degree_one_facet_normals
    def m6():
        normals = [
            [Fraction(-1), Fraction(0), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(-1), Fraction(1), Fraction(0)],
            [Fraction(1), Fraction(1), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        ]
        V.verify_degree_one_facet_normals(normals, 2)
    rejected.append(expect_failure("M6: multi-facet epigraph fails degree-1 check", m6))

    # M7: Perturbed Mahler constant rejected by verify_simplex_mahler_constant
    def m7():
        rays, normals, R, Vmat, B, Binv = V.build_extremizer_cone_data(4)
        K_verts = [V.mat_vec(B, r)[:-1] for r in rays]
        wrong_const = Fraction(6 ** 6, math.factorial(5) ** 2) + Fraction(1, 1000)
        V.verify_simplex_mahler_constant(K_verts, wrong_const)
    rejected.append(expect_failure("M7: corrupted Mahler constant rejected", m7))

    return rejected


# ---------------------------------------------------------------------------
# 4. `-O` optimization refusal check
# ---------------------------------------------------------------------------

def stress_opt_refusal():
    for script in ("verify.py", "stress.py"):
        path = os.path.join(_HERE, script)
        proc = subprocess.run(
            [sys.executable, "-B", "-I", "-O", path],
            capture_output=True,
            text=True,
            timeout=15,
        )
        assert proc.returncode != 0, f"{script} failed to refuse -O!"
        assert "Verification requires assertions" in proc.stderr, (
            f"{script} exited nonzero under -O without expected RuntimeError: {proc.stderr}"
        )
    return True


def main():
    t0 = time.perf_counter()

    assert stress_independent_recomputation()
    print("[1] Independent recomputations (Gram volumes, degree counts) & shifted-extremizer Santaló check succeeded")

    slice_res = stress_independent_nonpolyhedral_slice()
    print(f"[1D] Independent non-polyhedral geometric slice-identity checks ({len(slice_res)} cases):")
    for name, nv, gv, lv in slice_res:
        print(f"    - {name:22s}: {nv:4d}-gon (4/27)|K||K^o|={gv:.6f} vs direct quadrature={lv:.6f}")

    assert stress_boundary_and_excluded()
    print("[2] Boundary & excluded cases (non-convex counterexample, shift divergence, k-gons, local perturbations) succeeded")

    rejected = stress_mutations()
    print(f"[3] Live mutation tests: {len(rejected)}/{len(rejected)} corruptions rejected:")
    for item in rejected:
        print(f"    - REJECTED: {item}")

    assert stress_opt_refusal()
    print("[4] Python -O refusal verified for both verify.py and stress.py")

    dt = time.perf_counter() - t0
    print(f"ALL STRESS AND MUTATION CHECKS SUCCEEDED in {dt:.3f}s")


if __name__ == "__main__":
    main()
