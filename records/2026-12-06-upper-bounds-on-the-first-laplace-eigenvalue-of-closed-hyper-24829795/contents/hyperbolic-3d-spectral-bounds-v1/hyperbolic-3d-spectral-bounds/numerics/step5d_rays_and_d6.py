#!/usr/bin/env python3
"""
Step 5D: Finite-distance dominance scans along canonical rays out to large WP distance
using CylinderMPSSolver directly on Sigma_{S3} (no octagon distortion at large t!)
and OctagonMPSSolver on w = (0, 0, t), plus reference D_6 x Z_2 and Z_5 x Z_2 critical surfaces!
"""
import numpy as np
from octagon_mps import OctagonMPSSolver
from identify_bolza_irreps import refine_eigenvalue_vfit
from step2_canonical_curves import compute_Oh_on_tangent_space, v4_from_coords
from step4_high_precision_perturbation import wp_metric_at_q6, build_exact_S3_surface_fn
from step5b_independent_cylinder_mps import CylinderMPSSolver, refine_cyl_eig

def scan_lowest_cyl(cyl, lam_lo, lam_hi, n_grid=41):
    grid = np.linspace(lam_lo, lam_hi, n_grid)
    s0 = [cyl.tension(l, n_sv=1)[0] for l in grid]
    for i in range(1, n_grid - 1):
        if s0[i] <= s0[i - 1] and s0[i] <= s0[i + 1] and s0[i] < 0.35:
            l1, sv1 = refine_cyl_eig(cyl, grid[i - 1], grid[i + 1])
            if sv1[0] < 1e-6:
                return l1, sv1
    # Fallback: global min on grid
    i = int(np.argmin(s0))
    return refine_cyl_eig(cyl, grid[max(0, i - 1)], grid[min(n_grid - 1, i + 1)])

def main():
    lam0 = 3.8388872588421995
    B_plus, B_minus, _, _ = compute_Oh_on_tangent_space()
    g0 = wp_metric_at_q6(np.zeros(6), eps_jac=5e-6, N_deg=40, n_quad=40)
    n_p = np.sqrt(float(B_plus[:, 2] @ g0 @ B_plus[:, 2]))
    n_m = np.sqrt(float(B_minus[:, 2] @ g0 @ B_minus[:, 2]))
    E = np.hstack([B_plus / n_p, B_minus / n_m])
    _, dv_lt, dw_lt, fn0 = build_exact_S3_surface_fn(E)

    print("\n=== (a) Shallowest Q_+ ray v = +(t, t, t)/sqrt(3) in Sigma_{S3} (Cylinder MPS) ===", flush=True)
    for t in [0.05, 0.10, 0.20, 0.35, 0.50, 0.70, 1.00]:
        ell = fn0[0] + t * dv_lt[0]
        tau = fn0[3] + t * dv_lt[1]
        t_frac = (tau / ell) % 1.0
        cyl = CylinderMPSSolver(ell, t_frac, ell, t_frac, ell, t_frac, N_modes=36)
        l1, sv = scan_lowest_cyl(cyl, max(1.5, lam0 - 1.5 * t - 0.1), lam0 + 0.05, n_grid=35)
        print(f"  t_AB={t:.2f} (t_WM={t*np.sqrt(2):.3f}, ell={ell:.4f}, t={t_frac:.4f}): lam_1={l1:.10f} (dlam={l1-lam0:+.8f}), SVs={np.array2string(sv[:3], precision=2)}", flush=True)

    print("\n=== (b) Steepest Q_+ ray v = -(t, t, t)/sqrt(3) in Sigma_{S3} (Cylinder MPS) ===", flush=True)
    for t in [0.05, 0.10, 0.20, 0.35, 0.50, 0.70]:
        ell = fn0[0] - t * dv_lt[0]
        tau = fn0[3] - t * dv_lt[1]
        t_frac = (tau / ell) % 1.0
        cyl = CylinderMPSSolver(ell, t_frac, ell, t_frac, ell, t_frac, N_modes=36)
        l1, sv = scan_lowest_cyl(cyl, max(1.0, lam0 - 2.6 * t - 0.1), lam0 + 0.05, n_grid=35)
        print(f"  t_AB={t:.2f} (t_WM={t*np.sqrt(2):.3f}, ell={ell:.4f}, t={t_frac:.4f}): lam_1={l1:.10f} (dlam={l1-lam0:+.8f}), SVs={np.array2string(sv[:3], precision=2)}", flush=True)

    print("\n=== (c) Pure Q_- WP geodesic w = (0, 0, t) (Octagon MPS) ===", flush=True)
    u_w3 = np.array([0, 0, 0, 0, 0, 1], float)
    for t in [0.05, 0.10, 0.20, 0.35, 0.50, 0.70, 1.00]:
        q = E @ (t * u_w3)
        solver = OctagonMPSSolver(v4_from_coords(q), M=80, n_seg_pts=44)
        grid = np.linspace(max(0.5, lam0 - 2.0 * t * t - 0.1), lam0 + 0.02, 35)
        s0 = [solver.tension(l, +1, n_sv=1)[0] for l in grid]
        for i in range(1, len(grid) - 1):
            if s0[i] <= s0[i - 1] and s0[i] <= s0[i + 1] and s0[i] < 0.4:
                l1, sv = refine_eigenvalue_vfit(solver, +1, grid[i - 1], grid[i + 1])
                if sv[0] < 1e-7:
                    print(f"  t_AB={t:.2f} (t_WM={t*np.sqrt(2):.3f}): lam_1={l1:.10f} (dlam={l1-lam0:+.8f}, dlam/t^2={(l1-lam0)/t**2:+.6f}), SV={sv[0]:.2e}", flush=True)
                    break

    print("\n=== (d) Reference Symmetric Critical Surfaces of Genus 2 (Cylinder MPS) ===", flush=True)
    # D_6 x Z_2 surface: (2 arccosh(2), 0; 2 arccosh(2), 0; 2 arccosh(2), 0)
    ell_d6 = 2.0 * np.arccosh(2.0)
    cyl_d6 = CylinderMPSSolver(ell_d6, 0.0, ell_d6, 0.0, ell_d6, 0.0, N_modes=38)
    l_d6, sv_d6 = scan_lowest_cyl(cyl_d6, 2.8, 3.85, n_grid=41)
    print(f"  D_6 x Z_2 surface: lam_1 = {l_d6:.12f} (dlam vs Bolza = {l_d6 - lam0:+.8f}), SVs={np.array2string(sv_d6[:4], precision=2)}", flush=True)

    # Z_5 x Z_2 surface (Strohmaier-Uski §6.3):
    # (2 arccosh((3+sqrt(5))/2), 0; 2 arccosh((2+sqrt(5))/2), 1/2; 2 arccosh((9+3sqrt(5))/4), 1/2)
    s5 = np.sqrt(5.0)
    e1 = 2.0 * np.arccosh((3.0 + s5) / 2.0)
    e2 = 2.0 * np.arccosh((2.0 + s5) / 2.0)
    e3 = 2.0 * np.arccosh((9.0 + 3.0 * s5) / 4.0)
    # Put longest cuff e3 first as cylinder axis for smallest max|rho|!
    cyl_z5 = CylinderMPSSolver(e3, 0.5, e1, 0.0, e2, 0.5, N_modes=40)
    l_z5, sv_z5 = scan_lowest_cyl(cyl_z5, 3.2, 3.85, n_grid=41)
    print(f"  Z_5 x Z_2 surface: lam_1 = {l_z5:.12f} (dlam vs Bolza = {l_z5 - lam0:+.8f}), SVs={np.array2string(sv_z5[:4], precision=2)}", flush=True)

if __name__ == "__main__":
    main()
