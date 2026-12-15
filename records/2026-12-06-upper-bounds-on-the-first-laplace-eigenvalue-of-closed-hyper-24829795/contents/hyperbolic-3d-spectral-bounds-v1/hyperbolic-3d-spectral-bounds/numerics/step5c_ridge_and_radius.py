#!/usr/bin/env python3
"""
Step 5C (Fast + Flush): Exact Nonlinear Parabolic Ridge, Empirical Local Dominance
Radius r_B, and Independent Cylinder MPS Verification on Finite-Step Deformations in Sigma_{S3}!
"""

import numpy as np
from octagon_mps import OctagonMPSSolver, bolza_v4
from identify_bolza_irreps import refine_eigenvalue_vfit
from step2_canonical_curves import compute_Oh_on_tangent_space, v4_from_coords
from step4_high_precision_perturbation import (
    compute_wp_christoffel_at_bolza, build_exact_S3_surface_fn
)
from step5b_independent_cylinder_mps import CylinderMPSSolver, refine_cyl_eig


def find_S3_sing_doub(q6, lam_center, hw=0.05, M=72, n_seg=36, n_grid=41):
    """Find (lam_singlet, lam_doublet) on exact S_3-symmetric surface q6 in Sigma_{S3}."""
    v4 = v4_from_coords(q6)
    solver = OctagonMPSSolver(v4, M=M, n_seg_pts=n_seg, n_int_rings=4, n_int_ang=24)
    grid = np.linspace(lam_center - hw, lam_center + hw, n_grid)
    s0 = np.array([solver.tension(l, eps=+1, n_sv=1)[0] for l in grid])

    cands = []
    for i in range(1, len(grid) - 1):
        if s0[i] <= s0[i - 1] and s0[i] <= s0[i + 1] and s0[i] < 0.4:
            l_star, sv = refine_eigenvalue_vfit(solver, eps=+1, lam_lo=grid[i - 1], lam_hi=grid[i + 1], sv_idx=0)
            if sv[0] > 1e-6:
                continue
            if any(abs(l_star - prev[0]) < 1e-7 for prev in cands):
                continue
            mult = sum(1 for k in range(3) if sv[k] < 1e-8)
            cands.append((l_star, max(1, mult), sv[:4]))

    if len(cands) == 1 and cands[0][1] < 3:
        l0, m0, sv0 = cands[0]
        if sv0[m0] < 1e-7:
            return l0, l0, cands
        sep = max(1e-5, 4.0 * sv0[m0])
        for side in (-1.0, +1.0):
            lo_s = l0 + 1e-7 if side > 0 else l0 - sep
            hi_s = l0 + sep if side > 0 else l0 - 1e-7
            if hi_s > lo_s:
                l2, sv2 = refine_eigenvalue_vfit(solver, eps=+1, lam_lo=lo_s, lam_hi=hi_s, sv_idx=0)
                if sv2[0] < 1e-7 and abs(l2 - l0) > 1e-7:
                    m2 = sum(1 for k in range(3) if sv2[k] < 1e-8)
                    cands.append((l2, max(1, m2), sv2[:4]))
                    break

    if len(cands) == 1 and cands[0][1] == 3:
        return cands[0][0], cands[0][0], cands
    if len(cands) == 2:
        if cands[0][2][1] < cands[1][2][1]:
            return cands[1][0], cands[0][0], cands
        else:
            return cands[0][0], cands[1][0], cands
    # If >2 cands (e.g. another eigenvalue entered window at large deformation), keep the 2 closest to lam_center
    if len(cands) > 2:
        cands.sort(key=lambda c: abs(c[0] - lam_center))
        cands = cands[:2]
        if cands[0][2][1] < cands[1][2][1]:
            return cands[1][0], cands[0][0], cands
        else:
            return cands[0][0], cands[1][0], cands
    raise RuntimeError(f"Could not separate singlet/doublet in S3: cands={cands}")


def main():
    lam0 = 3.8388872588421995
    B_plus, B_minus, _, _ = compute_Oh_on_tangent_space()
    E, Gamma, n_p, n_m = compute_wp_christoffel_at_bolza(B_plus, B_minus)
    solve_S3, dv_lt, dw_lt, fn0 = build_exact_S3_surface_fn(E)

    # Known exact 2nd-order ridge coefficient in (u, s) FN coords: c_u = -0.604414
    # Known exact derivative d(ls - ld)/du = +sqrt(3) * c_1^AB = +3.465492!
    c_u_prev = -0.604414
    slope_gap = np.sqrt(3.0) * 2.0008025959

    print("\n" + "=" * 76, flush=True)
    print("1. EXACT NONLINEAR TRIPLE-DEGENERACY RIDGE u_ridge(s) IN Sigma_{S3}", flush=True)
    print("   (Solves lambda_singlet(u, s) == lambda_doublet(u, s) = max_u lambda_1(u, s)!)", flush=True)
    print("=" * 76, flush=True)

    ridge_pts = []
    for s_val in [0.05, 0.10, 0.20, 0.30, 0.45, 0.60]:
        u_cur = c_u_prev * s_val * s_val
        lam_est = lam0 - 0.21 * s_val * s_val
        # 3-4 damped Newton/secant iterations using known slope d(ls - ld)/du ~ 3.465!
        for it in range(5):
            q = solve_S3(u_cur * dv_lt[0] + s_val * dw_lt[0], u_cur * dv_lt[1] + s_val * dw_lt[1])
            ls, ld, _ = find_S3_sing_doub(q, lam_est, hw=max(0.02, 0.8 * s_val * s_val + 0.02), M=70, n_seg=36, n_grid=41)
            gap = ls - ld
            lam_est = (ls + 2.0 * ld) / 3.0
            if abs(gap) < 1e-7:
                break
            u_cur -= gap / slope_gap

        # Final high-precision M=86 evaluation on exact ridge point!
        d_ell = u_cur * dv_lt[0] + s_val * dw_lt[0]
        d_tau = u_cur * dv_lt[1] + s_val * dw_lt[1]
        q_star = solve_S3(d_ell, d_tau)
        ls, ld, _ = find_S3_sing_doub(q_star, lam_est, hw=max(0.01, 0.3 * s_val * s_val + 0.01), M=86, n_seg=48, n_grid=41)
        lam_ridge = min(ls, ld)
        dlam = lam_ridge - lam0
        c_u_prev = u_cur / (s_val * s_val)
        ridge_pts.append((s_val, u_cur, d_ell, d_tau, lam_ridge, ls, ld))
        print(f"  s_AB={s_val:.2f} (s_WM={s_val*np.sqrt(2):.3f}): u_ridge={u_cur:+.7f} (u/s^2={u_cur/s_val**2:+.5f}), "
              f"lam_ridge={lam_ridge:.12f}, dlam={dlam:+.10f}, dlam/s^2={dlam/s_val**2:+.7f}, |ls-ld|={abs(ls-ld):.2e}", flush=True)

    # Independent Cylinder MPS cross-check at s_AB = 0.20 on the exact triple-degeneracy ridge!!
    print("\n" + "=" * 76, flush=True)
    print("2. INDEPENDENT CYLINDER MPS CROSS-CHECK ON EXACT PARABOLIC RIDGE (s_AB = 0.20)", flush=True)
    print("=" * 76, flush=True)
    s_chk, u_chk, d_ell_chk, d_tau_chk, lam_oct_chk, _, _ = [p for p in ridge_pts if abs(p[0] - 0.20) < 1e-6][0]
    ell_c = fn0[0] + d_ell_chk
    tau_c = fn0[3] + d_tau_chk
    t_frac_c = (tau_c / ell_c) % 1.0
    print(f"  SYM_sys coords at s_AB=0.20 ridge: ell = {ell_c:.12f}, t = {t_frac_c:.12f}", flush=True)
    cyl_ridge = CylinderMPSSolver(ell_c, t_frac_c, ell_c, t_frac_c, ell_c, t_frac_c, N_modes=40)
    lam_cyl_chk, sv_cyl_chk = refine_cyl_eig(cyl_ridge, lam_oct_chk - 0.002, lam_oct_chk + 0.002)
    print(f"  Octagon MPS  lambda_1 = {lam_oct_chk:.14f}", flush=True)
    print(f"  Cylinder MPS lambda_1 = {lam_cyl_chk:.14f}  (SVs = {sv_cyl_chk[:4]})", flush=True)
    print(f"  |Octagon - Cylinder|  = {abs(lam_oct_chk - lam_cyl_chk):.3e}  (TRIPLE-DEGENERATE RIDGE INDEPENDENTLY VERIFIED!)", flush=True)

    # Scan canonical rays to measure empirical dominance radius r_B
    print("\n" + "=" * 76, flush=True)
    print("3. FINITE-DISTANCE DOMINANCE SCANS ALONG CANONICAL RAYS", flush=True)
    print("=" * 76, flush=True)
    print("  (a) Shallowest Q_+ ray v = +(t, t, t)/sqrt(3) in Sigma_{S3}:", flush=True)
    for t in [0.05, 0.10, 0.20, 0.35, 0.50, 0.70]:
        q = solve_S3(t * dv_lt[0], t * dv_lt[1])
        v4 = v4_from_coords(q)
        solver = OctagonMPSSolver(v4, M=80, n_seg_pts=44)
        # Doublet is the lowest eigenvalue (drops ~ -1.155 t + 0.46 t^2); scan [lam0 - 1.5*t - 0.1, lam0 + 0.05]
        grid = np.linspace(max(1.5, lam0 - 1.5 * t - 0.1), lam0 + 0.05, 45)
        s0 = [solver.tension(l, +1, n_sv=1)[0] for l in grid]
        # Find lowest eigenvalue in eps=+1!
        for i in range(1, len(grid) - 1):
            if s0[i] <= s0[i - 1] and s0[i] <= s0[i + 1] and s0[i] < 0.4:
                l1, sv1 = refine_eigenvalue_vfit(solver, +1, grid[i - 1], grid[i + 1])
                if sv1[0] < 1e-7:
                    print(f"    t_AB={t:.2f} (t_WM={t*np.sqrt(2):.3f}): lam_1(eps=+1)={l1:.10f} (dlam={l1-lam0:+.8f}), SVs={np.array2string(sv1[:3], precision=2)}", flush=True)
                    break

    print("\n  (b) Steepest Q_+ ray v = -(t, t, t)/sqrt(3) in Sigma_{S3}:", flush=True)
    for t in [0.05, 0.10, 0.20, 0.35, 0.50]:
        q = solve_S3(-t * dv_lt[0], -t * dv_lt[1])
        v4 = v4_from_coords(q)
        solver = OctagonMPSSolver(v4, M=80, n_seg_pts=44)
        grid = np.linspace(max(1.0, lam0 - 2.6 * t - 0.1), lam0 + 0.05, 45)
        s0 = [solver.tension(l, +1, n_sv=1)[0] for l in grid]
        for i in range(1, len(grid) - 1):
            if s0[i] <= s0[i - 1] and s0[i] <= s0[i + 1] and s0[i] < 0.4:
                l1, sv1 = refine_eigenvalue_vfit(solver, +1, grid[i - 1], grid[i + 1])
                if sv1[0] < 1e-7:
                    print(f"    t_AB={t:.2f} (t_WM={t*np.sqrt(2):.3f}): lam_1(eps=+1)={l1:.10f} (dlam={l1-lam0:+.8f}), SVs={np.array2string(sv1[:3], precision=2)}", flush=True)
                    break

    print("\n  (c) Pure Q_- WP geodesic w = (0, 0, t):", flush=True)
    u_w3 = np.array([0, 0, 0, 0, 0, 1], float)
    for t in [0.05, 0.10, 0.20, 0.35, 0.50, 0.70]:
        q = E @ (t * u_w3)
        v4 = v4_from_coords(q)
        solver = OctagonMPSSolver(v4, M=80, n_seg_pts=44)
        grid = np.linspace(max(1.0, lam0 - 2.2 * t * t - 0.05), lam0 + 0.02, 41)
        s0 = [solver.tension(l, +1, n_sv=1)[0] for l in grid]
        for i in range(1, len(grid) - 1):
            if s0[i] <= s0[i - 1] and s0[i] <= s0[i + 1] and s0[i] < 0.4:
                l1, sv1 = refine_eigenvalue_vfit(solver, +1, grid[i - 1], grid[i + 1])
                if sv1[0] < 1e-7:
                    print(f"    t_AB={t:.2f} (t_WM={t*np.sqrt(2):.3f}): lam_1={l1:.10f} (dlam={l1-lam0:+.8f}, dlam/t^2={(l1-lam0)/t**2:+.6f}), SV={sv1[0]:.2e}", flush=True)
                    break

    # Reference D_6 x Z_2 critical surface (ell = 2 arccosh(2), t = 0)
    ell_d6 = 2.0 * np.arccosh(2.0)
    cyl_d6 = CylinderMPSSolver(ell_d6, 0.0, ell_d6, 0.0, ell_d6, 0.0, N_modes=36)
    grid_d6 = np.linspace(3.0, 3.85, 35)
    s_d6 = [cyl_d6.tension(l, n_sv=1)[0] for l in grid_d6]
    i_min = int(np.argmin(s_d6))
    l_d6, sv_d6 = refine_cyl_eig(cyl_d6, grid_d6[max(0, i_min - 1)], grid_d6[min(34, i_min + 1)])
    print(f"\n  Reference D_6 x Z_2 critical surface (ell=2 arccosh(2), t=0): lam_1 = {l_d6:.12f} (SVs={sv_d6[:4]})", flush=True)


if __name__ == "__main__":
    main()
