#!/usr/bin/env python3
"""
Polish the 2D Weil-Petersson Christoffel symbol Gamma^u_{ss} on Sigma_{S3}
to 9+ significant digits (via n_quad=48, N_deg=44, and Richardson on h_2d)
so gamma_WP^AB is certified to >= 8 significant digits!
"""
import numpy as np
from step2_canonical_curves import compute_Oh_on_tangent_space
from step4_high_precision_perturbation import (
    wp_metric_at_q6, build_exact_S3_surface_fn, compute_wp_christoffel_at_bolza
)

def main():
    B_plus, B_minus, _, _ = compute_Oh_on_tangent_space()
    g0 = wp_metric_at_q6(np.zeros(6), eps_jac=5e-6, N_deg=44, n_quad=48)
    n_p = np.sqrt(float(B_plus[:, 2] @ g0 @ B_plus[:, 2]))
    n_m = np.sqrt(float(B_minus[:, 2] @ g0 @ B_minus[:, 2]))
    E = np.hstack([B_plus / n_p, B_minus / n_m])
    solve_S3, dv_lt, dw_lt, fn0 = build_exact_S3_surface_fn(E)

    def g_S3_hi(u_val, s_val):
        eps_s = 1e-5
        q_c = solve_S3(u_val * dv_lt[0] + s_val * dw_lt[0], u_val * dv_lt[1] + s_val * dw_lt[1])
        g6 = wp_metric_at_q6(q_c, eps_jac=5e-6, N_deg=44, n_quad=48)
        q_up = solve_S3((u_val + eps_s) * dv_lt[0] + s_val * dw_lt[0], (u_val + eps_s) * dv_lt[1] + s_val * dw_lt[1])
        q_um = solve_S3((u_val - eps_s) * dv_lt[0] + s_val * dw_lt[0], (u_val - eps_s) * dv_lt[1] + s_val * dw_lt[1])
        q_sp = solve_S3(u_val * dv_lt[0] + (s_val + eps_s) * dw_lt[0], u_val * dv_lt[1] + (s_val + eps_s) * dw_lt[1])
        q_sm = solve_S3(u_val * dv_lt[0] + (s_val - eps_s) * dw_lt[0], u_val * dv_lt[1] + (s_val - eps_s) * dw_lt[1])
        T2 = np.column_stack([(q_up - q_um) / (2 * eps_s), (q_sp - q_sm) / (2 * eps_s)])
        return T2.T @ g6 @ T2

    print("\nHigh-precision 2D Christoffel convergence on Sigma_{S3}:")
    au_list, as_list = [], []
    hs = [4e-3, 2e-3, 1e-3]
    for h in hs:
        dg_du = (g_S3_hi(+h, 0.0) - g_S3_hi(-h, 0.0)) / (2 * h)
        dg_ds = (g_S3_hi(0.0, +h) - g_S3_hi(0.0, -h)) / (2 * h)
        au = -(dg_ds[0, 1] - 0.5 * dg_du[1, 1])
        a_s = -0.5 * dg_ds[1, 1]
        au_list.append(au)
        as_list.append(a_s)
        print(f"  h={h:.4f}: a_u_WP = {au:+.12f},  a_s_WP = {a_s:+.12f},  tr(dg_du)={np.trace(dg_du):+.2e}, tr(dg_ds)={np.trace(dg_ds):+.2e}")

    # Richardson extrapolation in h^2!
    au_rich = (4.0 * au_list[2] - au_list[1]) / 3.0
    as_rich = (4.0 * as_list[2] - as_list[1]) / 3.0
    print(f"  Richardson a_u_WP = {au_rich:+.12f}  (vs old -0.4430438555, diff = {au_rich - (-0.4430438555):+.3e})")
    print(f"  Richardson a_s_WP = {as_rich:+.12f}  (vs old +0.1358246838, diff = {as_rich - (+0.1358246838):+.3e})")

    # Recall d(gamma_WP)/d(a_u_WP) = sqrt(3) * c_1^AB * (1/2) = 0.5 * sqrt(3) * 2.0008025959 = +1.732745916!
    c1_exact = 2.00080259589533
    d_au = au_rich - (-0.4430438555)
    gamma_corrected = 1.326910514339 + 0.5 * np.sqrt(3.0) * c1_exact * d_au
    # Also check how much 0.5 * (n_m_old / n_m_new)^2 shifts alpha, beta, gamma!
    print(f"  High-prec AB norms: n_p = {n_p:.12f}, n_m = {n_m:.12f}")
    print(f"  Corrected gamma_WP^AB = {gamma_corrected:+.12f}")

if __name__ == "__main__":
    main()
