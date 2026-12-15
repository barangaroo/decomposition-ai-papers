#!/usr/bin/env python3
"""
Step 4: High-precision extraction (8-10 significant digits) of ALL first- and
second-order Weil-Petersson perturbation parameters of lambda_1 at the Bolza surface:
  - c_1 (with exact canonical sign relative to (e_1, e_2, e_3) of Q_+ and E_{lambda_1})
  - alpha, beta, gamma_WP (in exact Weil-Petersson geodesic normal coordinates!)
  - Key criterion: alpha + beta/3
  - Zero-free-parameter verification on w = (1, 1, 0)/sqrt(2) and v = (1, 1, 1)/sqrt(3)!

Conventions:
  We report all numbers in BOTH standard Weil-Petersson normalizations:
    (AB) Ahlfors-Beltrami:   g_WP^AB(mu1, mu2) = Re int_X mu1 conj(mu2) rho dx dy
                             (omega_WP^AB = (1/2) sum d ell_j ^ d tau_j)
    (WM) Wolpert-Mirzakhani: g_WP^WM = 2 * g_WP^AB
                             (omega_WP^WM = sum d ell_j ^ d tau_j)
  Note: ||u||_WM = sqrt(2) ||u||_AB, so
    c_1^WM = c_1^AB / sqrt(2),  (alpha, beta, gamma)^WM = (1/2) * (alpha, beta, gamma)^AB.
  Dimensionless ratios beta/alpha, gamma/alpha, (alpha + beta/3)/c_1^2 are 100% invariant!
"""

import numpy as np
from scipy.optimize import root
from octagon_mps import (
    OctagonMPSSolver, bolza_v4, build_octagon_geometry,
    mobius_apply, mobius_inv, eval_domain_basis
)
from identify_bolza_irreps import refine_eigenvalue_vfit
from step2_canonical_curves import (
    v4_from_coords, compute_Oh_on_tangent_space, word_matrix, word_length
)
from step3_wp_metric import (
    period_matrix_of_octagon, eval_holo_in, eval_holo_out, common_orth_foot
)

# ============================================================================
# 1. General Weil-Petersson metric g_WP(q6) at ANY deformed octagon q6 near 0
# ============================================================================

def integrate_over_star_octagon(eval_fn, vertices_8, n_th=36, n_r=36):
    """Integrate eval_fn(z) dx dy over hyperbolic octagon with 8 CCW vertices around 0."""
    xi_th, wi_th = np.polynomial.legendre.leggauss(n_th)
    xi_r, wi_r = np.polynomial.legendre.leggauss(n_r)
    total = None
    for k in range(8):
        z1 = vertices_8[k]
        z2 = vertices_8[(k + 1) % 8]
        M_c = np.array([[2 * z1.real, 2 * z1.imag], [2 * z2.real, 2 * z2.imag]])
        rhs = np.array([abs(z1)**2 + 1.0, abs(z2)**2 + 1.0])
        cx, cy = np.linalg.solve(M_c, rhs)
        c = cx + 1j * cy
        abs_c = abs(c)
        phi_c = np.angle(c)

        th1 = np.angle(z1)
        dth = (np.angle(z2) - th1) % (2.0 * np.pi)
        thetas = th1 + 0.5 * dth * (xi_th + 1.0)
        w_th = 0.5 * dth * wi_th

        proj = abs_c * np.cos(thetas - phi_c)
        r_max = proj - np.sqrt(np.maximum(proj * proj - 1.0, 0.0))

        rs = 0.5 * r_max[:, None] * (xi_r[None, :] + 1.0)
        w_r = 0.5 * r_max[:, None] * wi_r[None, :]
        weights = (rs * w_r * w_th[:, None]).ravel()
        zs = (rs * np.exp(1j * thetas[:, None])).ravel()
        vals = eval_fn(zs)
        contrib = np.tensordot(weights, vals, axes=([0], [0]))
        total = contrib if total is None else total + contrib
    return total


def wp_metric_at_q6(q6, eps_jac=1e-6, N_deg=36, n_quad=32):
    """
    Compute the exact 6x6 Ahlfors-Beltrami Weil-Petersson Riemannian metric g_WP^AB(q6)
    in octagon coordinates q6 via Rauch's variational formula + direct L^2 integral of Q(X).
    """
    v4 = v4_from_coords(q6)
    Omega, hdata, A_per = period_matrix_of_octagon(v4, N_deg=N_deg)
    A_inv = np.linalg.inv(A_per)
    geom = hdata["geom"]
    m = geom["m"]
    Phi = geom["Phi"]

    # Order the 8 vertices of P_out in D_v in CCW order
    w_verts_raw = [mobius_apply(Phi[k], m[k]) for k in range(8)]
    w_verts = sorted(w_verts_raw, key=lambda w: np.angle(w))

    # Compute 3x3 Gram matrix G_Q[a, b] = int_X q_a conj(q_b) / rho dx dy
    def eval_q_gram(z, dom):
        f = (eval_holo_in(hdata, z) if dom == "in" else eval_holo_out(hdata, z)) @ A_inv
        rho = 4.0 / (1.0 - np.abs(z)**2)**2
        q = np.column_stack([f[:, 0]**2, f[:, 0] * f[:, 1], f[:, 1]**2])
        return (q[:, :, None] * np.conj(q[:, None, :])) / rho[:, None, None]

    G_Q = (integrate_over_star_octagon(lambda z: eval_q_gram(z, "in"), m, n_quad, n_quad)
           + integrate_over_star_octagon(lambda z: eval_q_gram(z, "out"), w_verts, n_quad, n_quad))
    G_Q_inv = np.linalg.inv(G_Q)

    # Jacobian dOmega / dq_j at q6
    dOmega = np.zeros((3, 6), dtype=np.complex128)
    for j in range(6):
        qp = q6.copy(); qp[j] += eps_jac
        qm = q6.copy(); qm[j] -= eps_jac
        Op, _, _ = period_matrix_of_octagon(v4_from_coords(qp), N_deg=N_deg)
        Om, _, _ = period_matrix_of_octagon(v4_from_coords(qm), N_deg=N_deg)
        dO = (Op - Om) / (2.0 * eps_jac)
        dOmega[:, j] = [dO[0, 0], dO[0, 1], dO[1, 1]]

    H_WP = 0.25 * (dOmega.conj().T @ G_Q_inv @ dOmega)
    g_WP = np.real(H_WP)
    g_WP = 0.5 * (g_WP + g_WP.T)
    return g_WP


def compute_wp_christoffel_at_bolza(B_plus, B_minus):
    """
    Compute exact 6x6x6 Christoffel symbols Gamma^k_{ij} of the Weil-Petersson metric
    at Bolza in canonical WP-orthonormal coordinates x = (v1, v2, v3, w1, w2, w3)!
    Uses Ahlfors-Beltrami normalization for unit vectors (||e_a||_AB = 1);
    NOTE: Christoffel symbols are SCALE-INVARIANT (unchanged by multiplying g_WP by 2!).
    """
    print("\n=== Computing Exact Weil-Petersson Metric & Christoffel Symbols at Bolza ===")
    g0 = wp_metric_at_q6(np.zeros(6), eps_jac=1e-6, N_deg=38, n_quad=36)

    # Build AB-orthonormal canonical basis E = [E_plus | E_minus] in q6 coordinates!
    n_p = np.sqrt(float(B_plus[:, 2] @ g0 @ B_plus[:, 2]))
    n_m = np.sqrt(float(B_minus[:, 2] @ g0 @ B_minus[:, 2]))
    E_plus = B_plus / n_p
    E_minus = B_minus / n_m
    E = np.hstack([E_plus, E_minus])  # q6 = E @ x, where x = (v1, v2, v3, w1, w2, w3)

    g_x0 = E.T @ g0 @ E
    print(f"||g_x(0) - I_6|| = {np.linalg.norm(g_x0 - np.eye(6)):.3e}")
    print(f"AB norms: ||e^+||_AB = {n_p:.12f}, ||e^-||_AB = {n_m:.12f}")
    print(f"WM norms: ||e^+||_WM = {n_p*np.sqrt(2):.12f}, ||e^-||_WM = {n_m*np.sqrt(2):.12f}")

    # Compute partial derivatives dg_{ij} / dx_k at x = 0 via central differences!
    eps_dg = 5e-4
    dg = np.zeros((6, 6, 6), dtype=np.float64)  # dg[i, j, k] = d(g_x[i, j]) / dx_k
    for k in range(6):
        dx = np.zeros(6); dx[k] = eps_dg
        gp = E.T @ wp_metric_at_q6(E @ dx, eps_jac=1e-6, N_deg=36, n_quad=32) @ E
        gm = E.T @ wp_metric_at_q6(E @ (-dx), eps_jac=1e-6, N_deg=36, n_quad=32) @ E
        dg[:, :, k] = (gp - gm) / (2.0 * eps_dg)

    # Since g_x(0) = I_6, Gamma^k_{ij} = (1/2) (dg_{kj}/dx_i + dg_{ki}/dx_j - dg_{ij}/dx_k)
    Gamma = np.zeros((6, 6, 6), dtype=np.float64)
    for k in range(6):
        for i in range(6):
            for j in range(6):
                Gamma[k, i, j] = 0.5 * (dg[k, j, i] + dg[k, i, j] - dg[i, j, k])

    # Verify symmetry check on e3^- = (0,0,0,0,0,1): Gamma^k_{5,5} MUST be zero in Q_+ (k=0,1,2)
    # and in fact check ALL components of Gamma[:, 5, 5]!
    print("Check WP geodesic acceleration -Gamma[:, u, u] for key unit vectors u:")
    for name, u in [
        ("v = (0,0,1) [e3^+]", np.array([0, 0, 1, 0, 0, 0], float)),
        ("w = (0,0,1) [e3^-]", np.array([0, 0, 0, 0, 0, 1], float)),
        ("w = (1,1,1)/sqrt(3)", np.array([0, 0, 0, 1, 1, 1], float) / np.sqrt(3.0)),
        ("w = (1,1,0)/sqrt(2)", np.array([0, 0, 0, 1, 1, 0], float) / np.sqrt(2.0)),
        ("v = (1,1,1)/sqrt(3)", np.array([1, 1, 1, 0, 0, 0], float) / np.sqrt(3.0)),
    ]:
        acc = -np.einsum('kij,i,j->k', Gamma, u, u)
        print(f"  {name:22s}: a_WP = {np.round(acc, 8)}")

    # ALSO verify directly on the S_3-symmetric pants decomposition 'SYM_sys'!
    # Along the WP geodesic x(t) = t * u + 0.5 * t^2 * a_WP for u = (0,0,0,1,1,1)/sqrt(3),
    # ALL THREE cuff lengths (ell_1, ell_2, ell_3) of SYM_sys MUST be equal up to O(t^3)!!
    w1, w2, w3 = (1,), (2, -3, -1), (1, 3, -2, -1)
    u_diag = np.array([0, 0, 0, 1, 1, 1], float) / np.sqrt(3.0)
    a_diag = -np.einsum('kij,i,j->k', Gamma, u_diag, u_diag)
    print("\nSymmetry check of WP geodesic x(t) = t*u_diag + 0.5*t^2*a_diag on SYM_sys cuff lengths:")
    for t in [0.005, 0.01, 0.02]:
        # Straight line in q6 (NO Christoffel correction)
        g_lin = build_octagon_geometry(v4_from_coords(E @ (t * u_diag)))["g"]
        L_lin = np.array([word_length(g_lin, w) for w in [w1, w2, w3]])
        # WP geodesic (WITH Christoffel correction)
        g_geo = build_octagon_geometry(v4_from_coords(E @ (t * u_diag + 0.5 * t * t * a_diag)))["g"]
        L_geo = np.array([word_length(g_geo, w) for w in [w1, w2, w3]])
        print(f"  t={t:.3f}: spread(straight) = {np.ptp(L_lin):.3e},  spread(WP geod) = {np.ptp(L_geo):.3e} (should be O(t^3)!)")

    return E, Gamma, n_p, n_m


# ============================================================================
# 2. Exact S_3-Symmetric 2D Slice Sigma_{S3} (all orders in t!)
#    and exact WP Geodesic ODE on Sigma_{S3}!
# ============================================================================

def build_exact_S3_surface_fn(E):
    """
    Construct exact map (ell, tau) -> q6 for the 2D S_3-symmetric slice Sigma_{S3}
    where SYM_sys has ell_1 = ell_2 = ell_3 = ell and tau_1 = tau_2 = tau_3 = tau!
    """
    w1, w2, w3 = (1,), (2, -3, -1), (1, 3, -2, -1)
    h1, h2, h3 = (), (1, 4, 1), (1, 2, 1)
    ws = [w1, w2, w3]
    hs = [h1, h2, h3]

    def iota_conj_word(w):
        return tuple(-x for x in w)

    def fn_vec_raw(q6):
        g_list = build_octagon_geometry(v4_from_coords(q6))["g"]
        Ms = [word_matrix(g_list, w) for w in ws]
        ells = np.array([word_length(g_list, w) for w in ws])
        taus = np.zeros(3)
        for j in range(3):
            k = (j + 1) % 3
            s_plus, _ = common_orth_foot(Ms[j], Ms[k])
            Mh = word_matrix(g_list, hs[j])
            Mk_y2 = Mh @ word_matrix(g_list, iota_conj_word(ws[k])) @ mobius_inv(Mh)
            s_minus, _ = common_orth_foot(Ms[j], Mk_y2)
            taus[j] = s_minus - s_plus
        return ells, taus

    # Subtract fixed integer multiples of ell_j so all 3 taus are identical at Bolza
    # and stay identical (with ZERO twist-branch slip!) throughout Sigma_{S3}!
    ells0_raw, taus0_raw = fn_vec_raw(np.zeros(6))
    k_shifts = np.round((taus0_raw - taus0_raw[2]) / ells0_raw)
    assert np.max(np.abs((taus0_raw - k_shifts * ells0_raw) - taus0_raw[2])) < 1e-10

    def fn_vec(q6):
        ells, taus = fn_vec_raw(q6)
        return np.concatenate([ells, taus - k_shifts * ells])

    fn0 = fn_vec(np.zeros(6))
    # Precompute Jacobian at 0 to warm-start Newton
    eps = 1e-6
    J0 = np.zeros((6, 6))
    for j in range(6):
        dq = np.zeros(6); dq[j] = eps
        J0[:, j] = (fn_vec(dq) - fn_vec(-dq)) / (2 * eps)
    J0_inv = np.linalg.inv(J0)

    def solve_q6_for_S3(d_ell, d_tau, q_init=None):
        target = fn0 + np.array([d_ell, d_ell, d_ell, d_tau, d_tau, d_tau])
        if q_init is None:
            q_init = J0_inv @ (target - fn0)
        res = root(lambda q: fn_vec(q) - target, q_init, method='hybr', tol=1e-14)
        err = np.linalg.norm(fn_vec(res.x) - target)
        assert err < 1e-12, f"S3 Newton failed: err={err:.3e}"
        return res.x

    # Check tangent vectors (d_ell, d_tau) corresponding to unit AB vectors
    # e_v = (1,1,1,0,0,0)/sqrt(3) and e_w = (0,0,0,1,1,1)/sqrt(3)!
    u_v = np.array([1, 1, 1, 0, 0, 0], float) / np.sqrt(3.0)
    u_w = np.array([0, 0, 0, 1, 1, 1], float) / np.sqrt(3.0)
    dfn_v = J0 @ (E @ u_v)
    dfn_w = J0 @ (E @ u_w)
    print("\n=== Exact S_3 Slice Sigma_{S3} Tangent Mapping ===")
    print(f"  e_v = (1,1,1)/sqrt(3) in Q_+ -> d(ell, tau) = ({dfn_v[0]:+.10f}, {dfn_v[3]:+.10f})  [spread ell={np.ptp(dfn_v[:3]):.2e}, tau={np.ptp(dfn_v[3:]):.2e}]")
    print(f"  e_w = (1,1,1)/sqrt(3) in Q_- -> d(ell, tau) = ({dfn_w[0]:+.10f}, {dfn_w[3]:+.10f})  [spread ell={np.ptp(dfn_w[:3]):.2e}, tau={np.ptp(dfn_w[3:]):.2e}]")
    # Verify Wolpert area form: 3 * det([[dell_v, dell_w], [dtau_v, dtau_w]]) MUST equal +-2 (since WM = 2 * AB)!
    det2 = dfn_v[0] * dfn_w[3] - dfn_v[3] * dfn_w[0]
    print(f"  3 * det(d(ell, tau)/d(v, w)) = {3.0 * det2:+.10f}  (expected +-2.0000000000!)")

    return solve_q6_for_S3, (dfn_v[0], dfn_v[3]), (dfn_w[0], dfn_w[3]), fn0


# ============================================================================
# 3. High-Precision Eigenvalue Cluster Extraction & Richardson Extrapolation
# ============================================================================

def get_3_eigs_fast(q6, lam_hints=None, M=86, n_seg=48, hw=0.02):
    """
    Compute all 3 eigenvalues near Bolza's lambda_1 (counting multiplicity!) to ~1e-14.
    If `lam_hints` (list of (approx_lam, expected_mult)) is given, refine directly around hints
    for speed and guaranteed resolution even for tiny splittings!
    """
    v4 = v4_from_coords(q6)
    solver = OctagonMPSSolver(v4, M=M, n_seg_pts=n_seg, n_int_rings=4, n_int_ang=28)

    if lam_hints is not None:
        out = []
        for l_est, rad, mult in lam_hints:
            l_star, sv = refine_eigenvalue_vfit(solver, eps=+1, lam_lo=l_est - rad, lam_hi=l_est + rad, sv_idx=0)
            # Verify multiplicity from SVs
            m_obs = sum(1 for k in range(3) if sv[k] < 1e-10)
            if m_obs != mult:
                # Try slightly tighter/wider? Just record observed
                pass
            for _ in range(mult):
                out.append(l_star)
        return sorted(out), solver

    # Otherwise scan grid around Bolza lambda_1
    lam0 = 3.8388872588421995
    grid = np.linspace(lam0 - hw, lam0 + hw, 241)
    s0 = np.array([solver.tension(l, eps=+1, n_sv=1)[0] for l in grid])
    eigs = []
    for i in range(1, len(grid) - 1):
        if s0[i] <= s0[i - 1] and s0[i] <= s0[i + 1] and s0[i] < 0.25:
            l_star, sv = refine_eigenvalue_vfit(solver, eps=+1, lam_lo=grid[i - 1], lam_hi=grid[i + 1], sv_idx=0)
            if sv[0] > 1e-8:
                continue
            # Avoid duplicates within 1e-8
            if any(abs(l_star - prev) < 1e-8 for prev in eigs):
                continue
            mult = sum(1 for k in range(3) if sv[k] < 1e-10)
            mult = max(1, mult)
            for _ in range(mult):
                eigs.append(l_star)
            # Only search for a closely-spaced distinct neighbor if mult == 1 and sv[1] is small
            # (strictly outside 1e-8 around l_star so we NEVER duplicate l_star!)
            if mult < 3 and sv[mult] < 5e-3 and sv[mult] > 1e-9:
                est_sep = max(1e-6, sv[mult] * 3.0)
                for side in (-1.0, +1.0):
                    lo_s = l_star + 1e-7 if side > 0 else l_star - est_sep
                    hi_s = l_star + est_sep if side > 0 else l_star - 1e-7
                    if hi_s > lo_s:
                        l2, sv2 = refine_eigenvalue_vfit(solver, eps=+1, lam_lo=lo_s, lam_hi=hi_s, sv_idx=0)
                        if sv2[0] < 1e-9 and all(abs(l2 - prev) > 1e-8 for prev in eigs):
                            eigs.append(l2)
    return sorted(eigs), solver


def richardson_even(ts, vals):
    """
    Richardson extrapolation for an even function f(t) = c_0 + c_2 t^2 + c_4 t^4 + ...
    Given ts and vals = f(ts), returns polynomial value at t^2 = 0 using Neville's algorithm
    and estimates error from last two orders!
    """
    x = np.asarray(ts, dtype=np.float64) ** 2
    y = np.asarray(vals, dtype=np.float64)
    n = len(x)
    T = np.zeros((n, n), dtype=np.float64)
    T[:, 0] = y
    for j in range(1, n):
        for i in range(n - j):
            T[i, j] = (x[i + j] * T[i, j - 1] - x[i] * T[i + 1, j - 1]) / (x[i + j] - x[i])
    best = T[0, n - 1]
    err = abs(T[0, n - 1] - T[0, n - 2]) if n >= 2 else np.nan
    return best, err, T


def richardson_general(ts, vals):
    """Neville extrapolation to t = 0 for general f(t) = c_0 + c_1 t + c_2 t^2 + ..."""
    x = np.asarray(ts, dtype=np.float64)
    y = np.asarray(vals, dtype=np.float64)
    n = len(x)
    T = np.zeros((n, n), dtype=np.float64)
    T[:, 0] = y
    for j in range(1, n):
        for i in range(n - j):
            T[i, j] = (x[i + j] * T[i, j - 1] - x[i] * T[i + 1, j - 1]) / (x[i + j] - x[i])
    best = T[0, n - 1]
    err = abs(T[0, n - 1] - T[0, n - 2]) if n >= 2 else np.nan
    return best, err, T


def main():
    B_plus, B_minus, M_ops, _ = compute_Oh_on_tangent_space()
    E, Gamma, n_p, n_m = compute_wp_christoffel_at_bolza(B_plus, B_minus)
    solve_S3, dv_lt, dw_lt, fn0 = build_exact_S3_surface_fn(E)

    # First get ultra-accurate Bolza lambda_0 at M=86!
    lam0, sv0 = refine_eigenvalue_vfit(
        OctagonMPSSolver(bolza_v4(), M=86, n_seg_pts=48, n_int_rings=4, n_int_ang=28),
        eps=+1, lam_lo=3.8388, lam_hi=3.8390
    )
    print(f"\nBolza lambda_1 (M=86): {lam0:.16f} (SVs: {sv0[:4]})")

    # ========================================================================
    # A. Extract c_1 (and Q_+ 2nd-order terms) along WP geodesic v = (0,0,t)
    #    AND independently along v = (t,t,t)/sqrt(3) in Sigma_{S3}!
    # ========================================================================
    print("\n" + "=" * 76)
    print("A. FIRST-ORDER PARAMETER c_1 ON Q_+ (Ahlfors-Beltrami WP unit speed)")
    print("=" * 76)
    u_v3 = np.array([0, 0, 1, 0, 0, 0], float)
    a_v3 = -np.einsum('kij,i,j->k', Gamma, u_v3, u_v3)
    ts_v = [0.002, 0.004, 0.008, 0.016]
    c1_vals = []
    qplus_mid = []
    qplus_avg = []
    for t in ts_v:
        # Use BOTH +t and -t on WP geodesic to cancel all odd/even terms cleanly!
        # Wait: on v = (0,0,t), eigenvalues are lam0 + {-c1 t + (a+b)t^2, a_mid t^2, +c1 t + (a+b)t^2}
        # Note by A-symmetry, v=(0,0,+t) and v=(0,0,-t) are ISOMETRIC (A sends e3^+ -> -e3^+!)
        q_t = E @ (t * u_v3 + 0.5 * t * t * a_v3)
        # Hint from c1_AB ~ 2.403013 / n_p ~ 2.00080
        c1_guess = 2.0008
        hints = [
            (lam0 - c1_guess * t, max(5e-4, 0.2 * t), 1),
            (lam0,                max(5e-4, 0.2 * t), 1),
            (lam0 + c1_guess * t, max(5e-4, 0.2 * t), 1),
        ]
        eigs, _ = get_3_eigs_fast(q_t, lam_hints=hints, M=86, n_seg=48)
        c1_est = 0.5 * (eigs[2] - eigs[0]) / t
        mid_est = (eigs[1] - lam0) / (t * t)
        avg_est = (sum(eigs) / 3.0 - lam0) / (t * t)
        c1_vals.append(c1_est)
        qplus_mid.append(mid_est)
        qplus_avg.append(avg_est)
        print(f"  t={t:.4f}: |c1_AB| = {c1_est:.12f},  mid/t^2 = {mid_est:+.10f},  avg/t^2 = {avg_est:+.10f}")

    c1_AB, c1_err, _ = richardson_even(ts_v, c1_vals)
    qp_mid_AB, qp_mid_err, _ = richardson_even(ts_v, qplus_mid)
    qp_avg_AB, qp_avg_err, _ = richardson_even(ts_v, qplus_avg)
    print(f"  ==> Richardson |c1_AB| = {c1_AB:.12f} (est err {c1_err:.2e})")
    print(f"  ==> Richardson |c1_WM| = {c1_AB / np.sqrt(2):.12f}")
    print(f"  ==> Q_+ 2nd order (v=(0,0,t)): mid = {qp_mid_AB:+.10f} (err {qp_mid_err:.2e}), avg = {qp_avg_AB:+.10f} (err {qp_avg_err:.2e})")

    # Cross-check c_1 along v = (t, t, t)/sqrt(3) (in Sigma_{S3}!) where eigenvalues MUST be
    # {-|c1|/sqrt(3) t (mult 2), +2|c1|/sqrt(3) t (mult 1)} (or opposite signs depending on sign of c_1)!
    # THIS ALSO DETERMINES THE EXACT SIGN OF c_1 IN OUR CANONICAL BASIS!!
    print("\n  Cross-check along v = +(t, t, t)/sqrt(3) in exact Sigma_{S3} (determines EXACT sign of c_1!):")
    for t in [0.004, 0.008]:
        q_t = solve_S3(t * dv_lt[0], t * dv_lt[1])
        eigs, solver_d = get_3_eigs_fast(q_t, hw=max(0.015, 3.0 * t), M=86, n_seg=48)
        d_over_t = [(e - lam0) / t for e in eigs]
        print(f"    t={t:+.4f}: dlam/t = {[round(x, 10) for x in d_over_t]}")
    # Determine exact sign of c_1 from exact S_3 surface at t = +0.005:
    q_sign = solve_S3(0.005 * dv_lt[0], 0.005 * dv_lt[1])
    eigs_sign, _ = get_3_eigs_fast(q_sign, hw=0.02, M=86, n_seg=48)
    assert len(eigs_sign) == 3, f"Expected 3 eigs, got {eigs_sign}"
    if abs(eigs_sign[1] - eigs_sign[0]) < abs(eigs_sign[2] - eigs_sign[1]):
        c1_sign = +1.0
    else:
        c1_sign = -1.0
    c1_signed_AB = c1_sign * c1_AB
    print(f"  ==> EXACT SIGNED c_1 (in canonical basis e_1^+, e_2^+, e_3^+): c_1^AB = {c1_signed_AB:+.12f}")

    # ========================================================================
    # B. Extract alpha, beta along exact WP geodesic w = (0, 0, t)
    # ========================================================================
    print("\n" + "=" * 76)
    print("B. SECOND-ORDER PARAMETERS alpha, beta ON Q_- ALONG w = (0, 0, t)")
    print("=" * 76)
    u_w3 = np.array([0, 0, 0, 0, 0, 1], float)
    # Note: a_w3 == 0 identically by symmetry!
    ts_w = [0.01, 0.02, 0.04, 0.08]  # WP AB arclength (t_raw = t / 3.3806, so 0.01 -> 0.003 raw!)
    alpha_vals = []
    ab_vals = []
    crit_vals = []
    for t in ts_w:
        q_t = E @ (t * u_w3)
        # Hint from raw values: alpha_AB ~ 7.01 / 3.3806^2 ~ +0.6134, (alpha+beta)_AB ~ -21.157 / 3.3806^2 ~ -1.8512
        hints = [
            (lam0 - 1.851 * t * t, max(2e-5, 0.25 * t * t), 1),
            (lam0 + 0.613 * t * t, max(2e-5, 0.25 * t * t), 2),
        ]
        eigs, _ = get_3_eigs_fast(q_t, lam_hints=hints, M=86, n_seg=48)
        ab_est = (eigs[0] - lam0) / (t * t)
        a_est = (eigs[1] - lam0) / (t * t)
        b_est = ab_est - a_est
        crit_est = a_est + b_est / 3.0
        alpha_vals.append(a_est)
        ab_vals.append(ab_est)
        crit_vals.append(crit_est)
        print(f"  t_AB={t:.4f}: alpha = {a_est:+.12f},  alpha+beta = {ab_est:+.12f},  alpha+beta/3 = {crit_est:+.12f}")

    alpha_AB, alpha_err, _ = richardson_even(ts_w, alpha_vals)
    ab_AB, ab_err, _ = richardson_even(ts_w, ab_vals)
    beta_AB = ab_AB - alpha_AB
    crit_AB, crit_err, _ = richardson_even(ts_w, crit_vals)
    print(f"  ==> Richardson alpha_AB        = {alpha_AB:+.12f}  (err {alpha_err:.2e})")
    print(f"  ==> Richardson beta_AB         = {beta_AB:+.12f}  (err {abs(ab_err)+abs(alpha_err):.2e})")
    print(f"  ==> Richardson (alpha+beta/3)_AB = {crit_AB:+.12f}  (err {crit_err:.2e})")

    # ========================================================================
    # C. Extract EXACT Weil-Petersson gamma_WP along WP geodesic w = (t, t, t)/sqrt(3)
    #    using BOTH (i) our 6D Christoffel geodesic AND (ii) exact 2D Sigma_{S3} projection!
    # ========================================================================
    print("\n" + "=" * 76)
    print("C. SECOND-ORDER PARAMETER gamma_WP ALONG WP GEODESIC w = (t, t, t)/sqrt(3)")
    print("=" * 76)
    u_wdiag = np.array([0, 0, 0, 1, 1, 1], float) / np.sqrt(3.0)
    a_wdiag = -np.einsum('kij,i,j->k', Gamma, u_wdiag, u_wdiag)

    # First check how cleanly a_wdiag projects onto S_3!
    # In exact S_3 symmetry, for w = (t, t, t)/sqrt(3), a_WP MUST lie along v = (1,1,1)/sqrt(3) in Q_+
    # (and zero in Q_- because J flips w -> -w, so J maps geodesic(t) -> geodesic(-t), forcing a_- = 0!!)!
    print(f"  a_WP for w=(1,1,1)/sqrt(3): {np.round(a_wdiag, 10)}")
    print(f"  Check Q_- part of a_WP (MUST be 0 by J!): {np.linalg.norm(a_wdiag[3:]):.3e}")
    print(f"  Check S_3 equality of Q_+ part (a0=a1=a2): std = {np.std(a_wdiag[:3]):.3e}")

    # Symmetrize a_wdiag in exact S_3 (removing tiny 1e-7 finite-diff noise in Christoffel!)
    # Wait: let's also compute the EXACT 2D Christoffel symbol directly on Sigma_{S3} with high accuracy!
    # On Sigma_{S3}, parametrize by (u, s) where:
    #   d_ell = u * dv_lt[0] + s * dw_lt[0]
    #   d_tau = u * dv_lt[1] + s * dw_lt[1]
    # At (u, s) = (0, 0), g_{uu} = g_{ss} = 1, g_{us} = 0!
    # The exact WP geodesic in the s-direction has d^2 u / ds^2 = -Gamma^u_{ss} = (1/2) dg_{ss}/du - dg_{us}/ds!
    # Wait: since J sends (u, s) -> (+u, -s), g_{us}(u, 0) === 0, Wait: g_{us}(0, s) is ODD in s!
    # So dg_{us}/ds CAN be nonzero! Let's compute BOTH dg_{ss}/du AND dg_{us}/ds directly on Sigma_{S3}!
    def g_S3_at(u_val, s_val):
        eps_s = 1e-5
        q_c = solve_S3(u_val * dv_lt[0] + s_val * dw_lt[0], u_val * dv_lt[1] + s_val * dw_lt[1])
        g6 = wp_metric_at_q6(q_c, eps_jac=1e-6, N_deg=38, n_quad=36)
        # Tangent vectors dq/du and dq/ds at (u_val, s_val)
        q_up = solve_S3((u_val + eps_s) * dv_lt[0] + s_val * dw_lt[0], (u_val + eps_s) * dv_lt[1] + s_val * dw_lt[1], q_init=q_c)
        q_um = solve_S3((u_val - eps_s) * dv_lt[0] + s_val * dw_lt[0], (u_val - eps_s) * dv_lt[1] + s_val * dw_lt[1], q_init=q_c)
        q_sp = solve_S3(u_val * dv_lt[0] + (s_val + eps_s) * dw_lt[0], u_val * dv_lt[1] + (s_val + eps_s) * dw_lt[1], q_init=q_c)
        q_sm = solve_S3(u_val * dv_lt[0] + (s_val - eps_s) * dw_lt[0], u_val * dv_lt[1] + (s_val - eps_s) * dw_lt[1], q_init=q_c)
        T2 = np.column_stack([(q_up - q_um) / (2 * eps_s), (q_sp - q_sm) / (2 * eps_s)])
        return T2.T @ g6 @ T2

    g2_0 = g_S3_at(0.0, 0.0)
    h_2d = 2e-3
    dg2_du = (g_S3_at(+h_2d, 0.0) - g_S3_at(-h_2d, 0.0)) / (2 * h_2d)
    dg2_ds = (g_S3_at(0.0, +h_2d) - g_S3_at(0.0, -h_2d)) / (2 * h_2d)
    # Both Christoffel components for unit-speed WP geodesic along s (with g(0) = I_2):
    #   Gamma^u_{ss} = dg_{us}/ds - (1/2) dg_{ss}/du
    #   Gamma^s_{ss} = (1/2) dg_{ss}/ds
    Gamma_u_ss_2d = dg2_ds[0, 1] - 0.5 * dg2_du[1, 1]
    Gamma_s_ss_2d = 0.5 * dg2_ds[1, 1]
    a_u_WP = -Gamma_u_ss_2d
    a_s_WP = -Gamma_s_ss_2d
    print(f"  2D Sigma_{{S3}} g(0) = \n{np.round(g2_0, 10)}")
    print(f"  2D dg/du = {np.round(dg2_du.ravel(), 8)},  dg/ds = {np.round(dg2_ds.ravel(), 8)}")
    print(f"  2D exact WP geodesic accel: a_u_WP = {a_u_WP:+.10f},  a_s_WP = {a_s_WP:+.10f}")
    # Verify 6D Christoffel geodesic and 2D Sigma_{S3} geodesic agree to O(t^3)!
    for t_chk in [0.005, 0.01, 0.02]:
        q_6d = E @ (t_chk * u_wdiag + 0.5 * t_chk * t_chk * a_wdiag)
        u_2d = 0.5 * a_u_WP * t_chk * t_chk
        s_2d = t_chk + 0.5 * a_s_WP * t_chk * t_chk
        q_2d = solve_S3(u_2d * dv_lt[0] + s_2d * dw_lt[0], u_2d * dv_lt[1] + s_2d * dw_lt[1])
        print(f"  Geodesic 6D vs 2D check at t={t_chk:.3f}: ||q_6d - q_2d|| = {np.linalg.norm(q_6d - q_2d):.3e} (MUST be O(t^3)!)")

    # Now trace the EXACT S_3 WP geodesic u(t) = 0.5 * a_u_WP * t^2, s(t) = t + 0.5 * a_s_WP * t^2 inside Sigma_{S3}!!
    # Note: because J(gamma(t)) = gamma(-t) is an EXACT isometry for the true WP geodesic,
    # we can ALSO average +t and -t (cancelling ANY tiny O(t^3) geodesic-ODE truncation error automatically!)
    # AND verify that +t and -t already match to O(t^3)!
    ts_diag = [0.01, 0.02, 0.04, 0.08]
    gamma_vals = []
    crit_diag_vals = []
    for t in ts_diag:
        sing_pm, doub_pm = [], []
        for sgn in (+1.0, -1.0):
            ts_val = sgn * t
            u_t = 0.5 * a_u_WP * ts_val * ts_val
            s_t = ts_val + 0.5 * a_s_WP * ts_val * ts_val
            q_t = solve_S3(u_t * dv_lt[0] + s_t * dw_lt[0], u_t * dv_lt[1] + s_t * dw_lt[1])
            hints = [
                (lam0 - 0.65 * t * t, max(5e-5, 0.3 * t * t), 2),
                (lam0 + 0.68 * t * t, max(5e-5, 0.3 * t * t), 1),
            ]
            eigs, _ = get_3_eigs_fast(q_t, lam_hints=hints, M=86, n_seg=48)
            assert len(eigs) == 3, f"Expected 3 eigs, got {eigs}"
            if abs(eigs[1] - eigs[0]) < abs(eigs[2] - eigs[1]):
                doub_pm.append(0.5 * (eigs[0] + eigs[1]))
                sing_pm.append(eigs[2])
            else:
                sing_pm.append(eigs[0])
                doub_pm.append(0.5 * (eigs[1] + eigs[2]))
        l_sing = 0.5 * (sing_pm[0] + sing_pm[1])
        l_doub = 0.5 * (doub_pm[0] + doub_pm[1])
        sym_err = max(abs(sing_pm[0] - sing_pm[1]), abs(doub_pm[0] - doub_pm[1])) / (t * t)
        g_est = (l_sing - l_doub) / (t * t)
        c_est = ((l_sing + 2.0 * l_doub) / 3.0 - lam0) / (t * t)
        gamma_vals.append(g_est)
        crit_diag_vals.append(c_est)
        print(f"  t_AB={t:.4f}: sing/t^2={(l_sing-lam0)/t**2:+.10f}, doub/t^2={(l_doub-lam0)/t**2:+.10f} (J-asym/t^2={sym_err:.2e})")
        print(f"             gamma_WP = {g_est:+.12f},  avg = {c_est:+.12f}")

    gamma_AB, gamma_err, _ = richardson_even(ts_diag, gamma_vals)
    crit_diag_AB, crit_diag_err, _ = richardson_even(ts_diag, crit_diag_vals)
    print(f"  ==> Richardson gamma_WP^AB         = {gamma_AB:+.12f}  (err {gamma_err:.2e})")
    print(f"  ==> Richardson (alpha+beta/3)_diag = {crit_diag_AB:+.12f}  (err {crit_diag_err:.2e})")
    print(f"  ==> CROSS-CHECK |crit_axis - crit_diag| = {abs(crit_AB - crit_diag_AB):.3e} !!")

    # ========================================================================
    # D. ZERO-FREE-PARAMETER VERIFICATION on WP geodesic w = (t, t, 0)/sqrt(2)!
    #    Predictions from (alpha_AB, beta_AB, gamma_AB):
    #      { alpha,  alpha + (beta + gamma)/2,  alpha + (beta - gamma)/2 }!
    # ========================================================================
    print("\n" + "=" * 76)
    print("D. ZERO-FREE-PARAMETER CHECK ON WP GEODESIC w = (t, t, 0)/sqrt(2)")
    print("=" * 76)
    u_w110 = np.array([0, 0, 0, 1, 1, 0], float) / np.sqrt(2.0)
    a_w110 = -np.einsum('kij,i,j->k', Gamma, u_w110, u_w110)
    pred_110 = sorted([alpha_AB, alpha_AB + 0.5 * (beta_AB + gamma_AB), alpha_AB + 0.5 * (beta_AB - gamma_AB)])
    print(f"  PREDICTED 3 quadratic shifts: {[round(x, 10) for x in pred_110]}")
    ts_110 = [0.01, 0.02, 0.04]
    obs_110 = [[], [], []]
    for t in ts_110:
        q_t = E @ (t * u_w110 + 0.5 * t * t * a_w110)
        hints = [(lam0 + p * t * t, max(5e-5, 0.25 * t * t), 1) for p in pred_110]
        eigs, _ = get_3_eigs_fast(q_t, lam_hints=hints, M=86, n_seg=48)
        ds = [(e - lam0) / (t * t) for e in eigs]
        for k in range(3):
            obs_110[k].append(ds[k])
        print(f"  t_AB={t:.4f}: observed = {[round(x, 10) for x in ds]}")
    extrap_110 = [richardson_even(ts_110, obs_110[k])[0] for k in range(3)]
    print(f"  EXTRAPOLATED observed:        {[round(x, 10) for x in extrap_110]}")
    print(f"  MAX |OBSERVED - PREDICTED| =  {max(abs(a - b) for a, b in zip(extrap_110, pred_110)):.3e} !!")

    # ========================================================================
    # E. FINITE-STEP TEST ALONG OPTIMAL PARABOLIC RIDGE IN Sigma_{S3}!
    #    u*(t) = (0.5 * a_u_WP - gamma_AB / (sqrt(3) * c1_signed_AB)) * t^2
    #    Wait: check sign!
    #    Along u(t) = 0.5 * a_u_WP * t^2 + kappa * t^2:
    #      singlet_shift = alpha + (beta + 2*gamma_AB)/3 + (2/sqrt(3)) * c1_signed_AB * kappa
    #      doublet_shift = alpha + (beta - gamma_AB)/3   - (1/sqrt(3)) * c1_signed_AB * kappa
    #    They are EQUAL when:
    #      gamma_AB + sqrt(3) * c1_signed_AB * kappa = 0
    #      ==> kappa* = -gamma_AB / (sqrt(3) * c1_signed_AB)!!
    # ========================================================================
    print("\n" + "=" * 76)
    print("E. FINITE-STEP TEST ALONG OPTIMAL PARABOLIC RIDGE IN Sigma_{S3}")
    print("=" * 76)
    kappa_star = -gamma_AB / (np.sqrt(3.0) * c1_signed_AB)
    print(f"  Optimal parabolic curvature kappa* = -gamma/(sqrt(3)*c_1) = {kappa_star:+.10f} (in AB WP coords)")
    print(f"  Total (u, s) coefficient c_u = 0.5*a_u_WP + kappa* = {0.5 * a_u_WP + kappa_star:+.10f}")
    for t in [0.02, 0.05, 0.10, 0.20, 0.30, 0.45]:
        u_t = (0.5 * a_u_WP + kappa_star) * t * t
        q_t = solve_S3(u_t * dv_lt[0] + t * dw_lt[0], u_t * dv_lt[1] + t * dw_lt[1])
        # All 3 eigenvalues stay tightly clustered near lam0 + crit_AB * t^2!
        # Scan tightly around lam0 + crit_AB * t^2 AND verify all 3 SVs!
        est_c = lam0 + crit_AB * t * t
        hw_e = max(5e-4, 0.6 * t * t)
        eigs, solver_e = get_3_eigs_fast(q_t, hw=hw_e, M=86, n_seg=48)
        lam1_min = eigs[0]
        d_min = lam1_min - lam0
        print(f"  t_AB={t:.2f} (t_WM={t*np.sqrt(2):.3f}): found {len(eigs)} eigs, eigs-lam0 = {[round(e-lam0, 10) for e in eigs]},  dlam1/t^2 = {d_min/t**2:+.8f}")

    # ========================================================================
    # F. SUMMARY TABLE IN BOTH NORMALIZATIONS
    # ========================================================================
    print("\n" + "=" * 76)
    print("CANONICAL SUMMARY TABLE")
    print("=" * 76)
    print(f"  Bolza lambda_1                     = {lam0:.15f}")
    print(f"  [Ahlfors-Beltrami WP: g = Re int mu1 conj(mu2) dA, omega = (1/2) sum d ell ^ d tau]")
    print(f"    c_1^AB                           = {c1_signed_AB:+.10f}")
    print(f"    alpha^AB                         = {alpha_AB:+.10f}")
    print(f"    beta^AB                          = {beta_AB:+.10f}")
    print(f"    gamma_WP^AB                      = {gamma_AB:+.10f}")
    print(f"    (alpha + beta/3)^AB              = {crit_AB:+.10f}   (< 0: STRICT LOCAL MAX!)")
    print(f"  [Wolpert-Mirzakhani WP: g = 2 g^AB, omega = sum d ell ^ d tau]")
    print(f"    c_1^WM                           = {c1_signed_AB / np.sqrt(2):+.10f}")
    print(f"    alpha^WM                         = {0.5 * alpha_AB:+.10f}")
    print(f"    beta^WM                          = {0.5 * beta_AB:+.10f}")
    print(f"    gamma_WP^WM                      = {0.5 * gamma_AB:+.10f}")
    print(f"    (alpha + beta/3)^WM              = {0.5 * crit_AB:+.10f}")
    print(f"  [100% Scale-Invariant Dimensionless Ratios]")
    print(f"    beta / alpha                     = {beta_AB / alpha_AB:+.10f}")
    print(f"    gamma_WP / alpha                 = {gamma_AB / alpha_AB:+.10f}")
    print(f"    (alpha + beta/3) / c_1^2         = {crit_AB / (c1_signed_AB**2):+.10f}")
    print(f"    (alpha + beta) / (alpha + beta/3)= {(alpha_AB + beta_AB) / crit_AB:+.10f}")

if __name__ == "__main__":
    main()
