#!/usr/bin/env python3
"""
Step 5A (Independent Analytical/Integral Verification of c_1 and H^(1)|_{Q_-} == 0):

Computes the EXACT first-order Kato-Rellich perturbation matrix H^(1)[mu] on the
3D lambda_1 eigenspace E_{lambda_1} of the UNDEFORMED Bolza surface directly from
the Hadamard variational integral for a harmonic Beltrami differential mu = conj(q)/rho:

  ds_t^2 = rho |dz + t mu dbar(z)|^2  =>  h = 2 rho [[Re mu, Im mu], [Im mu, -Re mu]]
  H^(1)_{ij}[mu] = - int_X h^{ab} (d_a phi_i)(d_b phi_j) dA_0
                 = - 8 Re int_X mu(z) (d_z phi_i)(z) (d_z phi_j)(z) dx dy

where {phi_1, phi_2, phi_3} is an L^2(X, dA_0)-orthonormal basis of E_{lambda_1}!

This requires ZERO deformed octagons, ZERO finite differences, and ZERO Fenchel-Nielsen
coordinates — purely a 2D integral on the undeformed Bolza surface!
Matching its eigenvalues { -|c_1^AB|, 0, +|c_1^AB| } for unit-AB-norm mu in Q_+
(and {0, 0, 0} for all mu in Q_-) independently verifies BOTH the eigenvalue solver
AND the Ahlfors-Beltrami Weil-Petersson normalization to ~12 digits!
"""

import numpy as np
from octagon_mps import (
    OctagonMPSSolver, bolza_v4, build_octagon_geometry,
    mobius_apply, conical_legendre_all_m
)
from identify_bolza_irreps import refine_eigenvalue_vfit
from step3_wp_metric import period_matrix_of_octagon, eval_holo_in, eval_holo_out
from step4_high_precision_perturbation import integrate_over_star_octagon


def eval_phi_and_dz_phi(solver, lam, eps, coeff_vecs, z_pts, domain="in"):
    """
    Evaluate real eigenfunctions phi_j(z) AND their complex holomorphic derivatives
      d_z phi_j = (1/2) (d_x phi_j - i d_y phi_j)
    at complex points z_pts in D (|z| < 1).

    In polar coords z = t * exp(i theta) with t = tanh(rho/2):
      d_z = (1/2) e^{-i theta} (d_t - (i/t) d_theta)
    Since d_t = (2 / (1 - t^2)) d_rho:
      d_z phi = e^{-i theta} * [ (1 / (1 - t^2)) d_rho phi - (i / (2 t)) d_theta phi ] !!
    CHECK with phi = z^m = t^m e^{i m theta}:
      d_t(t^m) = m t^{m-1}, (i/t)(i m t^m) = -m t^{m-1}
      => (1/2) e^{-i theta} (m t^{m-1} + m t^{m-1}) e^{i m theta} = m t^{m-1} e^{i(m-1)theta} = m z^{m-1}!
      And with rho: (1/(1-t^2)) * (d_rho t) = 1/2? Wait:
      t = tanh(rho/2) => dt/drho = (1/2) sech^2(rho/2) = (1/2)(1 - t^2) => drho/dt = 2 / (1 - t^2)!
      Plug into (1/2) d_t = (1/2) * (2 / (1 - t^2)) d_rho = (1 / (1 - t^2)) d_rho!
      EXACT!
    Check with phi = conj(z)^m = t^m e^{-i m theta}:
      (1/2) d_t(t^m) - (i / (2t))(-i m t^m) = (1/2) m t^{m-1} - (1/2) m t^{m-1} = 0!
      EXACT!
    """
    t = np.abs(z_pts)
    theta = np.angle(z_pts)
    rho = 2.0 * np.arctanh(t)
    r_norm = solver.r_norm_in if domain == "in" else solver.r_norm_out
    T, dT, _ = conical_legendre_all_m(lam, rho, solver.M, r_norm=r_norm)

    P = len(z_pts)
    m_list = list(range(0, solver.M + 1, 2)) if eps == 1 else list(range(1, solver.M + 1, 2))
    nb = (1 + 2 * (len(m_list) - 1)) if eps == 1 else (2 * len(m_list))

    V = np.empty((P, nb), dtype=np.float64)
    Vr = np.empty((P, nb), dtype=np.float64)   # d_rho
    Vth = np.empty((P, nb), dtype=np.float64)  # d_theta

    col = 0
    for m in m_list:
        Rm = T[m]
        dRm = dT[m]
        if m == 0:
            V[:, col] = Rm
            Vr[:, col] = dRm
            Vth[:, col] = 0.0
            col += 1
        else:
            cm = np.cos(m * theta)
            sm = np.sin(m * theta)
            V[:, col] = Rm * cm
            Vr[:, col] = dRm * cm
            Vth[:, col] = -m * Rm * sm
            col += 1
            V[:, col] = Rm * sm
            Vr[:, col] = dRm * sm
            Vth[:, col] = +m * Rm * cm
            col += 1

    # Slice coefficients for domain
    C_mat = np.column_stack([v[:nb] if domain == "in" else v[nb:] for v in coeff_vecs])  # (nb, K)
    phi = V @ C_mat
    d_rho = Vr @ C_mat
    d_th = Vth @ C_mat

    inv_1mt2 = 1.0 / (1.0 - t * t)
    inv_2t = 1.0 / (2.0 * t)
    e_mth = np.exp(-1j * theta)
    dz_phi = e_mth[:, None] * (inv_1mt2[:, None] * d_rho - 1j * inv_2t[:, None] * d_th)
    return phi, dz_phi


def main():
    v4 = bolza_v4()
    geom = build_octagon_geometry(v4)
    m0 = geom["m"]
    Phi0 = geom["Phi"]
    w_verts = sorted([mobius_apply(Phi0[k], m0[k]) for k in range(8)], key=lambda w: np.angle(w))

    # 1. Solve Bolza lambda_1 and get the 3 eigenfunction coefficient vectors
    solver = OctagonMPSSolver(v4, M=86, n_seg_pts=48, n_int_rings=4, n_int_ang=28)
    lam1, sv1 = refine_eigenvalue_vfit(solver, eps=+1, lam_lo=3.8388, lam_hi=3.8390)
    _, vecs = solver.tension(lam1, eps=+1, n_sv=3, return_vecs=True)
    print(f"Bolza lambda_1 = {lam1:.15f}, SVs = {sv1[:4]}")

    # 2. Orthonormalize {phi_1, phi_2, phi_3} with respect to exact hyperbolic L^2(X, dA_0)!
    #    dA_0 = rho(z) dx dy = (4 / (1 - |z|^2)^2) dx dy
    def eval_L2_gram(z, dom):
        phi, _ = eval_phi_and_dz_phi(solver, lam1, +1, vecs, z, domain=dom)
        rho = 4.0 / (1.0 - np.abs(z)**2)**2
        return (phi[:, :, None] * phi[:, None, :]) * rho[:, None, None]

    G_phi = (integrate_over_star_octagon(lambda z: eval_L2_gram(z, "in"), m0, 44, 44)
             + integrate_over_star_octagon(lambda z: eval_L2_gram(z, "out"), w_verts, 44, 44))
    # Cholesky / symmetric orthogonalization: phi_orth = phi @ G_phi^{-1/2}
    evals_G, evecs_G = np.linalg.eigh(G_phi)
    L_orth = evecs_G @ np.diag(1.0 / np.sqrt(evals_G)) @ evecs_G.T
    vecs_orth = [sum(L_orth[a, b] * vecs[a] for a in range(3)) for b in range(3)]

    # Verify orthonormality AND check Rayleigh quotient int |grad phi|^2 dA == lam1 * I_3!
    # Note: |grad_hyp phi|^2 dA = 4 |d_z phi|^2 dx dy!
    # Check: ds^2 = rho |dz|^2 => g^{ab} d_a phi d_b phi * rho dx dy = (phi_x^2 + phi_y^2) dx dy = 4 |d_z phi|^2 dx dy!
    def eval_dirichlet_gram(z, dom):
        phi, dz = eval_phi_and_dz_phi(solver, lam1, +1, vecs_orth, z, domain=dom)
        rho = 4.0 / (1.0 - np.abs(z)**2)**2
        L2 = (phi[:, :, None] * phi[:, None, :]) * rho[:, None, None]
        E_dir = 4.0 * np.real(dz[:, :, None] * np.conj(dz[:, None, :]))
        return np.stack([L2, E_dir], axis=-1)

    res_check = (integrate_over_star_octagon(lambda z: eval_dirichlet_gram(z, "in"), m0, 44, 44)
                 + integrate_over_star_octagon(lambda z: eval_dirichlet_gram(z, "out"), w_verts, 44, 44))
    G_orth = res_check[:, :, 0]
    D_orth = res_check[:, :, 1]
    print(f"L^2 orthonormality error: ||G - I_3|| = {np.linalg.norm(G_orth - np.eye(3)):.3e}")
    print(f"Rayleigh quotient error:  ||D - lam1*I_3|| = {np.linalg.norm(D_orth - lam1 * np.eye(3)):.3e}")

    # 3. Construct ALL 6 real basis elements of Q(X)_R = H^0(X, K_X^2)_R!
    Omega0, hdata0, A_per0 = period_matrix_of_octagon(v4, N_deg=44)
    A_inv = np.linalg.inv(A_per0)

    # Basis of Q(X) over C: q_0 = omega_1^2, q_1 = omega_1 omega_2, q_2 = omega_2^2
    # Compute 3x3 Hermitian Gram matrix G_Q[a,b] = int q_a conj(q_b) / rho dx dy
    def eval_q_and_H1(z, dom):
        _, dz = eval_phi_and_dz_phi(solver, lam1, +1, vecs_orth, z, domain=dom)
        f = (eval_holo_in(hdata0, z) if dom == "in" else eval_holo_out(hdata0, z)) @ A_inv
        rho = 4.0 / (1.0 - np.abs(z)**2)**2
        q = np.column_stack([f[:, 0]**2, f[:, 0] * f[:, 1], f[:, 1]**2])  # (N, 3)
        # Gram of q: (N, 3, 3)
        gq = (q[:, :, None] * np.conj(q[:, None, :])) / rho[:, None, None]
        # Complex Hadamard tensor T[a, i, j] = -8 * int (conj(q_a) / rho) * (dz_i * dz_j) dx dy
        # Wait: for mu = conj(c * q_a) / rho = conj(c) * conj(q_a) / rho:
        #   H^(1)_{ij}[mu] = -8 Re(conj(c) * int (conj(q_a)/rho) * dz_i * dz_j dx dy)
        #                  = Re(conj(c) * T_complex[a, i, j])!
        dz_prod = dz[:, :, None] * dz[:, None, :]  # (N, 3, 3)
        T_c = -8.0 * (np.conj(q)[:, :, None, None] / rho[:, None, None, None]) * dz_prod[:, None, :, :]
        return gq, T_c

    gq_in = integrate_over_star_octagon(lambda z: eval_q_and_H1(z, "in")[0], m0, 44, 44)
    gq_out = integrate_over_star_octagon(lambda z: eval_q_and_H1(z, "out")[0], w_verts, 44, 44)
    G_Q = gq_in + gq_out

    Tc_in = integrate_over_star_octagon(lambda z: eval_q_and_H1(z, "in")[1], m0, 44, 44)
    Tc_out = integrate_over_star_octagon(lambda z: eval_q_and_H1(z, "out")[1], w_verts, 44, 44)
    T_complex = Tc_in + Tc_out  # shape (3, 3, 3)

    # Orthonormalize q_a in G_Q (AB Hermitian inner product!):
    # Let q_tilde = q @ U where U^H G_Q^T U = I_3? Careful: G_Q[a,b] = <q_a, q_b>,
    # so for q_tilde_k = sum_a U[a, k] q_a:
    #   <q_tilde_k, q_tilde_l> = sum_{a,b} U[a, k] conj(U[b, l]) G_Q[a, b] = (U^T G_Q conj(U))_{k, l}!
    # So U = conj(G_Q^{-1/2}) gives <q_tilde_k, q_tilde_l> = delta_{kl}!
    ev_Q, vec_Q = np.linalg.eigh(G_Q)
    U_Q = np.conj(vec_Q @ np.diag(1.0 / np.sqrt(ev_Q)) @ vec_Q.conj().T)
    # Verify:
    assert np.linalg.norm(U_Q.T @ G_Q @ np.conj(U_Q) - np.eye(3)) < 1e-13

    # Build the 6 real AB-orthonormal harmonic Beltrami differentials:
    #   mu_k = conj(q_tilde_k) / rho  and  mu_{k+3} = conj(i * q_tilde_k) / rho  (k=0,1,2)
    # For each of the 6, compute the 3x3 real symmetric matrix H^(1)[mu_r]!
    H1_6 = np.zeros((6, 3, 3), dtype=np.float64)
    for k in range(3):
        # q_tilde_k = sum_a U_Q[a, k] q_a => conj(q_tilde_k) = sum_a conj(U_Q[a, k]) conj(q_a)
        M_c = np.tensordot(np.conj(U_Q[:, k]), T_complex, axes=([0], [0]))  # (3, 3) complex
        H1_6[k] = np.real(M_c)
        # For i * q_tilde_k: conj(i * q_tilde_k) = -i * conj(q_tilde_k)
        H1_6[k + 3] = np.real(-1j * M_c)

    # Flatten each symmetric 3x3 matrix to a vector in R^6 (with Frobenius norm!) and take SVD!
    # Because H^(1)(v, w) = c_1 * [[0, v3, v2], [v3, 0, v1], [v2, v1, 0]] on Q_+ (dim 3)
    # and H^(1)(0, w) === 0 on Q_- (dim 3):
    # For a unit vector v in Q_+ (||v||_AB = 1), ||H^(1)(v)||_F = sqrt(2) * |c_1^AB| !!
    # Therefore the 6 singular values of the map R^6 -> Sym(3) (with Frobenius norm) MUST BE:
    #   { sqrt(2)*|c_1^AB|, sqrt(2)*|c_1^AB|, sqrt(2)*|c_1^AB|, 0, 0, 0 } !!
    H1_flat = H1_6.reshape(6, 9)  # Frobenius norm = Euclidean norm of 9-vector!
    sv_H1 = np.linalg.svd(H1_flat, compute_uv=False)
    print("\n=== EXACT HADAMARD INTEGRAL SINGULAR VALUES OF H^(1): T_Bolza T_2 -> Sym(E_{lambda_1}) ===")
    print(f"  All 6 Frobenius singular values: {sv_H1}")
    print(f"  Divided by sqrt(2) (= |c_1^AB|): {sv_H1 / np.sqrt(2.0)}")
    print(f"  Zero singular values (Q_- kernel, MUST be ~1e-15!): {sv_H1[3:]}")
    print(f"  ==> EXACT HADAMARD |c_1^AB| = {np.mean(sv_H1[:3]) / np.sqrt(2.0):.14f}  (spread = {np.ptp(sv_H1[:3])/np.sqrt(2):.2e})")
    print(f"  ==> EXACT HADAMARD |c_1^WM| = {np.mean(sv_H1[:3]) / 2.0:.14f}")

    # Also check eigenvalues of H^(1)(v) for one unit vector in the image!
    U_svd, S_svd, Vt_svd = np.linalg.svd(H1_flat, full_matrices=False)
    print("\n  Check trace of all 3 active H^(1) basis matrices (MUST be 0!):")
    for k in range(3):
        Mk = (S_svd[k] * Vt_svd[k]).reshape(3, 3)
        print(f"    k={k}: tr={np.trace(Mk):+.3e}, eigvals={np.round(np.linalg.eigvalsh(Mk), 10)}")


if __name__ == "__main__":
    main()
