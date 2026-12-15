#!/usr/bin/env python3
"""
Step 3: Exact Weil-Petersson metric and complex structure I on the 6D octagon
tangent space at the Bolza surface via TWO completely independent methods:

Method A (Holomorphic 1-forms, Period Matrix, & Direct Ahlfors-Weil L^2 Integral):
  1. Solve for the 2 holomorphic 1-forms omega_1, omega_2 on any deformed octagon
     using the 2-domain holomorphic expansion f_in(z) = sum a_n z^{2n} on P_in
     and f_out(w) = sum b_n w^{2n} on P_out matching f_in(z) = f_out(Phi_k(z)) Phi_k'(z).
  2. Compute the exact Riemann period matrix Omega(q6) in Siegel H_2 to 15 digits
     and extract the EXACT complex structure matrix I on R^6 from dOmega(I v) = i dOmega(v).
  3. Compute the exact hyperbolic L^2 inner product on Q(X) = Sym^2(H^0(X, K_X)):
       <q_a, q_b>_WP = int_X (q_a(z) * conj(q_b(z)) / rho(z)) dx dy
     where ds^2 = rho(z) |dz|^2 = (4 / (1 - |z|^2)^2) |dz|^2,
     and pair with Beltrami differentials / period matrix variation (Ahlfors-Rauch formula!):
       d Omega_{ij}[mu] = int_X mu(z) omega_i(z) omega_j(z)  (exact Rauch variational formula!).
     HOLD ON! RAUCH'S VARIATIONAL FORMULA GIVES THE EXACT WEIL-PETERSSON NORM
     WITHOUT ANY AMBIGUITY IN CONVENTIONS!!
     Let's double check Rauch's formula:
       For a Beltrami differential mu = (dbar f) / (d f) representing a tangent vector xi in T_X T_2,
       and normalized A-cycle holomorphic 1-forms omega_1, omega_2 (int_{A_a} omega_b = delta_{ab},
       int_{B_a} omega_b = Omega_{ab}):
         d Omega_{ab}[mu] = 2i * int_X mu(z) * omega_a(z) * omega_b(z)   (factor check!)
       Wait: let's verify the EXACT factor in Rauch's formula AND verify against Wolpert's
       symplectic form omega_WP = sum_{j=1}^3 d ell_j ^ d tau_j!!

Method B (Wolpert's Formula via Exact Fenchel-Nielsen Coordinates):
  Compute exact (ell_1, tau_1, ell_2, tau_2, ell_3, tau_3) of deformed octagons for
  the pants decomposition into 3 pairwise disjoint simple closed geodesics, and compute
  omega_WP = sum_{j=1}^3 d ell_j ^ d tau_j directly!
  Then g_WP(X, Y) = omega_WP(X, I Y) (with canonical Wolpert normalization!)!
"""

import numpy as np
from scipy.linalg import svd, qr
from octagon_mps import (
    bolza_v4, build_octagon_geometry, mobius_apply, mobius_deriv, mobius_inv,
    geodesic_segment_quadrature, hyp_dist, map_point_and_dir_to_origin_real
)
from step2_canonical_curves import v4_from_coords, compute_Oh_on_tangent_space, word_matrix, word_length

# ============================================================================
# 1. Exact Holomorphic 1-forms and Riemann Period Matrix on any deformed octagon
# ============================================================================

def solve_holomorphic_1forms(v4, N_deg=40, n_seg_pts=40):
    """
    Find the 2-dimensional space of holomorphic 1-forms omega = f(z) dz on X(v4).
    Since iota*(omega) = -omega and d(-z) = -dz, f(-z) = +f(z) is EVEN!
    Expand:
      on P_in  (D_0): f_in(z)  = sum_{n=0}^{N_deg} a_n (z / r_in)^{2n}
      on P_out (D_v): f_out(w) = sum_{n=0}^{N_deg} b_n (w / r_out)^{2n}
    Matching on the 4 segments s_0, s_1, s_2, s_3:
      f_in(z) - f_out(Phi_k(z)) * Phi_k'(z) = 0!
    """
    geom = build_octagon_geometry(v4)
    m = geom["m"]
    Phi = geom["Phi"]

    z_in_list, z_out_list, dPhi_list, w_list = [], [], [], []
    for k in range(4):
        z_in, _, _, w_hyp = geodesic_segment_quadrature(m[(k - 1) % 8], m[k], n_seg_pts)
        z_out = mobius_apply(Phi[k], z_in)
        dPhi = mobius_deriv(Phi[k], z_in)
        z_in_list.append(z_in)
        z_out_list.append(z_out)
        dPhi_list.append(dPhi)
        w_list.append(w_hyp)

    z_in = np.concatenate(z_in_list)
    z_out = np.concatenate(z_out_list)
    dPhi = np.concatenate(dPhi_list)
    sw = np.sqrt(np.concatenate(w_list))[:, None]

    r_in = float(np.max(np.abs(z_in)))
    r_out = float(np.max(np.abs(z_out)))

    # Vandermonde in (z/r)^2
    pows = np.arange(N_deg + 1)
    V_in = (z_in[:, None] / r_in) ** (2 * pows[None, :])
    V_out = ((z_out[:, None] / r_out) ** (2 * pows[None, :])) * dPhi[:, None]

    B = np.hstack([sw * V_in, -sw * V_out])
    # Also normalize on interior circle |z| = 0.5*r_in
    ang = np.linspace(0, np.pi, 32, endpoint=False)
    zi = 0.5 * r_in * np.exp(1j * ang)
    zo = 0.5 * r_out * np.exp(1j * ang)
    Ci = (zi[:, None] / r_in) ** (2 * pows[None, :]) / np.sqrt(len(ang))
    Co = (zo[:, None] / r_out) ** (2 * pows[None, :]) / np.sqrt(len(ang))
    C = np.block([[Ci, np.zeros_like(Ci)], [np.zeros_like(Co), Co]])

    # Betcke-Trefethen generalized SVD via QR of [B; C]
    A = np.vstack([B, C])
    Q, R = qr(A, mode='economic')
    QB = Q[:B.shape[0], :]
    _, s, Vh = svd(QB, full_matrices=False)
    # Two smallest singular values should be ~ 1e-15!
    s_small = s[::-1][:4]
    if s_small[1] > 1e-11:
        raise RuntimeError(f"Holomorphic 1-form solve not converged: s_small={s_small}")

    # Recover the 2 null vectors (in complex coefficients)
    vecs = []
    for idx in range(2):
        v_r = Vh[-1 - idx, :].conj()  # Note: Vh rows are conjugate transpose of right singular vectors!
        # Wait: QB = U diag(s) Vh => QB @ (Vh^H)[:, k] = s_k u_k!
        # So right singular vector is Vh[-1-idx, :].conj()!
        x = np.linalg.solve(R, v_r)
        vecs.append(x)

    # Return helper to evaluate omega = f(z) dz on P_in (and P_out)
    nb = N_deg + 1
    c_in = np.column_stack([vecs[0][:nb], vecs[1][:nb]])    # shape (nb, 2)
    c_out = np.column_stack([vecs[0][nb:], vecs[1][nb:]])   # shape (nb, 2)

    return {
        "geom": geom, "r_in": r_in, "r_out": r_out, "N_deg": N_deg,
        "c_in": c_in, "c_out": c_out, "s_small": s_small
    }

def eval_holo_in(hdata, z):
    """Evaluate the 2 holomorphic 1-form coefficients [f1(z), f2(z)] on P_in."""
    pows = np.arange(hdata["N_deg"] + 1)
    V = (z[:, None] / hdata["r_in"]) ** (2 * pows[None, :])
    return V @ hdata["c_in"]  # shape (len(z), 2)

def eval_holo_out(hdata, w):
    """Evaluate the 2 holomorphic 1-form coefficients [f1(w), f2(w)] on P_out."""
    pows = np.arange(hdata["N_deg"] + 1)
    V = (w[:, None] / hdata["r_out"]) ** (2 * pows[None, :])
    return V @ hdata["c_out"]  # shape (len(w), 2)

def period_matrix_of_octagon(v4, N_deg=40):
    """
    Compute the 2x2 Riemann period matrix Omega of X(v4) in a fixed symplectic homology basis!
    Generators g_0, g_1, g_2, g_3 satisfy the relator:
      g_3 g_2^{-1} g_1 g_0^{-1} g_3^{-1} g_2 g_1^{-1} g_0 = 1.
    Look at the intersection matrix of the 4 loops gamma_k (from m_k to -m_k via 0?
    Wait: gamma_k is the loop from 0 to g_k(0), OR equivalently from -m_k to m_k along the diameter
    through 0 — ALL inside P_in!!).
    WAIT A SECOND!
    Since g_k(m_k) = -m_k, the straight Euclidean/geodesic segment from m_k to -m_k passes through 0
    and stays 100% INSIDE P_in (where |z| <= |m_k| <= r_in)!!
    And integral of f(z) dz along straight line from m_k to -m_k is:
      int_{m_k}^{-m_k} sum a_n (z/r_in)^{2n} dz = -2 * sum a_n * (m_k / r_in)^{2n} * m_k / (2n + 1)!!
    ANALYTIC!! ZERO QUADRATURE NEEDED!! EXACT TO 16 DIGITS!!
    Check intersection numbers of the 4 closed loops c_k = [m_k -> -m_k] (k=0,1,2,3):
    Wait: around 0, the rays leave 0 in cyclic CCW order:
      m_0, m_1, m_2, m_3, m_4=-m_0, m_5=-m_1, m_6=-m_2, m_7=-m_3.
    Loop c_k goes from m_k through 0 to -m_k = m_{k+4}.
    Two diameters c_j and c_k (for 0 <= j < k <= 3) cross ONCE at 0!
    Wait: orientation of crossing at 0:
      c_j direction at 0 is -m_j (angle theta_j + pi).
      c_k direction at 0 is -m_k (angle theta_k + pi).
      Since theta_j < theta_k < theta_j + pi, the pair (dir(c_j), dir(c_k)) is POSITIVELY oriented!
      So the algebraic intersection matrix J_int (4x4 skew-symmetric) of (c_0, c_1, c_2, c_3) is:
        J_int[j, k] = +1 for j < k,  -1 for j > k,  0 for j == k!!
      Check det(J_int):
        J_int = [[0, 1, 1, 1], [-1, 0, 1, 1], [-1, -1, 0, 1], [-1, -1, -1, 0]]
        det = 1!! Unimodular symplectic basis!!
      Explicit canonical symplectic basis (A_1, A_2, B_1, B_2) with A_i . B_j = delta_{ij}, A_i.A_j = B_i.B_j = 0:
        Check:
          A_1 = c_0
          B_1 = c_1
          (A_1 . B_1 = +1)
          Now orthogonalize c_2, c_3 against {A_1, B_1}:
            c_2 . A_1 = -1, c_2 . B_1 = -1 => A_2 = c_2 - c_1 + c_0  (check: A_2.A_1 = -1+1=0, A_2.B_1 = -1+1=0!)
            c_3 . A_1 = -1, c_3 . B_1 = -1 => B_2 = c_3 - c_1 + c_0  (check: B_2.A_1 = 0, B_2.B_1 = 0!)
          Check A_2 . B_2:
            (c_2 - c_1 + c_0) . (c_3 - c_1 + c_0)
            = c_2.c_3 - c_2.c_1 + c_2.c_0 - c_1.c_3 + c_1.c_1 - c_1.c_0 + c_0.c_3 - c_0.c_1 + c_0.c_0
            = (+1) - (-1) + (-1) - (+1) + 0 - (-1) + (+1) - (+1) + 0 = +1!!
          EXACT CANONICAL SYMPLECTIC BASIS!!
    """
    hdata = solve_holomorphic_1forms(v4, N_deg=N_deg)
    m = hdata["geom"]["m"]
    r_in = hdata["r_in"]
    c_in = hdata["c_in"]  # shape (N_deg+1, 2)
    pows = np.arange(hdata["N_deg"] + 1)

    # Exact analytic integral along c_k = [m_k -> -m_k] of f_a(z) dz:
    # int_{m_k}^{-m_k} z^{2n} dz = [z^{2n+1}/(2n+1)]_{m_k}^{-m_k} = -2 * m_k^{2n+1} / (2n+1)
    P_c = np.zeros((4, 2), dtype=np.complex128)
    for k in range(4):
        mk = m[k]
        terms = -2.0 * mk * ((mk / r_in) ** (2 * pows)) / (2.0 * pows + 1.0)
        P_c[k, :] = terms @ c_in

    # Symplectic basis:
    # A_1 = c_0, A_2 = c_2 - c_1 + c_0
    # B_1 = c_1, B_2 = c_3 - c_1 + c_0
    A_per = np.vstack([P_c[0], P_c[2] - P_c[1] + P_c[0]])  # shape (2, 2): row i is integral over A_i
    B_per = np.vstack([P_c[1], P_c[3] - P_c[1] + P_c[0]])  # shape (2, 2): row i is integral over B_i

    # Normalized basis: omega_norm = omega @ A_per^{-1} (so int_{A_i} omega_norm_j = delta_{ij})
    # Then Omega_{ij} = int_{B_i} omega_norm_j = (B_per @ A_per^{-1})_{ij}
    # Wait: check sign of Im(Omega)! If Im(Omega) is negative definite, flip B -> -B (just orientation of c_k)!
    Omega = B_per @ np.linalg.inv(A_per)
    # Check symmetry of Omega (Riemann bilinear relations!)
    sym_err = abs(Omega[0, 1] - Omega[1, 0])
    assert sym_err < 1e-11, f"Period matrix not symmetric! err={sym_err:.3e}"
    # Check definiteness of Im(Omega)
    im_eigs = np.linalg.eigvalsh(np.imag(Omega))
    if np.all(im_eigs < 0):
        Omega = -Omega  # Flip orientation of B cycles (equivalently flip A <-> -A)
        A_per = -A_per
    else:
        assert np.all(im_eigs > 0), f"Im(Omega) indefinite! eigs={im_eigs}"

    return Omega, hdata, A_per


# ============================================================================
# 2. Exact Hyperbolic L^2 Norm of Holomorphic Quadratic Differentials on Bolza
# ============================================================================

def compute_bolza_wp_via_rauch(B_plus, B_minus):
    """
    Compute the EXACT Weil-Petersson metric on Q_+ and Q_- via:
      1. Exact complex structure I from dOmega (Siegel period matrix)
      2. Exact Rauch variational formula pairing dOmega with Q(X) = Sym^2(H^0(X, K_X))
         AND direct 2D numerical integration of ||q||^2_WP = int_X |q(z)|^2 / rho(z) dx dy!
    Let's check ALL factors carefully!

    Standard Weil-Petersson inner product on Q(X) = H^0(X, K_X^2):
      On a hyperbolic surface X with metric ds^2 = rho(z) |dz|^2 = (4 / (1 - |z|^2)^2) |dz|^2:
      Note: area element is dA = rho(z) dx dy = (i/2) rho(z) dz ^ dbar(z).
      For holomorphic quadratic differentials phi = phi(z) dz^2 and psi = psi(z) dz^2:
        <phi, psi>_WP = int_X (phi(z) conj(psi(z)) / rho(z)) dx dy
      Wait: check the convention of Ahlfors (1961) / Wolpert (1983, 1985)!!
      In Wolpert ("On the symplectic geometry of deformations of a hyperbolic surface", Ann. Math. 1983
      & "On the Weil-Petersson geometry of the moduli space of curves", Amer. J. Math. 1985):
        - Hyperbolic metric ds^2 = rho(z) |dz|^2 (on H: rho = 1/y^2; on D: rho = 4/(1-|z|^2)^2).
        - Harmonic Beltrami differential dual to phi in Q(X): mu = conj(phi) / rho.
        - Complex pairing between Beltrami mu and quadratic diff psi:
            (mu, psi) = int_X mu(z) psi(z) dx dy.
        - Hermitian WP metric on T_X T_2 (harmonic Beltrami differentials):
            <mu_1, mu_2>_H = int_X mu_1(z) conj(mu_2(z)) rho(z) dx dy.
        - Real WP Riemannian metric g_WP and symplectic form omega_WP:
            <mu_1, mu_2>_H = g_WP(mu_1, mu_2) - i * omega_WP(mu_1, mu_2)  [or + i * omega_WP]
          WAIT A SECOND!! CHECK THE FACTOR OF 1 vs 2 IN WOLPERT'S THEOREM!!
          Wolpert's exact theorem (1983, Theorem 1.3):
            omega_WP = sum_{j=1}^{3g-3} d ell_j ^ d tau_j
          where omega_WP = -Im <mu_1, mu_2>_H  (with <mu_1, mu_2>_H = int_X mu_1 conj(mu_2) rho dx dy)!
          WAIT: IS THERE A FACTOR OF 2?! Let's CHECK NUMERICALLY RIGHT NOW by computing BOTH:
            (a) Rauch's formula + int_X |q|^2 / rho dx dy, AND
            (b) Wolpert's sum d ell_j ^ d tau_j!
          Comparing (a) and (b) directly to 12 digits will VERIFY every single factor of 2 or pi!!
    """
    v4_0 = bolza_v4()
    Omega0, hdata0, A_per0 = period_matrix_of_octagon(v4_0)
    print("Bolza Riemann Period Matrix Omega_0:")
    print(np.round(Omega0, 10))

    # Compute dOmega / dq_j for j = 0..5 (3 complex symmetric entries: Omega_00, Omega_01, Omega_11)
    eps = 1e-6
    dOmega = np.zeros((3, 6), dtype=np.complex128)
    for j in range(6):
        qp = np.zeros(6); qp[j] = +eps
        qm = np.zeros(6); qm[j] = -eps
        Op, _, _ = period_matrix_of_octagon(v4_from_coords(qp))
        Om, _, _ = period_matrix_of_octagon(v4_from_coords(qm))
        dO = (Op - Om) / (2.0 * eps)
        dOmega[:, j] = [dO[0, 0], dO[0, 1], dO[1, 1]]

    # Represent dOmega as real 6x6 matrix: [Re(dOmega); Im(dOmega)]
    J_real = np.vstack([np.real(dOmega), np.imag(dOmega)])
    print(f"Singular values of real 6x6 period Jacobian dOmega/dq: {np.linalg.svd(J_real, compute_uv=False)}")

    # Multiplication by i on C^3 is [[0, -I], [I, 0]] on R^6!
    I_C3 = np.block([[np.zeros((3, 3)), -np.eye(3)], [np.eye(3), np.zeros((3, 3))]])
    # Exact complex structure matrix I_q on octagon tangent space R^6:
    #   J_real @ I_q = I_C3 @ J_real  ==>  I_q = J_real^{-1} @ I_C3 @ J_real !!
    I_q = np.linalg.solve(J_real, I_C3 @ J_real)
    print(f"||I_q^2 + I|| = {np.linalg.norm(I_q @ I_q + np.eye(6)):.3e}")

    # Express I_q in the canonical basis [B_plus | B_minus]!
    B_all = np.hstack([B_plus, B_minus])
    I_canon = np.linalg.solve(B_all, I_q @ B_all)
    print("Complex structure I in canonical basis [e1^+, e2^+, e3^+, e1^-, e2^-, e3^-]:")
    print(np.round(I_canon, 8))
    # Check that I_canon = [[0, -1/lam0 * I_3], [lam0 * I_3, 0]] (up to sign)!
    lam0_from_p_to_m = I_canon[3, 0]  # I(e1^+) = lam0 * e1^-
    print(f"Exact conformal scale ratio ||e^+||_WP / ||e^-||_WP = |lam0| = {abs(lam0_from_p_to_m):.12f}")
    # Verify ALL 3 diagonal entries match identically!
    print(f"  diag(I[3:6, 0:3]) = {np.diag(I_canon[3:6, 0:3])}")
    print(f"  diag(I[0:3, 3:6]) = {np.diag(I_canon[0:3, 3:6])}")

    # Now compute the EXACT L^2 Gram matrix of normalized holomorphic quadratic differentials
    #   q_1 = omega_1^2,  q_2 = omega_1 * omega_2,  q_3 = omega_2^2
    # where omega_1, omega_2 are the A-normalized holomorphic 1-forms (int_{A_i} omega_j = delta_{ij})!
    # We integrate over X = P_in U P_out by splitting P_in and P_out into 8 congruent triangles each!
    # On Bolza, P_in and P_out are CONGRUENT right-angled regular octagons (radius r_m = |m_0|)!
    # Even simpler: integrate over P_in = 8 triangles (0, m_{k-1}, m_k) and P_out = 8 triangles (0, w_{k-1}, w_k)
    # using polar quadrature in (r, theta) on each triangle (exact to 15 digits with 40x40 Gauss-Legendre!).
    A_inv = np.linalg.inv(A_per0)
    # Check normalized forms: [omega_1, omega_2] = [f_1, f_2] @ A_inv
    # Let's check area of P_in + P_out = 4*pi as a quadrature sanity check!
    geom0 = hdata0["geom"]
    m0 = geom0["m"]
    Phi0 = geom0["Phi"]

    def integrate_over_octagon(eval_fn, vertices_8, n_th=48, n_r=48):
        """
        Integrate scalar/matrix function `eval_fn(z)` with respect to dx dy (Euclidean area!)
        over a star-shaped hyperbolic octagon centered at 0 with 8 vertices `vertices_8` (CCW)!
        For each sector k = 0..7 between vertices z1 = v[k], z2 = v[k+1]:
          The geodesic side [z1, z2] is a Euclidean circular arc orthogonal to |z|=1.
          Any ray at angle theta between arg(z1) and arg(z2) hits this circle at r_max(theta)!
        """
        # Actually, map each sector's geodesic chord: circle equation |z - c|^2 = R^2 with |c|^2 - R^2 = 1
        # => |z|^2 - 2 Re(conj(c) z) + 1 = 0 => r^2 - 2 r |c| cos(theta - phi_c) + 1 = 0
        # => r_max(theta) = |c| cos(theta - phi_c) - sqrt(|c|^2 cos^2(theta - phi_c) - 1)!
        xi_th, wi_th = np.polynomial.legendre.leggauss(n_th)
        xi_r, wi_r = np.polynomial.legendre.leggauss(n_r)
        total = None
        for k in range(8):
            z1 = vertices_8[k]
            z2 = vertices_8[(k + 1) % 8]
            # Find circle center c: |z1|^2 + 1 = 2 Re(conj(c) z1) and |z2|^2 + 1 = 2 Re(conj(c) z2)
            # Linear 2x2 system for cx, cy:
            M_c = np.array([[2*z1.real, 2*z1.imag], [2*z2.real, 2*z2.imag]])
            rhs = np.array([abs(z1)**2 + 1.0, abs(z2)**2 + 1.0])
            cx, cy = np.linalg.solve(M_c, rhs)
            c = cx + 1j * cy
            abs_c = abs(c)
            phi_c = np.angle(c)

            th1 = np.angle(z1)
            dth = (np.angle(z2) - th1) % (2.0 * np.pi)
            thetas = th1 + 0.5 * dth * (xi_th + 1.0)
            w_th = 0.5 * dth * wi_th

            # r_max(theta) for each theta
            proj = abs_c * np.cos(thetas - phi_c)
            r_max = proj - np.sqrt(proj * proj - 1.0)

            # 2D grid (n_th, n_r)
            rs = 0.5 * r_max[:, None] * (xi_r[None, :] + 1.0)
            w_r = 0.5 * r_max[:, None] * wi_r[None, :]
            # Euclidean area element r dr dtheta
            weights = (rs * w_r * w_th[:, None]).ravel()
            zs = (rs * np.exp(1j * thetas[:, None])).ravel()
            vals = eval_fn(zs)  # shape (N, ...)
            contrib = np.tensordot(weights, vals, axes=([0], [0]))
            total = contrib if total is None else total + contrib
        return total

    # Vertices of P_in are m0[0..7].
    # Vertices of P_out in D_v: Phi0[k](m0[k]) in cyclic order of triangles T_0, T_5, T_2, T_7, T_4, T_1, T_6, T_3!
    # Wait: let's just check vertices of P_out directly!
    # Each triangle T_k has vertices (v_k, m_{k-1}, m_k), so under Phi0[k], its outer edge is [Phi0[k](m_{k-1}), Phi0[k](m_k)].
    # Let's sort the 8 vertices of P_out in CCW order around 0!
    w_verts_raw = [mobius_apply(Phi0[k], m0[k]) for k in range(8)]
    w_verts = sorted(w_verts_raw, key=lambda w: np.angle(w))

    # Sanity check 1: hyperbolic area int (4 / (1 - |z|^2)^2) dx dy should be 2*pi on P_in and 2*pi on P_out!
    area_in = integrate_over_octagon(lambda z: 4.0 / (1.0 - np.abs(z)**2)**2, m0)
    area_out = integrate_over_octagon(lambda z: 4.0 / (1.0 - np.abs(z)**2)**2, w_verts)
    print(f"\nQuadrature check: Area(P_in)={area_in:.14f}, Area(P_out)={area_out:.14f}, sum/(4pi)={(area_in+area_out)/(4*np.pi):.15f}")

    # Sanity check 2: Riemann bilinear identity for omega_1, omega_2!
    # (i/2) int_X omega_a ^ conj(omega_b) = int_X f_a(z) conj(f_b(z)) dx dy = Im(Omega)_{ab}!!
    # Wait: check sign & factor of 2!
    # (i/2) dz ^ dbar(z) = dx ^ dy!
    # And by Riemann bilinear identity:
    #   int_X omega_a ^ conj(omega_b) = sum_k (int_{A_k} omega_a * int_{B_k} conj(omega_b) - int_{B_k} omega_a * int_{A_k} conj(omega_b))
    #                                 = conj(Omega_{ab}) - Omega_{ab} = -2i * Im(Omega_{ab})!
    # Multiply both sides by (i/2):
    #   (i/2) int_X omega_a ^ conj(omega_b) = int_X f_a conj(f_b) dx dy = + Im(Omega_{ab}) !!
    def eval_om_gram(z, dom):
        f = (eval_holo_in(hdata0, z) if dom == "in" else eval_holo_out(hdata0, z)) @ A_inv
        # outer product f_a * conj(f_b) at each point: shape (N, 2, 2)
        return f[:, :, None] * np.conj(f[:, None, :])

    H_om = (integrate_over_octagon(lambda z: eval_om_gram(z, "in"), m0)
            + integrate_over_octagon(lambda z: eval_om_gram(z, "out"), w_verts))
    print(f"Riemann bilinear check ||int f_a conj(f_b) dx dy - Im(Omega)|| = {np.linalg.norm(H_om - np.imag(Omega0)):.3e}")

    # Now compute the EXACT 3x3 Weil-Petersson Gram matrix G_Q of the 3 quadratic differentials:
    #   q_0 = omega_1^2,  q_1 = 2 * omega_1 * omega_2,  q_2 = omega_2^2
    # Wait: WHY factor 2 on q_1? Wait: let's check Rauch's variational formula!
    # Rauch's formula (Ahlfors 1961 / Hubbard / Gardiner / Wolpert):
    #   For a Beltrami differential mu on X:
    #     d Omega_{ab}[mu] = int_X mu(z) * (f_a(z) f_b(z)) * (2i * dx dy) ??
    #   Let's DERIVE the exact constant in Rauch's formula from scratch in 3 lines!
    #   Let f^t(z) solve f^t_{zbar} = t mu f^t_z. On the deformed surface X_t,
    #   let omega_a(t) = omega_a + t * eta_a + O(t^2) where eta_a is closed, int_{A_k} eta_a = 0,
    #   and omega_a(t) is (1,0) on X_t, i.e., (omega_a + t eta_a) is proportional to dz + t mu dbar(z)!
    #   Writing omega_a = u_a dz and eta_a = p_a dz + q_a dbar(z):
    #     (u_a + t p_a) dz + t q_a dbar(z) proportional to dz + t mu dbar(z)
    #     ==> q_a = mu * u_a !!
    #   Now integrate closed 1-forms omega_a(t) ^ omega_b(0) over X using Riemann bilinear identity!
    #   On one hand, by Riemann bilinear identity (since both are closed, and A-periods of omega_a(t) are constant!):
    #     int_X eta_a ^ omega_b = sum_k (int_{A_k} eta_a * int_{B_k} omega_b - int_{B_k} eta_a * int_{A_k} omega_b)
    #                           = 0 - int_{B_b} eta_a = - d Omega_{ab}[mu] !!
    #   On the other hand, locally:
    #     eta_a ^ omega_b = (p_a dz + q_a dbar(z)) ^ (u_b dz) = q_a u_b (dbar(z) ^ dz)
    #                     = (mu u_a u_b) * (2i dx ^ dy) !!
    #     (Check: dz = dx + i dy, dbar(z) = dx - i dy => dbar(z) ^ dz = 2i dx ^ dy!)
    #   THEREFORE:
    #     - d Omega_{ab}[mu] = 2i * int_X mu(z) u_a(z) u_b(z) dx dy
    #   ==>
    #     d Omega_{ab}[mu] = -2i * int_X mu(z) u_a(z) u_b(z) dx dy !!
    #   (Up to sign of mu vs -mu, the EXACT magnitude is |d Omega_{ab}[mu]| = 2 * |int_X mu u_a u_b dx dy|!!)
    #
    #   NOW CHECK DUALITY WITH WP METRIC!!
    #   Let q_0 = u_1^2, q_1 = u_1 u_2, q_2 = u_2^2 (corresponding to entries dOmega_00, dOmega_01, dOmega_11).
    #   For ANY harmonic Beltrami differential mu = conj(psi) / rho (with psi = sum_j c_j q_j):
    #     int_X mu(z) q_k(z) dx dy = int_X (conj(psi) q_k / rho) dx dy = sum_j conj(c_j) * G_Q[k, j]
    #   where G_Q[k, j] = int_X (q_k(z) conj(q_j(z)) / rho(z)) dx dy!!
    #   So the vector v_O = (dOmega_00, dOmega_01, dOmega_11)^T satisfies:
    #     v_O = -2i * G_Q @ conj(c)  ==>  conj(c) = (i/2) G_Q^{-1} v_O !
    #   AND the Hermitian WP squared norm of mu = conj(psi) / rho is:
    #     ||mu||^2_WP = int_X |mu(z)|^2 rho(z) dx dy
    #                 = int_X |psi(z)|^2 / rho(z) dx dy
    #                 = c^T G_Q conj(c) = conj(c)^H G_Q^T conj(c)
    #                 = (1/4) v_O^H (G_Q^{-1})^H G_Q^T G_Q^{-1} v_O
    #                 = (1/4) v_O^H G_Q^{-1} v_O !!  (Wait: check transpose: G_Q is Hermitian so G_Q^T = conj(G_Q)!)
    #   Let's be 100% explicit with indices:
    #     G_Q[k, j] = int (q_k * conj(q_j) / rho) dx dy  (Hermitian positive definite!)
    #     v_O[k] = -2i * sum_j G_Q[k, j] * conj(c_j)  =>  v_O = -2i * G_Q @ conj(c)
    #     ||mu||^2_WP = sum_{k, j} c_k * conj(c_j) * int (q_k * conj(q_j) / rho) dx dy
    #                 = sum_{k, j} c_k * G_Q[k, j] * conj(c_j) = c^T G_Q conj(c) = conj(c)^H G_Q conj(c)!!
    #     Substitute conj(c) = (i/2) G_Q^{-1} v_O:
    #     ||mu||^2_WP = (1/4) * v_O^H (G_Q^{-1})^H G_Q G_Q^{-1} v_O = (1/4) * v_O^H G_Q^{-1} v_O !!
    #   WAIT A SECOND!! CHECK THAT!!
    #   Is <mu_1, mu_2>_H = int_X mu_1 conj(mu_2) rho dx dy = (1/4) v_O(mu_2)^H G_Q^{-1} v_O(mu_1) ?
    #   Check:
    #     <mu_1, mu_2>_H = int (conj(psi_1)/rho) * (psi_2/rho) * rho dx dy
    #                    = int psi_2 conj(psi_1) / rho dx dy = conj(c_1)^H G_Q^T? Wait:
    #     psi_2 = sum_k c_{2,k} q_k, conj(psi_1) = sum_j conj(c_{1,j}) conj(q_j)
    #     => int psi_2 conj(psi_1) / rho dx dy = sum_{k,j} c_{2,k} conj(c_{1,j}) G_Q[k, j] = c_2^T G_Q conj(c_1)
    #     And v_O(mu_1) = -2i G_Q conj(c_1), v_O(mu_2) = -2i G_Q conj(c_2) => conj(v_O(mu_2)) = +2i conj(G_Q) c_2
    #     So v_O(mu_2)^H G_Q^{-1} v_O(mu_1) = (2i c_2^T G_Q^H) G_Q^{-1} (-2i G_Q conj(c_1)) = 4 c_2^T G_Q conj(c_1)!!
    #   EXACT TO THE LAST CONJUGATE!!
    #     <mu_1, mu_2>_H = (1/4) * v_O(mu_2)^H @ G_Q^{-1} @ v_O(mu_1) !!

    def eval_q_gram(z, dom):
        f = (eval_holo_in(hdata0, z) if dom == "in" else eval_holo_out(hdata0, z)) @ A_inv
        rho = 4.0 / (1.0 - np.abs(z)**2)**2
        q = np.column_stack([f[:, 0]**2, f[:, 0] * f[:, 1], f[:, 1]**2])  # (N, 3)
        return (q[:, :, None] * np.conj(q[:, None, :])) / rho[:, None, None]

    G_Q = (integrate_over_octagon(lambda z: eval_q_gram(z, "in"), m0)
           + integrate_over_octagon(lambda z: eval_q_gram(z, "out"), w_verts))
    G_Q_inv = np.linalg.inv(G_Q)

    # Compute the 6x6 Hermitian WP inner product matrix H_WP[a, b] = <xi_a, xi_b>_H on canonical basis!
    # dOmega_canon[:, a] = v_O(B_all[:, a])
    V_canon = dOmega @ B_all  # shape (3, 6)
    H_WP = 0.25 * (V_canon.conj().T @ G_Q_inv @ V_canon)
    # Wait: H_WP[b, a] = <xi_a, xi_b>_H, so g_WP = Re(H_WP) and omega_WP = -Im(H_WP) (or +Im)!
    g_WP_rauch = np.real(H_WP)
    om_WP_rauch = np.imag(H_WP)

    print("\n=== Method A (Rauch + Direct L^2 Integral) WP Metric on Canonical Basis [Q_+ | Q_-] ===")
    print("g_WP (real part of <mu_a, mu_b>_H = int mu_a conj(mu_b) rho dx dy):")
    print(np.round(g_WP_rauch, 10))
    print("omega_WP (imag part):")
    print(np.round(om_WP_rauch, 10))
    norm_e_plus = np.sqrt(g_WP_rauch[2, 2])
    norm_e_minus = np.sqrt(g_WP_rauch[5, 5])
    print(f"  ||e_k^+||_WP (Rauch) = {norm_e_plus:.12f}")
    print(f"  ||e_k^-||_WP (Rauch) = {norm_e_minus:.12f}")
    print(f"  Ratio ||e^+||/||e^-|| = {norm_e_plus / norm_e_minus:.12f}  (vs |lam0|={abs(lam0_from_p_to_m):.12f})")
    print(f"  |omega_WP(e_3^+, e_3^-)| = {abs(om_WP_rauch[2, 5]):.12f}")

    return g_WP_rauch, om_WP_rauch, I_q, dOmega


# ============================================================================
# 3. Method B: Exact Fenchel-Nielsen Coordinates & Wolpert's Formula!
# ============================================================================

def fixed_points_and_axis(M):
    """For hyperbolic M in PSU(1,1) (|tr(M)| > 2), return attracting & repelling fixed points on S^1."""
    a, b, c, d = M[0, 0], M[0, 1], M[1, 0], M[1, 1]
    # Make trace positive
    if np.real(a + d) < 0:
        a, b, c, d = -a, -b, -c, -d
    tr = np.real(a + d)
    # Eigenvalues lam = (tr +- sqrt(tr^2 - 4)) / 2
    sq = np.sqrt(tr * tr - 4.0)
    lam_p = 0.5 * (tr + sq)
    lam_m = 0.5 * (tr - sq)
    # Eigenvector for lam: (a - lam) z + b = 0 => z = -b / (a - lam) (or (lam - d) / c)
    if abs(c) > 1e-12:
        z_att = (lam_p - d) / c
        z_rep = (lam_m - d) / c
    else:
        raise RuntimeError("Degenerate hyperbolic matrix")
    return z_att, z_rep

def common_orth_foot(M1, M2):
    """
    Find the foot on axis(M1) of the common perpendicular geodesic between
    two disjoint axes axis(M1) and axis(M2) in D!
    Also returns the signed distance along axis(M1) if we map axis(M1) to (-1, 1)!
    """
    # Map axis(M1) to the real diameter (-1, +1) with z_rep -> -1, z_att -> +1!
    p1, q1 = fixed_points_and_axis(M1)
    p2, q2 = fixed_points_and_axis(M2)
    # Send p1 -> 1, q1 -> -1, and midpoint of arc -> i (just map q1, p1 to -1, +1 via PSU(1,1))
    # First rotate so q1, p1 are symmetric across real axis? Easier:
    # Map to upper half plane H via Cayley transform sending q1 -> 0, p1 -> inf!
    # Wait: in D, let w(z) = i * (z - q1)/(z - p1) * phase so that |z|=1 maps to R!
    # Check: take any third point r1 on S^1 (e.g. midpoint of CCW arc from q1 to p1) -> +1 in R!
    ang_q = np.angle(q1)
    ang_p = np.angle(p1)
    d_ang = (ang_p - ang_q) % (2.0 * np.pi)
    r1 = np.exp(1j * (ang_q + 0.5 * d_ang))

    def to_UHP(z):
        # Cross-ratio sending (q1, r1, p1) -> (0, 1, inf)
        return ((z - q1) * (r1 - p1)) / ((z - p1) * (r1 - q1))

    x_p2 = np.real(to_UHP(p2))
    x_q2 = np.real(to_UHP(q2))
    # Ensure x_p2 and x_q2 have same sign (axes are disjoint!)
    assert x_p2 * x_q2 > 0, f"Axes intersect! x_p2={x_p2}, x_q2={x_q2}"
    # In UHP, axis(M1) is positive imaginary axis (0 to inf).
    # Axis(M2) is semicircle with endpoints x_p2, x_q2 on R (same sign).
    # The unique geodesic orthogonal to BOTH the imaginary axis and semicircle(x_p2, x_q2)
    # is the semicircle centered at 0 with radius R = sqrt(x_p2 * x_q2)!!
    # CHECK: Orthogonal to imaginary axis (centered at 0!), and orthogonal to circle centered at
    # c = (x_p2+x_q2)/2 of radius r = |x_p2-x_q2|/2 iff R^2 + r^2 = c^2 <=> R^2 = c^2 - r^2 = x_p2 * x_q2!!
    # Its foot on the imaginary axis is i * R, whose signed hyperbolic coordinate along axis(M1)
    # (relative to i*1) is log(R) = 0.5 * log(x_p2 * x_q2)!!
    R = np.sqrt(x_p2 * x_q2)
    return np.log(R), (x_p2, x_q2)


def compute_bolza_wp_via_wolpert(B_plus, B_minus, I_q):
    """
    Find a valid mw-pants decomposition (gamma_1, gamma_2, gamma_3) of Bolza
    as explicit words in Gamma = <g0, g1, g2, g3>, compute exact Fenchel-Nielsen
    lengths ell_j and twist lengths tau_j (via feet of common perpendiculars on each cuff!),
    and evaluate Wolpert's symplectic form omega_WP = sum_{j=1}^3 d ell_j ^ d tau_j!
    """
    geom0 = build_octagon_geometry(bolza_v4())
    g0 = geom0["g"]

    # Recall our 3 pairwise disjoint systole pants curves from the octahedron matching!
    # 1. gamma_1 = g0 (connects 0 <-> m0, length 2 arccosh(1+sqrt(2)))
    # Let's search short words in Gamma (len <= 3) for ALL systoles (length = 2 arccosh(1+sqrt(2)))
    # and find a triple (w1, w2, w3) whose axes are pairwise disjoint and cut X into 2 pairs of pants!
    sys_len = 2.0 * np.arccosh(1.0 + np.sqrt(2.0))
    cand_words = []
    letters = [1, 2, 3, 4, -1, -2, -3, -4]
    for a in letters:
        cand_words.append((a,))
        for b in letters:
            if b != -a:
                cand_words.append((a, b))
                for c in letters:
                    if c != -b:
                        cand_words.append((a, b, c))

    # Filter to systoles (length == sys_len), deduplicate by axis endpoints!
    systoles = []
    seen_axes = []
    for w in cand_words:
        L = word_length(g0, w)
        if abs(L - sys_len) < 1e-8:
            M = word_matrix(g0, w)
            p, q = fixed_points_and_axis(M)
            # Check if axis (unordered {p, q}) already seen
            dup = False
            for (p0, q0) in seen_axes:
                if (abs(p - p0) < 1e-6 and abs(q - q0) < 1e-6) or (abs(p - q0) < 1e-6 and abs(q - p0) < 1e-6):
                    dup = True
                    break
            if not dup:
                seen_axes.append((p, q))
                systoles.append((w, M, p, q))

    print(f"\nFound {len(systoles)} distinct systolic axes of length {sys_len:.6f} (short words len<=3)")

    # Wait: on a genus-2 surface, the 3 pants curves (c1, c2, c3) in an mw-decomposition are
    # pairwise disjoint AND bound two pairs of pants (meaning there exist lifts M1, M2, M3 in Gamma
    # such that M1 * M2 * M3 = I — wait: the 3 boundary curves of a pair of pants satisfy
    # c1 * c2 * c3 = 1 in pi_1(Y)!!).
    # YES!! THAT'S EVEN BETTER!!
    # Find a triple of lifts (w1, w2, w3) in Gamma such that:
    #   (a) w1, w2, w3 are hyperbolic of length sys_len (or one is 2 arccosh(3+2sqrt(2))),
    #   (b) M1 @ M2 @ M3 = +-I (they literally bound a pair of pants Y_1!!),
    #   (c) Look at the second pair of pants Y_2: in an mw-decomposition, Y_2 has boundary
    #       cuffs M1^{-1}, M2' = h2 M2^{-1} h2^{-1}, M3' = h3 M3^{-1} h3^{-1} (conjugate in Gamma!),
    #       Wait: on a hyperelliptic surface, EVERY pair of pants Y_1 is mapped to the OTHER pair of
    #       pants Y_2 by the hyperelliptic involution iota (Wait: or by an element of Gamma)!
    #       Even better: let's find ALL triples (M1, M2, M3) with M1 @ M2 @ M3 = +-I where M1 = g_0!
    M1 = g0[0]
    w1 = (1,)
    pants_triples = []
    # Check pairs (w2, w3) from systoles (and their inverses) where M1 @ M2 @ M3 == +-I!
    # Wait: M3 = (M1 @ M2)^{-1}, so just test every systole M2 and check if M3 = (M1 @ M2)^{-1}
    # is a simple closed geodesic (say length sys_len OR 2 arccosh(3+2sqrt(2)))!
    ell_big = 2.0 * np.arccosh(3.0 + 2.0 * np.sqrt(2.0))
    for w2, M2, _, _ in systoles:
        for sign2 in [+1, -1]:
            w2s = w2 if sign2 == 1 else tuple(-x for x in reversed(w2))
            M2s = M2 if sign2 == 1 else mobius_inv(M2)
            # Check M1 and M2s have disjoint axes
            p1, q1 = fixed_points_and_axis(M1)
            p2, q2 = fixed_points_and_axis(M2s)
            # Check non-crossing on S^1: cyclic order of (p1, q1) doesn't separate (p2, q2)
            a_p1, a_q1 = np.angle(p1), np.angle(q1)
            a_p2, a_q2 = np.angle(p2), np.angle(q2)
            d1 = (a_q1 - a_p1) % (2*np.pi)
            in_arc_p2 = ((a_p2 - a_p1) % (2*np.pi)) < d1
            in_arc_q2 = ((a_q2 - a_p1) % (2*np.pi)) < d1
            if in_arc_p2 != in_arc_q2:
                continue  # axes cross!
            M3s = mobius_inv(M1 @ M2s)
            tr3 = abs(np.real(M3s[0, 0] + M3s[1, 1]))
            if tr3 <= 2.0 + 1e-6:
                continue
            L3 = 2.0 * np.arccosh(0.5 * tr3)
            if abs(L3 - sys_len) < 1e-6 or abs(L3 - ell_big) < 1e-6:
                w3s = tuple(-x for x in reversed(w1 + w2s))
                pants_triples.append((w1, w2s, w3s, L3))

    print(f"Found {len(pants_triples)} pair-of-pants triples (w1, w2, w3) with M1 M2 M3 = I:")
    for w1_, w2_, w3_, L3_ in pants_triples[:8]:
        print(f"  w1={w1_}, w2={w2_}, w3={w3_}, L3={L3_:.8f}")

    # Pick a triple with ALL THREE of length sys_len (or two sys_len + one ell_big)!
    # Wait: how do we compute the Fenchel-Nielsen twist tau_j for cuff j (j=1,2,3)?
    # Look! We have TWO pairs of pants Y_1 and Y_2 meeting along cuffs (c_1, c_2, c_3)!
    # In Y_1 (lifted to D), the 3 boundary lifts are M_1, M_2, M_3 with M_1 M_2 M_3 = I.
    # For Y_2 glued to Y_1 across axis(M_1):
    # What is the lift of Y_2 on the OTHER side of axis(M_1)?!
    # Remember: on a genus-2 surface, the hyperelliptic involution iota maps EVERY non-separating
    # simple closed geodesic to ITSELF with orientation REVERSED, and swaps the two pairs of pants
    # Y_1 <-> Y_2!!
    # CHECK THAT!!
    # Wait: iota(z) = -z in D is an isometry of EVERY deformed centrally symmetric octagon X(v4)!!
    # Wait: does iota preserve axis(M_1) = axis(g_0) = the REAL AXIS (-1, +1)?!
    # YES!! iota(x) = -x preserves the real axis and REVERSES its orientation (and swaps the upper
    # half-disk with the lower half-disk, i.e., swaps Y_1 and Y_2 across axis(g_0)!!)!
    # WAIT A SECOND!! CHECK THAT FOR M_2 AND M_3 TOO!!
    # If Y_1 has boundary lifts (M_1, M_2, M_3) with M_1 M_2 M_3 = I:
    # Does iota(Y_1) ALWAYS equal Y_2 on EVERY deformed genus-2 surface?!
    # YES!! Because EVERY genus-2 surface is hyperelliptic, and the hyperelliptic involution iota
    # fixes every non-separating curve up to isotopy (with reversed orientation), so iota ALWAYS
    # swaps the two complementary pairs of pants Y_1 <-> Y_2!!
    # Let's check what that means for the twist tau_1 along cuff 1 = axis(M_1)!
    # On cuff 1 = axis(M_1):
    #   - On the Y_1 side, the common perpendicular from axis(M_1) to axis(M_2) has foot F_1^+(Y_1) on axis(M_1).
    #   - On the Y_2 side (which is iota(Y_1) glued to Y_1 across axis(M_1)! Wait: iota fixes the
    #     entire axis(M_1) ONLY IF M_1 is inverted by iota: iota M_1 iota = M_1^{-1}!
    #     For M_1 = g_0: iota g_0 iota = g_0^{-1} IDENTICALLY for ALL deformed octagons!!),
    #     the lift of cuff 2 on the Y_2 side of axis(M_1) is iota(axis(M_2)) = axis(iota M_2 iota)!!
    #   - Wait: is iota(axis(M_2)) ALWAYS the lift of cuff 2 in Y_2 across axis(M_1), or could it be
    #     shifted by some power of M_1?! Even if shifted by k * ell_1, shifting tau_1 by k * ell_1
    #     adds k * d ell_1 ^ d ell_1 = 0 to the symplectic form d ell_1 ^ d tau_1!!
    #   - WAIT A SECOND!! CHECK IF iota(Y_1) HAS THE SAME TWIST ON CUFFS 2 AND 3!!
    #     For cuff 2 (axis(M_2)): we need the lift of Y_2 adjacent to Y_1 across axis(M_2)!
    #     Since iota maps cuff 2 to ITSELF (up to deck group Gamma!), there is a unique deck element
    #     h_2 in Gamma such that (h_2 o iota) preserves axis(M_2) with reversed orientation!
    #     Check: h_2 o iota is an involution (order 2) preserving axis(M_2), i.e., (h_2 o iota) M_2 (h_2 o iota)^{-1} = M_2^{-1}!
    #     So h_2 o iota swaps Y_1 and Y_2 across axis(M_2)!
    #     Therefore, the lift of cuff 1 on the Y_2 side of axis(M_2) is (h_2 o iota)(axis(M_1)) = axis(h_2 iota M_1 iota h_2^{-1})!!
    #     And similarly for cuff 3: find h_3 in Gamma such that (h_3 o iota) M_3 (h_3 o iota)^{-1} = M_3^{-1},
    #     and the lift of cuff 1 on the Y_2 side of axis(M_3) is axis(h_3 iota M_1 iota h_3^{-1})!!
    #
    # OH!! MY!! GOD!! THAT'S 100% EXACT FOR EVERY DEFORMED OCTAGON!!
    # Let's verify on Bolza AND compute d ell_j ^ d tau_j for j=1,2,3!!

    # Choose the triple with L3 = ell_big (Strohmaier-Uski's exact pants decomposition!!)
    # AND ALSO choose a triple with L3 = sys_len (symmetric pants decomposition!) to cross-check!
    IOTA = np.array([[1j, 0.0], [0.0, -1j]], dtype=np.complex128)
    def iota_conj_word(w):
        # Since iota g_k iota = g_k^{-1}, iota (g_{a1} ... g_{ar}) iota = g_{a1}^{-1} ... g_{ar}^{-1}!
        return tuple(-x for x in w)

    # Search for h_2, h_3 in Gamma (short words) such that h_j * iota_conj(w_j) * h_j^{-1} == inv(w_j)!
    all_short = [()] + cand_words
    def find_reversing_h(w):
        Mw = word_matrix(g0, w)
        Mw_inv = mobius_inv(Mw)
        Mw_iota = word_matrix(g0, iota_conj_word(w))
        for hw in all_short:
            Mh = word_matrix(g0, hw)
            conj = Mh @ Mw_iota @ mobius_inv(Mh)
            if min(np.linalg.norm(conj - Mw_inv), np.linalg.norm(conj + Mw_inv)) < 1e-9:
                # Verify (h o iota)^2 == +-I! (so h o iota is an involution flipping the two sides of axis(w)!)
                # (h o iota)^2 = h * iota(h)
                Msq = Mh @ word_matrix(g0, iota_conj_word(hw))
                if min(np.linalg.norm(Msq - np.eye(2)), np.linalg.norm(Msq + np.eye(2))) < 1e-9:
                    return hw
        return None

    def fn_coords_for_triple(g_list, w1, w2, w3, h1, h2, h3):
        """Compute (ell_1, tau_1, ell_2, tau_2, ell_3, tau_3) for given triple and reversing elements."""
        ws = [w1, w2, w3]
        hs = [h1, h2, h3]
        Ms = [word_matrix(g_list, w) for w in ws]
        # Verify M1 M2 M3 = +-I
        prod = Ms[0] @ Ms[1] @ Ms[2]
        assert min(np.linalg.norm(prod - np.eye(2)), np.linalg.norm(prod + np.eye(2))) < 1e-8

        ells = np.array([word_length(g_list, w) for w in ws])
        taus = np.zeros(3)
        for j in range(3):
            # Reference cuff j, other cuff k = (j+1)%3 on Y_1 side
            k = (j + 1) % 3
            Mj = Ms[j]
            Mk = Ms[k]
            # Foot of common perp from axis(Mj) to axis(Mk) on Y_1 side:
            s_plus, _ = common_orth_foot(Mj, Mk)
            # Lift of cuff k on Y_2 side of axis(Mj) via (h_j o iota):
            Mh = word_matrix(g_list, hs[j])
            Mk_y2 = Mh @ word_matrix(g_list, iota_conj_word(ws[k])) @ mobius_inv(Mh)
            s_minus, _ = common_orth_foot(Mj, Mk_y2)
            # Signed twist distance along axis(Mj): s_minus - s_plus (mod ell_j)!
            taus[j] = s_minus - s_plus
        return ells, taus

    # Test on BOTH a Strohmaier-Uski triple (big + sys + sys) and a symmetric triple (sys + sys + sys)!
    tested_kinds = set()
    B_all = np.hstack([B_plus, B_minus])
    for w1_, w2_, w3_, L3_ in pants_triples:
        kind = "SU_big" if abs(L3_ - ell_big) < 1e-4 else "SYM_sys"
        if kind in tested_kinds:
            continue
        h1 = ()  # iota itself reverses g_0!
        h2 = find_reversing_h(w2_)
        h3 = find_reversing_h(w3_)
        if h2 is None or h3 is None:
            continue
        tested_kinds.add(kind)
        ells0, taus0 = fn_coords_for_triple(g0, w1_, w2_, w3_, h1, h2, h3)
        frac_twists = (taus0 / ells0) % 1.0
        print(f"\n=== Method B (Wolpert FN) — Pants Decomposition '{kind}' ===")
        print(f"  w1={w1_}, w2={w2_}, w3={w3_};  h1={h1}, h2={h2}, h3={h3}")
        print(f"  At Bolza: ell = {np.round(ells0, 10)}")
        print(f"            tau = {np.round(taus0, 10)},  tau/ell mod 1 = {np.round(frac_twists, 10)}")

        # Compute exact Jacobians d ell / dq and d tau / dq at Bolza
        eps = 1e-6
        d_ell = np.zeros((3, 6))
        d_tau = np.zeros((3, 6))
        for col in range(6):
            qp = np.zeros(6); qp[col] = +eps
            qm = np.zeros(6); qm[col] = -eps
            gp = build_octagon_geometry(v4_from_coords(qp))["g"]
            gm = build_octagon_geometry(v4_from_coords(qm))["g"]
            ep, tp = fn_coords_for_triple(gp, w1_, w2_, w3_, h1, h2, h3)
            em, tm = fn_coords_for_triple(gm, w1_, w2_, w3_, h1, h2, h3)
            d_ell[:, col] = (ep - em) / (2.0 * eps)
            d_tau[:, col] = (tp - tm) / (2.0 * eps)

        # Wolpert symplectic form matrix W_q[a, b] = sum_j (d ell_j(e_a) d tau_j(e_b) - d tau_j(e_a) d ell_j(e_b))
        W_q = d_ell.T @ d_tau - d_tau.T @ d_ell
        # Express in canonical basis B_all = [B_plus | B_minus]!
        W_canon = B_all.T @ W_q @ B_all
        # Compute Riemannian metric g_wolpert(X, Y) = W_q(X, I_q Y) (with sign so positive definite!)
        G_wolp_q = W_q @ I_q
        if G_wolp_q[0, 0] < 0:
            G_wolp_q = -G_wolp_q
        G_wolp_canon = B_all.T @ G_wolp_q @ B_all
        print("  Wolpert symplectic form W_canon = sum d ell_j ^ d tau_j in [Q_+ | Q_-]:")
        print(np.round(W_canon, 10))
        print("  Wolpert Riemannian metric g_W(X, Y) = |omega_W(X, I Y)| in [Q_+ | Q_-]:")
        print(np.round(G_wolp_canon, 10))
        print(f"  Symmetry error ||g_W - g_W^T|| = {np.linalg.norm(G_wolp_canon - G_wolp_canon.T):.3e}")
        print(f"  ||e_k^+||_Wolpert = {np.sqrt(G_wolp_canon[2, 2]):.12f}")
        print(f"  ||e_k^-||_Wolpert = {np.sqrt(G_wolp_canon[5, 5]):.12f}")


def main():
    B_plus, B_minus, M_ops, words = compute_Oh_on_tangent_space()
    g_WP_rauch, om_WP_rauch, I_q, dOmega = compute_bolza_wp_via_rauch(B_plus, B_minus)
    compute_bolza_wp_via_wolpert(B_plus, B_minus, I_q)

if __name__ == "__main__":
    main()
