#!/usr/bin/env python3
"""
Step 5B: Completely Independent Hyperbolic Cylinder / Fenchel-Nielsen Pants MPS Solver
(Strohmaier-Uski, arXiv:1110.2150, Sections 3-5).

Zero shared solver machinery with `octagon_mps.py`:
  - Input:  Fenchel-Nielsen mw-coordinates (ell_1, t_1; ell_2, t_2; ell_3, t_3) directly.
  - Domain: Single hyperbolic cylinder Z_{ell_1} in upper half-plane H with Fermi
            coordinates (rho, t), containing pair of pants Y_+ in rho >= 0 and
            pair of pants Y_- (twisted by t_1 * ell_1) in rho <= 0.
  - Basis:  Cylinder Fourier-ODE eigenfunctions Phi_k^{even/odd}(rho) * exp(2*pi*i*k*t/ell_1),
            computed via piecewise Taylor series of the polynomial ODE in r = sinh(rho)
            (Strohmaier-Uski Eq. (1205)), with step rescaling to avoid overflow!
  - Gluing: Value and normal derivative matching along:
              (1) Cuff gamma_2 of Y_+ to cuff gamma_2 of Y_- (with twist t_2)
              (2) Cuff gamma_3 of Y_+ to cuff gamma_3 of Y_- (with twist t_3)
              (3) Seam d_{23}^(+) to seam d_{23}^(-) on Y_+
              (4) Seam d_{23}^(+) to seam d_{23}^(-) on Y_-

Used as a 100% independent clean-room cross-check of:
  1. Bolza lambda_1 and lambda_2 directly from Strohmaier-Uski's FN coordinates
     (2 arccosh(3+2sqrt(2)), 1/2; 2 arccosh(1+sqrt(2)), 0; 2 arccosh(1+sqrt(2)), 0),
  2. Bolza lambda_1 from the symmetric pants decomposition SYM_sys,
  3. Deformed surfaces along Q_+ and Q_- (verifying c_1, alpha, beta, gamma, alpha+beta/3!).
"""

import numpy as np
from scipy.linalg import qr, svd
from scipy.optimize import minimize_scalar

# ============================================================================
# 1. Exact Upper Half-Plane Geometry of Pair of Pants Y(ell_1, ell_2, ell_3)
# ============================================================================

def hexagon_seams(ell1, ell2, ell3):
    """Return seam lengths (b1=d_{23}, b2=d_{13}, b3=d_{12}) of right-angled hexagon."""
    a1, a2, a3 = 0.5 * ell1, 0.5 * ell2, 0.5 * ell3
    def seam(ai, aj, ak):
        c = (np.cosh(ak) + np.cosh(ai) * np.cosh(aj)) / (np.sinh(ai) * np.sinh(aj))
        return np.arccosh(c)
    b1 = seam(a2, a3, a1)  # d_{23}
    b2 = seam(a1, a3, a2)  # d_{13}
    b3 = seam(a1, a2, a3)  # d_{12}
    return b1, b2, b3

def uhp_to_fermi(z):
    """
    Convert UHP complex coordinate z = x + i*y (y > 0) to Fermi coordinates (rho, t)
    with (x, y) = e^t (tanh(rho), sech(rho)):
      e^t = |z| => t = log(|z|)
      sinh(rho) = x / y => rho = arcsinh(x / y)
    Also returns unit Euclidean vector e_rho, e_t in C for derivative conversion!
    Check:
      dz / drho = e^t (sech^2(rho) - i sech(rho) tanh(rho)) = sech(rho) * e^t * (sech(rho) - i tanh(rho))
      Note |dz / drho| = sech(rho) * e^t = y! So unit hyperbolic vector d/drho corresponds to
      Euclidean vector dz = y * (sech(rho) - i tanh(rho)) = y * (y - i x) / |z|!
      dz / dt = z! Since |dz / dt| = |z| = y * cosh(rho), unit hyperbolic vector (1/cosh(rho)) d/dt
      corresponds to Euclidean vector y * z / |z|!
      Check orthogonality: Re(conj((y - ix)/|z|) * (x + iy)/|z|) = (xy - xy)/|z|^2 = 0!
      Check orientation (e_rho, e_t): det([[y, x], [-x, y]]) / |z|^2 = +1 (right-handed)!
    """
    x = np.real(z)
    y = np.imag(z)
    r_eucl = np.abs(z)
    t = np.log(r_eucl)
    r_sinh = x / y
    rho = np.arcsinh(r_sinh)
    # Unit Euclidean directions of d/drho and (1/cosh rho) d/dt:
    e_rho_dir = (y - 1j * x) / r_eucl
    e_t_dir = z / r_eucl
    return rho, t, r_sinh, e_rho_dir, e_t_dir

def uhp_geodesic_quad(z1, z2, n_pts):
    """
    Gauss-Legendre quadrature points on hyperbolic geodesic segment [z1, z2] in UHP H.
    Returns (z, t_dir, n_right_dir, w_hyp) where:
      - t_dir is unit Euclidean tangent along z1 -> z2,
      - n_right_dir = -i * t_dir is unit Euclidean RIGHT-hand normal.
    """
    # Map z1 -> i and z2 -> i * e^L via SL(2, R) / PSL(2, R)!
    # Step 1: translate + scale z1 = x1 + i y1 -> i: T1(z) = (z - x1) / y1
    x1, y1 = np.real(z1), np.imag(z1)
    w2 = (z2 - x1) / y1
    # Distance L from i to w2: cosh L = 1 + |w2 - i|^2 / (2 Im(w2))
    L = np.arccosh(1.0 + abs(w2 - 1j)**2 / (2.0 * np.imag(w2)))
    # Rotate around i in UHP via Cayley disk D: u(w) = (w - i)/(w + i)
    u2 = (w2 - 1j) / (w2 + 1j)
    phi = np.angle(u2)
    # In disk D, ray from 0 to u2 is s -> tanh(s/2) * e^{i phi}
    xi, wi = np.polynomial.legendre.leggauss(n_pts)
    s_vals = 0.5 * L * (xi + 1.0)
    w_hyp = 0.5 * L * wi
    u = np.tanh(0.5 * s_vals) * np.exp(1j * phi)
    # Inverse Cayley: w = i * (1 + u) / (1 - u), dw/du = 2i / (1 - u)^2
    w = 1j * (1.0 + u) / (1.0 - u)
    dw_ds = (2j / (1.0 - u)**2) * (0.5 / np.cosh(0.5 * s_vals)**2) * np.exp(1j * phi)
    z = x1 + y1 * w
    dz_ds = y1 * dw_ds
    t_dir = dz_ds / np.abs(dz_ds)
    n_right = -1j * t_dir
    return z, t_dir, n_right, w_hyp, L


def build_pants_cylinder_segments(ell1, t1, ell2, t2, ell3, t3, n_pts_cuff=44, n_pts_seam=32):
    """
    Build all 4 pairs of glued geodesic segments (z_L, n_L, z_R, n_R, w_hyp) in UHP H
    for the single-cylinder decomposition of X(ell1, t1; ell2, t2; ell3, t3)!

    Convention for orientation & normals:
      We want u(z_L) = u(z_R) and D_{n_L} u(z_L) = D_{n_R} u(z_R),
      where BOTH n_L and n_R point in the SAME geometric direction across the cut
      (outward from the L-side into the R-side)!
    """
    a1, a2, a3 = 0.5 * ell1, 0.5 * ell2, 0.5 * ell3
    b1, b2, b3 = hexagon_seams(ell1, ell2, ell3)

    x2m = np.tanh(0.5 * b3)
    x3m = np.tanh(0.5 * b2)

    def M2(w):
        return (w + x2m) / (x2m * w + 1.0)

    def dM2(w):
        return (1.0 - x2m * x2m) / (x2m * w + 1.0)**2

    def M3(w):
        return np.exp(a1) * (w + x3m) / (x3m * w + 1.0)

    def dM3(w):
        return np.exp(a1) * (1.0 - x3m * x3m) / (x3m * w + 1.0)**2

    # Verify seam lengths d_{23} in H_1 and H_2 match b1!
    q23_p = M2(1j * np.exp(+a2))
    q32_p = M3(1j * np.exp(-a3))
    q23_m = np.exp(ell1) * M2(1j * np.exp(-a2))
    q32_m = M3(1j * np.exp(+a3))

    def uhp_dist(za, zb):
        return np.arccosh(1.0 + abs(za - zb)**2 / (2.0 * np.imag(za) * np.imag(zb)))

    assert abs(uhp_dist(q23_p, q32_p) - b1) < 1e-12
    assert abs(uhp_dist(q23_m, q32_m) - b1) < 1e-12

    # Reflection map for Y_- (rho <= 0) with twist t1 along cuff 1:
    #   R_Y(z) = -exp(t1 * ell1) * conj(z)
    # Under R_Y, a tangent vector v maps to -exp(t1 * ell1) * conj(v),
    # so unit direction u maps to -conj(u)!
    e_tw1 = np.exp(t1 * ell1)
    def reflect_Y(z, v_dir):
        return -e_tw1 * np.conj(z), -np.conj(v_dir)

    zL_list, nL_list, zR_list, nR_list, w_list = [], [], [], [], []

    # --- Pair 1: Cuff gamma_2 (glues Y_+ to Y_- with twist t2) ---
    # Parametrize s in [-a2, +a2] with Gauss-Legendre on [-a2, 0] and [0, a2]
    # (Wait: for Y_- at s' = s + t2*ell2, wrap s' into [-a2, +a2] mod ell2!)
    xi, wi = np.polynomial.legendre.leggauss(n_pts_cuff)
    s_vals = a2 * xi  # in [-a2, +a2]
    w_c2 = a2 * wi
    # On Y_+: z_L(s) = M2(i e^s). Tangent along +s is dM2(i e^s) * (i e^s).
    # Outward normal from Y_+ is to the RIGHT (-i * t_dir)!
    w_plus = 1j * np.exp(s_vals)
    zL_c2 = M2(w_plus)
    tL_c2 = dM2(w_plus) * w_plus
    tL_c2 /= np.abs(tL_c2)
    nL_c2 = -1j * tL_c2

    # On Y_-: s' = ((s + t2*ell2 + a2) % ell2) - a2 in [-a2, +a2]!
    sp_vals = ((s_vals + t2 * ell2 + a2) % ell2) - a2
    w_minus = 1j * np.exp(sp_vals)
    zR_raw = M2(w_minus)
    tR_raw = dM2(w_minus) * w_minus
    tR_raw /= np.abs(tR_raw)
    # Outward from Y_+ (to the RIGHT of +s in Y_+) maps to INWARD into Y_-!
    # In Y_+, INWARD is +i * tR_raw (LEFT). Under orientation-reversing reflect_Y,
    # INWARD into Y_+ maps to INWARD into Y_-!
    # Check: if v points INTO Y_+, then reflect_Y(v) points INTO Y_-!
    # Wait: let's double check! Outward from Y_+ is RIGHT (-i * tL).
    # Across the glued cuff, outward from Y_+ equals INWARD into Y_-!
    # Since +i * tR_raw points INWARD into Y_+ (toward rho < b3), reflect_Y(+i * tR_raw)
    # points INWARD into Y_- (toward rho > -b3, i.e., toward the imaginary axis)!
    # Let's verify numerically that Re(zL + eps*nL) > Re(zL) (away from imag axis)
    # and Re(zR + eps*nR) > Re(zR) (TOWARD imag axis from x < 0)!
    zR_c2, nR_c2 = reflect_Y(zR_raw, +1j * tR_raw)
    zL_list.append(zL_c2); nL_list.append(nL_c2); zR_list.append(zR_c2); nR_list.append(nR_c2); w_list.append(w_c2)

    # --- Pair 2: Cuff gamma_3 (glues Y_+ to Y_- with twist t3) ---
    s3_vals = a3 * xi
    w_c3 = a3 * wi
    w3_p = 1j * np.exp(s3_vals)
    zL_c3 = M3(w3_p)
    tL_c3 = dM3(w3_p) * w3_p
    tL_c3 /= np.abs(tL_c3)
    nL_c3 = -1j * tL_c3  # outward from Y_+ (away from imag axis)

    s3p_vals = ((s3_vals + t3 * ell3 + a3) % ell3) - a3
    w3_m = 1j * np.exp(s3p_vals)
    zR3_raw = M3(w3_m)
    tR3_raw = dM3(w3_m) * w3_m
    tR3_raw /= np.abs(tR3_raw)
    zR_c3, nR_c3 = reflect_Y(zR3_raw, +1j * tR3_raw)
    zL_list.append(zL_c3); nL_list.append(nL_c3); zR_list.append(zR_c3); nR_list.append(nR_c3); w_list.append(w_c3)

    # --- Pair 3: Seam d_{23} on Y_+ (glues [q23_p -> q32_p] in H_1 to [q23_m -> q32_m] in H_2) ---
    # Check sides!
    # In H_1 (t in [0, a1]): q23_p is near t > 0, q32_p is near t < a1, so going q23_p -> q32_p
    # increases t (goes upward/outward in |z|). The interior of H_1 (toward imag axis) is to the LEFT!
    # So RIGHT-hand normal (-i * t_dir) points OUTWARD from H_1 (away from imag axis).
    # In H_2 (t in [a1, ell1]): q23_m is near t < ell1, q32_m is near t > a1, so going q23_m -> q32_m
    # DECREASES t! The interior of H_2 (toward imag axis) is to the RIGHT!
    # So RIGHT-hand normal (-i * t_dir) on [q23_m -> q32_m] points INWARD into H_2!!
    # EXACTLY MATCHING: outward from H_1 == inward into H_2!
    zLp, tLp, nLp, w_s1, L1 = uhp_geodesic_quad(q23_p, q32_p, n_pts_seam)
    zRp, tRp, nRp, _, L2 = uhp_geodesic_quad(q23_m, q32_m, n_pts_seam)
    assert abs(L1 - b1) < 1e-12 and abs(L2 - b1) < 1e-12
    # Quick geometric sanity check: at midpoint, nLp should point AWAY from imaginary axis (Re > 0? Wait:
    # away from imag axis means increasing x/y = sinh(rho)! Let's check d(x/y) along nLp > 0 and along nRp < 0!)
    def d_sinh_rho(z, n_dir):
        # d(x/y) = (y dx - x dy) / y^2
        return (np.imag(z) * np.real(n_dir) - np.real(z) * np.imag(n_dir)) / (np.imag(z)**2)
    assert np.all(d_sinh_rho(zLp, nLp) > 0), "nLp not outward on seam Y_+"
    assert np.all(d_sinh_rho(zRp, nRp) < 0), "nRp not inward on seam Y_+"
    zL_list.append(zLp); nL_list.append(nLp); zR_list.append(zRp); nR_list.append(nRp); w_list.append(w_s1)

    # --- Pair 4: Seam d_{23} on Y_- (reflect Pair 3 via reflect_Y!) ---
    zLm, nLm = reflect_Y(zLp, nLp)
    zRm, nRm = reflect_Y(zRp, nRp)
    zL_list.append(zLm); nL_list.append(nLm); zR_list.append(zRm); nR_list.append(nRm); w_list.append(w_s1)

    # Verify cuff normals too!
    assert np.all(d_sinh_rho(zL_c2, nL_c2) > 0) and np.all(d_sinh_rho(zR_c2, nR_c2) > 0)
    assert np.all(d_sinh_rho(zL_c3, nL_c3) > 0) and np.all(d_sinh_rho(zR_c3, nR_c3) > 0)

    return (
        np.concatenate(zL_list), np.concatenate(nL_list),
        np.concatenate(zR_list), np.concatenate(nR_list),
        np.concatenate(w_list), (b1, b2, b3)
    )


# ============================================================================
# 2. Vectorized High-Precision Cylinder ODE Solver via Piecewise Taylor Series
#    ODE in r = sinh(rho) (Strohmaier-Uski Eq. (1205)):
#      (1 + r^2)^2 Phi'' + 2 r (1 + r^2) Phi' + ((1 + r^2) lam - omega_k^2) Phi = 0
#    Even solution: Phi_e(0) = 1, Phi_e'(0) = 0
#    Odd  solution: Phi_o(0) = 0, Phi_o'(0) = 1
#    Note: d/drho = cosh(rho) d/dr = sqrt(1 + r^2) d/dr!
# ============================================================================

def solve_cylinder_basis_taylor(lam, ell1, N_modes, r_pts, n_steps=20, deg=18):
    """
    Evaluate normalized even & odd cylinder solutions Phi_k^e(r), Phi_k^o(r) and
    their rho-derivatives dPhi/drho = sqrt(1+r^2) dPhi/dr for k = 0..N_modes at
    arbitrary r_pts = sinh(rho_pts) (positive or negative!).

    Since Phi^e(-r) = +Phi^e(r) and Phi^o(-r) = -Phi^o(r), we only integrate on
    r in [0, r_max] with r_max = max(|r_pts|) and reconstruct signed r by parity!
    """
    r_pts = np.asarray(r_pts, dtype=np.float64)
    abs_r = np.abs(r_pts)
    sgn_r = np.where(r_pts >= 0.0, 1.0, -1.0)
    r_max = float(np.max(abs_r)) * 1.0001
    P = len(r_pts)
    ks = np.arange(N_modes + 1, dtype=np.float64)
    om2 = (2.0 * np.pi * ks / ell1) ** 2  # shape (K,)
    K = N_modes + 1

    # Grid of n_steps subintervals on [0, r_max]
    edges = np.linspace(0.0, r_max, n_steps + 1)

    # Pre-assign each point to its subinterval
    idx_bin = np.clip(np.searchsorted(edges, abs_r, side='right') - 1, 0, n_steps - 1)

    # Output arrays: shape (K, P)
    Pe = np.zeros((K, P), dtype=np.float64)
    dPe = np.zeros((K, P), dtype=np.float64)  # d/dr
    Po = np.zeros((K, P), dtype=np.float64)
    dPo = np.zeros((K, P), dtype=np.float64)  # d/dr

    # Track current (y, y') at left endpoint of each subinterval, plus log-scale factor per mode k
    # Wait: normalize by values at r_max at the end! During stepping, track a common scale per k
    # so large k never overflows float64!
    ye = np.ones(K, dtype=np.float64)
    ype = np.zeros(K, dtype=np.float64)
    yo = np.zeros(K, dtype=np.float64)
    ypo = np.ones(K, dtype=np.float64)

    # Record per-step scale factors so we can apply total normalization uniformly to all evaluated points!
    # Easier: store log_scale_e[step, k] and normalize at the end to max at r_max!
    log_se = np.zeros(K, dtype=np.float64)
    log_so = np.zeros(K, dtype=np.float64)
    pt_log_se = np.zeros((K, P), dtype=np.float64)
    pt_log_so = np.zeros((K, P), dtype=np.float64)

    # At center r0, write r = r0 + h.
    # Let p(h) = (1 + (r0+h)^2)^2 = p0 + p1 h + p2 h^2 + p3 h^3 + p4 h^4
    #     q(h) = 2 (r0+h) (1 + (r0+h)^2) = q0 + q1 h + q2 h^2 + q3 h^3
    #     w_k(h) = (1 + (r0+h)^2) lam - om2_k = w0_k + w1 h + w2 h^2
    # Substituting y(h) = sum_{n>=0} c_n h^n into p(h) y'' + q(h) y' + w_k(h) y = 0:
    # Coefficient of h^n gives (n+2)(n+1) p0 c_{n+2} = - [
    #   p1 (n+1)n c_{n+1} + p2 n(n-1) c_n + p3 (n-1)(n-2) c_{n-1} + p4 (n-2)(n-3) c_{n-2}
    # + q0 (n+1) c_{n+1} + q1 n c_n + q2 (n-1) c_{n-1} + q3 (n-2) c_{n-2}
    # + w0_k c_n + w1 c_{n-1} + w2 c_{n-2} ]!
    def taylor_step(r0, h_step, y0, yp0):
        # Compute Taylor coeffs c[0..deg, K]
        s0 = 1.0 + r0 * r0
        p0 = s0 * s0
        p1 = 4.0 * r0 * s0
        p2 = 2.0 * s0 + 4.0 * r0 * r0
        p3 = 4.0 * r0
        p4 = 1.0

        q0 = 2.0 * r0 * s0
        q1 = 2.0 * s0 + 4.0 * r0 * r0
        q2 = 6.0 * r0
        q3 = 2.0

        w0 = s0 * lam - om2  # shape (K,)
        w1 = 2.0 * r0 * lam
        w2 = lam

        c = np.zeros((deg + 1, K), dtype=np.float64)
        c[0] = y0
        c[1] = yp0
        inv_p0 = 1.0 / p0
        for n in range(deg - 1):
            rhs = (p1 * (n + 1) * n + q0 * (n + 1)) * c[n + 1]
            rhs += (p2 * n * (n - 1) + q1 * n + w0) * c[n]
            if n >= 1:
                rhs += (p3 * (n - 1) * (n - 2) + q2 * (n - 1) + w1) * c[n - 1]
            if n >= 2:
                rhs += (p4 * (n - 2) * (n - 3) + q3 * (n - 2) + w2) * c[n - 2]
            c[n + 2] = -rhs * inv_p0 / ((n + 2) * (n + 1))
        return c

    def eval_poly(c, hs):
        # Horner evaluation of sum c[n] h^n and its derivative sum n c[n] h^{n-1}
        # hs: shape (M,), c: shape (deg+1, K) -> returns (K, M)
        val = np.zeros((K, len(hs)), dtype=np.float64)
        dval = np.zeros((K, len(hs)), dtype=np.float64)
        for n in range(deg, -1, -1):
            val = val * hs[None, :] + c[n][:, None]
        for n in range(deg, 0, -1):
            dval = dval * hs[None, :] + (n * c[n])[:, None]
        return val, dval

    for s_idx in range(n_steps):
        r0 = edges[s_idx]
        r1 = edges[s_idx + 1]
        h_step = r1 - r0
        ce = taylor_step(r0, h_step, ye, ype)
        co = taylor_step(r0, h_step, yo, ypo)

        # Evaluate at all points falling in this subinterval
        mask = (idx_bin == s_idx)
        if np.any(mask):
            hs = abs_r[mask] - r0
            ve, dve = eval_poly(ce, hs)
            vo, dvo = eval_poly(co, hs)
            Pe[:, mask] = ve
            dPe[:, mask] = dve
            Po[:, mask] = vo
            dPo[:, mask] = dvo
            pt_log_se[:, mask] = log_se[:, None]
            pt_log_so[:, mask] = log_so[:, None]

        # Advance to r1
        ve1, dve1 = eval_poly(ce, np.array([h_step]))
        vo1, dvo1 = eval_poly(co, np.array([h_step]))
        ye, ype = ve1[:, 0], dve1[:, 0]
        yo, ypo = vo1[:, 0], dvo1[:, 0]

        # Rescale modes that grew > 1e50 to prevent overflow
        sc_e = np.maximum(np.abs(ye), np.abs(ype))
        big_e = sc_e > 1e50
        if np.any(big_e):
            f_e = sc_e[big_e]
            ye[big_e] /= f_e
            ype[big_e] /= f_e
            log_se[big_e] += np.log(f_e)
        sc_o = np.maximum(np.abs(yo), np.abs(ypo))
        big_o = sc_o > 1e50
        if np.any(big_o):
            f_o = sc_o[big_o]
            yo[big_o] /= f_o
            ypo[big_o] /= f_o
            log_so[big_o] += np.log(f_o)

    # Final normalization: scale each mode k so |Phi_k(r_max)| + |Phi'_k(r_max)| ~ 1
    end_norm_e = np.sqrt(ye * ye + ype * ype)
    end_norm_o = np.sqrt(yo * yo + ypo * ypo)
    tot_log_e = log_se + np.log(np.maximum(end_norm_e, 1e-300))
    tot_log_o = log_so + np.log(np.maximum(end_norm_o, 1e-300))

    Pe *= np.exp(pt_log_se - tot_log_e[:, None])
    dPe *= np.exp(pt_log_se - tot_log_e[:, None])
    Po *= np.exp(pt_log_so - tot_log_o[:, None])
    dPo *= np.exp(pt_log_so - tot_log_o[:, None])

    # Apply parity for negative r_pts:
    #   Pe(-r) = +Pe(r),  dPe/dr(-r) = -dPe/dr(r)
    #   Po(-r) = -Po(r),  dPo/dr(-r) = +dPo/dr(r)
    dPe *= sgn_r[None, :]
    Po *= sgn_r[None, :]

    # Convert d/dr to d/drho = sqrt(1 + r^2) * d/dr
    cosh_r = np.sqrt(1.0 + r_pts * r_pts)
    dPe_rho = dPe * cosh_r[None, :]
    dPo_rho = dPo * cosh_r[None, :]
    return Pe, dPe_rho, Po, dPo_rho


class CylinderMPSSolver:
    """Strohmaier-Uski single-cylinder Fenchel-Nielsen MPS solver for genus-2 surfaces."""
    def __init__(self, ell1, t1, ell2, t2, ell3, t3, N_modes=42, n_pts_cuff=44, n_pts_seam=32):
        self.ell1, self.t1 = ell1, t1
        self.ell2, self.t2 = ell2, t2
        self.ell3, self.t3 = ell3, t3
        self.N_modes = N_modes

        zL, nL, zR, nR, w_hyp, seams = build_pants_cylinder_segments(
            ell1, t1, ell2, t2, ell3, t3, n_pts_cuff=n_pts_cuff, n_pts_seam=n_pts_seam
        )
        self.seams = seams
        self.w_hyp = w_hyp
        self.sqrt_w = np.sqrt(w_hyp)

        # Convert boundary points & unit normals to Fermi coordinates!
        self.rhoL, self.tL, self.rL, e_rhoL, e_tL = uhp_to_fermi(zL)
        self.rhoR, self.tR, self.rR, e_rhoR, e_tR = uhp_to_fermi(zR)
        self.nL_rho = np.real(np.conj(e_rhoL) * nL)
        self.nL_t = np.real(np.conj(e_tL) * nL)
        self.nR_rho = np.real(np.conj(e_rhoR) * nR)
        self.nR_t = np.real(np.conj(e_tR) * nR)

        # Interior normalization points well inside the inscribed collar [-rho_in, +rho_in] x [0, ell1)
        rho_in = 0.7 * min(seams[1], seams[2])
        rho_grid = np.linspace(-rho_in, rho_in, 7)
        t_grid = np.linspace(0.0, ell1, 32, endpoint=False)
        rg, tg = np.meshgrid(rho_grid, t_grid)
        self.rho_int = rg.ravel()
        self.t_int = tg.ravel()
        self.r_int = np.sinh(self.rho_int)

        self.r_all = np.concatenate([self.rL, self.rR, self.r_int])
        self.nL_pts = len(self.rL)
        self.nR_pts = len(self.rR)
        self.nI_pts = len(self.r_int)

    def _assemble_real_basis(self, Pe, dPe, Po, dPo, t_pts, cosh_rho, n_rho=None, n_t=None):
        """
        Assemble real basis matrix V (and optionally directional derivative Vn) from
        even/odd radial functions:
          k = 0:         [Pe_0, Po_0]
          k = 1..N:      [Pe_k cos, Pe_k sin, Po_k cos, Po_k sin]
        """
        N = self.N_modes
        P = len(t_pts)
        nb = 2 + 4 * N
        V = np.empty((P, nb), dtype=np.float64)
        Vn = np.empty((P, nb), dtype=np.float64) if n_rho is not None else None

        # k = 0
        V[:, 0] = Pe[0]
        V[:, 1] = Po[0]
        if Vn is not None:
            Vn[:, 0] = n_rho * dPe[0]
            Vn[:, 1] = n_rho * dPo[0]

        col = 2
        for k in range(1, N + 1):
            om = 2.0 * np.pi * k / self.ell1
            ck = np.cos(om * t_pts)
            sk = np.sin(om * t_pts)
            V[:, col]     = Pe[k] * ck
            V[:, col + 1] = Pe[k] * sk
            V[:, col + 2] = Po[k] * ck
            V[:, col + 3] = Po[k] * sk
            if Vn is not None:
                inv_c = om / cosh_rho
                Vn[:, col]     = n_rho * dPe[k] * ck - n_t * inv_c * Pe[k] * sk
                Vn[:, col + 1] = n_rho * dPe[k] * sk + n_t * inv_c * Pe[k] * ck
                Vn[:, col + 2] = n_rho * dPo[k] * ck - n_t * inv_c * Po[k] * sk
                Vn[:, col + 3] = n_rho * dPo[k] * sk + n_t * inv_c * Po[k] * ck
            col += 4
        return V, Vn

    def tension(self, lam, n_sv=6):
        Pe, dPe, Po, dPo = solve_cylinder_basis_taylor(lam, self.ell1, self.N_modes, self.r_all)
        i1 = self.nL_pts
        i2 = i1 + self.nR_pts

        VL, VnL = self._assemble_real_basis(
            Pe[:, :i1], dPe[:, :i1], Po[:, :i1], dPo[:, :i1],
            self.tL, np.cosh(self.rhoL), self.nL_rho, self.nL_t
        )
        VR, VnR = self._assemble_real_basis(
            Pe[:, i1:i2], dPe[:, i1:i2], Po[:, i1:i2], dPo[:, i1:i2],
            self.tR, np.cosh(self.rhoR), self.nR_rho, self.nR_t
        )
        CI, _ = self._assemble_real_basis(
            Pe[:, i2:], dPe[:, i2:], Po[:, i2:], dPo[:, i2:],
            self.t_int, np.cosh(self.rho_int)
        )

        sw = self.sqrt_w[:, None]
        dn_sc = 1.0 / np.sqrt(1.0 + max(lam, 0.0))
        B = np.vstack([sw * (VL - VR), dn_sc * sw * (VnL - VnR)])
        C = CI / np.sqrt(self.nI_pts)

        A = np.vstack([B, C])
        Q, _ = qr(A, mode='economic')
        QB = Q[:B.shape[0], :]
        s = svd(QB, compute_uv=False)
        s_inc = s[::-1][:n_sv]
        return s_inc / np.sqrt(np.maximum(1.0 - s_inc * s_inc, 1e-32))


def refine_cyl_eig(solver, lam_lo, lam_hi, max_iter=55, tol=1e-14):
    phi = 0.5 * (np.sqrt(5.0) - 1.0)
    a, b = float(lam_lo), float(lam_hi)
    c = b - phi * (b - a)
    d = a + phi * (b - a)
    fc = float(solver.tension(c, n_sv=1)[0])
    fd = float(solver.tension(d, n_sv=1)[0])
    for _ in range(max_iter):
        if b - a < tol * max(1.0, abs(a)):
            break
        if fc < fd:
            b, d, fd = d, c, fc
            c = b - phi * (b - a)
            fc = float(solver.tension(c, n_sv=1)[0])
        else:
            a, c, fc = c, d, fd
            d = a + phi * (b - a)
            fd = float(solver.tension(d, n_sv=1)[0])
    l_best = c if fc < fd else d
    return l_best, solver.tension(l_best, n_sv=6)


def main():
    print("=== Independent Verification via Strohmaier-Uski Cylinder MPS Solver ===")
    # Test 1: Exact Strohmaier-Uski Bolza FN coordinates (1110.2150 L1334)!
    ell1_su = 2.0 * np.arccosh(3.0 + 2.0 * np.sqrt(2.0))
    ell2_su = 2.0 * np.arccosh(1.0 + np.sqrt(2.0))
    ell3_su = ell2_su
    cyl_bolza = CylinderMPSSolver(ell1_su, 0.5, ell2_su, 0.0, ell3_su, 0.0, N_modes=42)
    print(f"Bolza (SU coords): max |rho| on boundary = {np.max(np.abs(np.concatenate([cyl_bolza.rhoL, cyl_bolza.rhoR]))):.6f}")

    lam1_exact = 3.8388872588421995
    sv_at_exact = cyl_bolza.tension(lam1_exact, n_sv=6)
    print(f"SVs at exact Bolza lambda_1 = {lam1_exact:.16f}:")
    print(f"  {sv_at_exact}")

    lam1_cyl, sv1 = refine_cyl_eig(cyl_bolza, 3.838, 3.840)
    print(f"Refined Bolza lambda_1 (Cylinder MPS): {lam1_cyl:.15f}  (err vs SU = {abs(lam1_cyl - lam1_exact):.3e})")
    print(f"  SVs: {sv1}")

    lam2_cyl, sv2 = refine_cyl_eig(cyl_bolza, 5.352, 5.355)
    print(f"Refined Bolza lambda_2 (Cylinder MPS): {lam2_cyl:.15f}")
    print(f"  SVs: {sv2}")

    # Test 2: Cross-check deformed Q_+ and Q_- surfaces against Octagon MPS!
    # We map our deformed octagons (w=(0,0,t) and v=(0,0,t)) into SU_big FN coordinates
    # AND evaluate their eigenvalues with this 100% independent Cylinder MPS solver!
    from step2_canonical_curves import compute_Oh_on_tangent_space, v4_from_coords, word_matrix, word_length
    from step3_wp_metric import common_orth_foot
    from octagon_mps import build_octagon_geometry, mobius_inv, OctagonMPSSolver
    from identify_bolza_irreps import refine_eigenvalue_vfit

    B_plus, B_minus, _, _ = compute_Oh_on_tangent_space()

    # Exact SU_big pants decomposition words from Step 3:
    #   w1=(1,), w2=(2, -4, -1), w3=(1, 4, -2, -1); h1=(), h2=(2, -3, 2), h3=(1, 2, 1)
    # Note: w3 has length ell1_su = 2 arccosh(3+2sqrt(2)) (twist 1/2), w1 and w2 have ell2_su (twist 0)!
    # So put w3 FIRST as cylinder cuff 1!
    ws_su = [(1, 4, -2, -1), (1,), (2, -4, -1)]
    hs_su = [(1, 2, 1), (), (2, -3, 2)]

    def iota_conj_word(w):
        return tuple(-x for x in w)

    def get_su_fn(q6):
        g_list = build_octagon_geometry(v4_from_coords(q6))["g"]
        Ms = [word_matrix(g_list, w) for w in ws_su]
        ells = [word_length(g_list, w) for w in ws_su]
        # Verify M1 M2 M3 = +-I (wait: w1*w2*w3 = +-I => w3*w1*w2 = +-I!)
        ts = []
        for j in range(3):
            k = (j + 1) % 3
            s_p, _ = common_orth_foot(Ms[j], Ms[k])
            Mh = word_matrix(g_list, hs_su[j])
            Mk_y2 = Mh @ word_matrix(g_list, iota_conj_word(ws_su[k])) @ mobius_inv(Mh)
            s_m, _ = common_orth_foot(Ms[j], Mk_y2)
            # Fractional twist mod 1!
            # Check orientation sign vs Strohmaier-Uski convention at Bolza (t = [0.5, 0, 0]):
            ts.append(((s_m - s_p) / ells[j]) % 1.0)
        return ells[0], ts[0], ells[1], ts[1], ells[2], ts[2]

    print("\n=== Cross-checking Deformed Surfaces: Octagon MPS vs Cylinder MPS ===")
    # Check Bolza FN extraction
    fn_b = get_su_fn(np.zeros(6))
    print(f"Bolza extracted SU FN: ell=({fn_b[0]:.8f}, {fn_b[2]:.8f}, {fn_b[4]:.8f}), t=({fn_b[1]:.8f}, {fn_b[3]:.8f}, {fn_b[5]:.8f})")

    # 1. Deformed Q_+ surface: q6 = 0.02 * e3^+ (raw)
    q_qp = 0.02 * B_plus[:, 2]
    fn_qp = get_su_fn(q_qp)
    print(f"\nDeformed Q_+ surface (0.02 * e3^+): ell=({fn_qp[0]:.6f}, {fn_qp[2]:.6f}, {fn_qp[4]:.6f}), t=({fn_qp[1]:.6f}, {fn_qp[3]:.6f}, {fn_qp[5]:.6f})")
    oct_qp = OctagonMPSSolver(v4_from_coords(q_qp), M=86, n_seg_pts=48)
    cyl_qp = CylinderMPSSolver(*fn_qp, N_modes=42)
    # Compare all 3 split eigenvalues around lam1!
    for label, lo, hi in [("eig 1 (low)", 3.78, 3.80), ("eig 2 (mid)", 3.838, 3.840), ("eig 3 (high)", 3.88, 3.90)]:
        l_oct, _ = refine_eigenvalue_vfit(oct_qp, +1, lo, hi)
        l_cyl, sv_c = refine_cyl_eig(cyl_qp, lo, hi)
        print(f"  {label:12s}: Octagon = {l_oct:.14f}, Cylinder = {l_cyl:.14f}, |diff| = {abs(l_oct - l_cyl):.3e} (SV={sv_c[0]:.2e})")

    # 2. Deformed Q_- surface: q6 = 0.04 * e3^- (raw)
    # Note: check twist orientation sign (+/- ts) on Q_- where twists are nonzero!
    q_qm = 0.04 * B_minus[:, 2]
    fn_qm = get_su_fn(q_qm)
    print(f"\nDeformed Q_- surface (0.04 * e3^-): ell=({fn_qm[0]:.6f}, {fn_qm[2]:.6f}, {fn_qm[4]:.6f}), t=({fn_qm[1]:.6f}, {fn_qm[3]:.6f}, {fn_qm[5]:.6f})")
    oct_qm = OctagonMPSSolver(v4_from_coords(q_qm), M=86, n_seg_pts=48)
    cyl_qm = CylinderMPSSolver(*fn_qm, N_modes=42)
    for label, lo, hi in [("eig 1 (sing)", 3.804, 3.807), ("eig 2,3 (doub)", 3.849, 3.852)]:
        l_oct, _ = refine_eigenvalue_vfit(oct_qm, +1, lo, hi)
        l_cyl, sv_c = refine_cyl_eig(cyl_qm, lo, hi)
        print(f"  {label:14s}: Octagon = {l_oct:.14f}, Cylinder = {l_cyl:.14f}, |diff| = {abs(l_oct - l_cyl):.3e} (SVs={sv_c[:3]})")

    # 3. Also test a deformed S_3-symmetric surface (t_AB = 0.08 on exact WP geodesic in Sigma_{S3}!)
    #    where BOTH lengths and ALL THREE twists are deformed simultaneously!
    #    We can just pass SYM_sys coordinates (ell, t; ell, t; ell, t) directly into CylinderMPSSolver!!
    print("\nTesting SYM_sys Bolza (3 equal systoles) directly in CylinderMPSSolver:")
    # At Bolza, tau/ell mod 1 = 0.67871885... let's extract exact value from SYM_sys!
    ws_sym = [(1,), (2, -3, -1), (1, 3, -2, -1)]
    hs_sym = [(), (1, 4, 1), (1, 2, 1)]
    g0 = build_octagon_geometry(v4_from_coords(np.zeros(6)))["g"]
    Ms_sym = [word_matrix(g0, w) for w in ws_sym]
    ell_sym = word_length(g0, ws_sym[0])
    s_p, _ = common_orth_foot(Ms_sym[0], Ms_sym[1])
    Mk_y2 = word_matrix(g0, iota_conj_word(ws_sym[1]))
    s_m, _ = common_orth_foot(Ms_sym[0], Mk_y2)
    t_sym = ((s_m - s_p) / ell_sym) % 1.0
    print(f"  Bolza SYM_sys: ell = {ell_sym:.12f}, t = {t_sym:.12f}")
    # Check both +t_sym and (0.5 - t_sym) or (1 - t_sym) for twist zero-reference convention!
    for t_cand_name, t_cand in [("t_sym", t_sym), ("1-t_sym", 1.0 - t_sym), ("t_sym+0.5", (t_sym + 0.5) % 1.0), ("0.5-t_sym", (0.5 - t_sym) % 1.0)]:
        cyl_s = CylinderMPSSolver(ell_sym, t_cand, ell_sym, t_cand, ell_sym, t_cand, N_modes=36)
        svs = cyl_s.tension(lam1_exact, n_sv=4)
        print(f"    {t_cand_name:10s} = {t_cand:.8f} -> SVs at Bolza lam1 = {svs}")


if __name__ == "__main__":
    main()
