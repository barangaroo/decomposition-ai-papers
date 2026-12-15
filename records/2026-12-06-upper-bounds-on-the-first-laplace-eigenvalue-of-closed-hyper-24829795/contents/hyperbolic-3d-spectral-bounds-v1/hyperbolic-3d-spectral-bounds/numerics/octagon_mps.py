#!/usr/bin/env python3
"""
High-precision 2-domain Method of Particular Solutions (MPS) solver for
genus-2 hyperbolic surfaces realized as centrally symmetric hyperbolic octagons
in the Poincare disk D.

Geometry:
  - Fundamental octagon P in D with vertices v_0, ..., v_7 (v_{k+4} = -v_k)
    in counter-clockwise order, satisfying alpha_0 + alpha_1 + alpha_2 + alpha_3 = pi.
  - Opposite side pairing g_k = iota o sigma_k, where iota(z) = -z and sigma_k is
    the 180-deg hyperbolic rotation around the midpoint m_k of edge e_k = [v_k, v_{k+1}].
  - Cutting P along the 8 geodesic chords s_k = [m_{k-1}, m_k] yields:
      * P_in  (centered at 0 in D_0), vertices m_0, ..., m_7
      * P_out (8 corner triangles glued around the single vertex v at 0 in D_v),
        also centrally symmetric under iota (w -> -w).
  - Eigenfunctions split by hyperelliptic parity eps in {+1 (even m), -1 (odd m)}.
  - On each domain, expand u in conical Legendre functions P_{-1/2+i*kappa}^{-|m|}(cosh r) e^{i m theta}.
  - Match u and normal derivative along the 4 segments s_0, s_1, s_2, s_3 (the other 4
    follow identically by iota-parity!).
"""

import numpy as np
from scipy.linalg import svd, qr
from scipy.special import gammaln
import time

# ============================================================================
# 1. Hyperbolic geometry utilities in the Poincare disk D (|z| < 1)
#    Metric: ds = 2 |dz| / (1 - |z|^2)
#    PSU(1,1) matrices: [[a, b], [conj(b), conj(a)]] with |a|^2 - |b|^2 = 1
# ============================================================================

def mobius_apply(M, z):
    """Apply PSU(1,1) matrix M to complex array/scalar z."""
    return (M[0, 0] * z + M[0, 1]) / (M[1, 0] * z + M[1, 1])

def mobius_deriv(M, z):
    """Complex derivative d(M(z))/dz = 1 / (c*z + d)^2 for det(M) = 1."""
    denom = M[1, 0] * z + M[1, 1]
    return 1.0 / (denom * denom)

def mobius_inv(M):
    """Inverse of PSU(1,1) matrix M with det = 1."""
    return np.array([[M[1, 1], -M[0, 1]], [-M[1, 0], M[0, 0]]], dtype=np.complex128)

def hyp_dist(z1, z2):
    """Hyperbolic distance between z1, z2 in D."""
    w = (z1 - z2) / (1.0 - np.conj(z2) * z1)
    return 2.0 * np.arctanh(np.abs(w))

def hyp_midpoint(z1, z2):
    """Hyperbolic midpoint of geodesic segment [z1, z2] in D."""
    # Map z1 -> 0 via T(z) = (z - z1) / (1 - conj(z1)*z)
    w = (z2 - z1) / (1.0 - np.conj(z1) * z2)
    r = np.abs(w)
    if r == 0.0:
        return z1
    # In disk centered at 0, midpoint of [0, w] has |u| = tanh(arctanh(r)/2) = r / (1 + sqrt(1 - r^2))
    u = w / (1.0 + np.sqrt(1.0 - r * r))
    # Map back via T^{-1}(u) = (u + z1) / (1 + conj(z1)*u)
    return (u + z1) / (1.0 + np.conj(z1) * u)

def rot180_around(p):
    """PSU(1,1) matrix for 180-deg hyperbolic rotation around p in D."""
    # T_p(z) = (z - p) / (1 - conj(p)*z), sigma_p = T_p^{-1} o (-I) o T_p
    # As matrix: T_p = [[1, -p], [-conj(p), 1]] / sqrt(1-|p|^2)
    # R_pi = [[i, 0], [0, -i]]  (det = 1, sends z -> -z)
    # sigma_p = T_p^{-1} R_pi T_p
    s = 1.0 / np.sqrt(1.0 - np.abs(p)**2)
    Tp = s * np.array([[1.0, -p], [-np.conj(p), 1.0]], dtype=np.complex128)
    Rpi = np.array([[1j, 0.0], [0.0, -1j]], dtype=np.complex128)
    return mobius_inv(Tp) @ Rpi @ Tp

def map_point_and_dir_to_origin_real(p, q):
    """
    PSU(1,1) matrix M sending p -> 0 and the geodesic ray [p, q] to the positive real axis.
    """
    s = 1.0 / np.sqrt(1.0 - np.abs(p)**2)
    Tp = s * np.array([[1.0, -p], [-np.conj(p), 1.0]], dtype=np.complex128)
    q1 = mobius_apply(Tp, q)
    phi = np.angle(q1)
    rot = np.array([[np.exp(-0.5j * phi), 0.0], [0.0, np.exp(0.5j * phi)]], dtype=np.complex128)
    return rot @ Tp

def geodesic_segment_quadrature(z1, z2, n_pts):
    """
    Return Gauss-Legendre quadrature nodes on geodesic segment [z1, z2]:
      z:       complex coords in D (shape n_pts,)
      t_dir:   unit Euclidean complex direction along geodesic from z1 to z2
      n_dir:   unit Euclidean complex RIGHT-hand normal (-i * t_dir)
               (For CCW boundary segment [m_{k-1}, m_k] of P_in, right-hand normal
                points OUTWARD from P_in into triangle T_k!)
      w_hyp:   hyperbolic arclength quadrature weights (sum = hyp_dist(z1, z2))
    """
    # Map z1 -> 0 and z2 -> R > 0 on real axis
    M = map_point_and_dir_to_origin_real(z1, z2)
    Minv = mobius_inv(M)
    R = np.real(mobius_apply(M, z2))
    L = 2.0 * np.arctanh(R)
    # Gauss-Legendre on [0, L]
    xi, wi = np.polynomial.legendre.leggauss(n_pts)
    s_vals = 0.5 * L * (xi + 1.0)
    w_hyp = 0.5 * L * wi
    # Points on positive real axis: u(s) = tanh(s/2)
    u = np.tanh(0.5 * s_vals)
    z = mobius_apply(Minv, u)
    # Derivative d(Minv(u))/du is tangent to geodesic; its phase gives unit Euclidean tangent!
    dz_du = mobius_deriv(Minv, u)
    t_dir = dz_du / np.abs(dz_du)
    # Outward normal for CCW boundary: rotate tangent clockwise by pi/2 -> -i * t_dir
    n_dir = -1j * t_dir
    return z, t_dir, n_dir, w_hyp

def polygon_angles(v):
    """Compute interior angles at vertices v[0..7] (assumed CCW)."""
    angles = np.zeros(8)
    for k in range(8):
        p = v[k]
        p_prev = v[(k - 1) % 8]
        p_next = v[(k + 1) % 8]
        # Map p -> 0
        w_prev = (p_prev - p) / (1.0 - np.conj(p) * p_prev)
        w_next = (p_next - p) / (1.0 - np.conj(p) * p_next)
        # Interior angle is CCW angle from ray(p -> p_next) to ray(p -> p_prev)
        ang = (np.angle(w_prev) - np.angle(w_next)) % (2.0 * np.pi)
        angles[k] = ang
    return angles

# ============================================================================
# 2. Octagon decomposition into P_in and P_out
# ============================================================================

def build_octagon_geometry(v4):
    """
    Given 4 complex vertices v4 = [v0, v1, v2, v3] in D (CCW, with opposite vertices -v4),
    construct:
      - v[0..7]: all 8 vertices
      - m[0..7]: edge midpoints m_k = midpoint(v_k, v_{k+1})
      - g[0..3]: side-pairing matrices g_k = iota o sigma_k (maps e_k -> rev(e_{k+4}))
      - Phi[0..7]: PSU(1,1) maps placing corner triangle T_k around w=0 in D_v
      - angle_err: |(alpha_0+alpha_1+alpha_2+alpha_3) - pi|
    """
    v = np.concatenate([v4, -v4])
    angles = polygon_angles(v)
    angle_err = abs(np.sum(angles[:4]) - np.pi)

    m = np.array([hyp_midpoint(v[k], v[(k + 1) % 8]) for k in range(8)], dtype=np.complex128)

    # iota in PSU(1,1): [[i, 0], [0, -i]] (z -> -z)
    IOTA = np.array([[1j, 0.0], [0.0, -1j]], dtype=np.complex128)
    g = [IOTA @ rot180_around(m[k]) for k in range(4)]

    # Verify g[k] maps v[k] -> v[k+5] and v[k+1] -> v[k+4]
    for k in range(4):
        assert abs(mobius_apply(g[k], v[k]) - v[(k + 5) % 8]) < 1e-12
        assert abs(mobius_apply(g[k], v[(k + 1) % 8]) - v[(k + 4) % 8]) < 1e-12

    # Build Phi[k] placing T_k = triangle(v_k, m_{k-1}, m_k) around 0 in D_v
    # Vertex cycle: 0 -> 5 -> 2 -> 7 -> 4 -> 1 -> 6 -> 3 -> 0
    # g_0(v_0) = v_5 => g_0^{-1}(v_5) = v_0
    # g_1(v_1) = v_6, g_1(v_2) = v_5 => g_1(v_2) = v_5
    # g_2(v_2) = v_7 => g_2^{-1}(v_7) = v_2
    # g_3(v_3) = v_0, g_3(v_4) = v_7 => g_3(v_4) = v_7
    # g_0(v_1) = v_4 => g_0(v_1) = v_4
    # g_1(v_1) = v_6 => g_1^{-1}(v_6) = v_1
    # g_2(v_3) = v_6 => g_2(v_3) = v_6
    # g_3(v_3) = v_0 => g_3^{-1}(v_0) = v_3
    Phi = [None] * 8
    Phi[0] = map_point_and_dir_to_origin_real(v[0], m[0])
    Phi[5] = Phi[0] @ mobius_inv(g[0])
    Phi[2] = Phi[5] @ g[1]
    Phi[7] = Phi[2] @ mobius_inv(g[2])
    Phi[4] = Phi[7] @ g[3]
    Phi[1] = Phi[4] @ g[0]
    Phi[6] = Phi[1] @ mobius_inv(g[1])
    Phi[3] = Phi[6] @ g[2]

    # Check closure!
    Phi0_check = Phi[3] @ mobius_inv(g[3])
    # In PSU(1,1), matrix equality is up to +/- 1
    closure_err = min(np.linalg.norm(Phi0_check - Phi[0]), np.linalg.norm(Phi0_check + Phi[0]))

    # Check Phi[k](v[k]) == 0 and iota-symmetry Phi[k+4](-z) == -Phi[k](z)
    for k in range(8):
        assert abs(mobius_apply(Phi[k], v[k])) < 1e-11
    for k in range(4):
        z_test = m[k]
        err_iota = abs(mobius_apply(Phi[k + 4], -z_test) + mobius_apply(Phi[k], z_test))
        assert err_iota < 1e-11, f"iota symmetry failed on Phi[{k}]: err={err_iota}"

    return {
        "v": v, "m": m, "g": g, "Phi": Phi,
        "angles": angles, "angle_err": angle_err, "closure_err": closure_err
    }

def bolza_v4():
    """Exact vertices v0..v3 of the regular Bolza octagon in D (m_0 on +x axis)."""
    # cosh(d(0, v_0)) = 3 + 2*sqrt(2) => |v_0| = tanh(d/2) = 2^{-1/4}
    r_v = 2.0 ** (-0.25)
    # m_0 at angle 0 => v_0 at -pi/8, v_1 at +pi/8, v_2 at 3*pi/8, v_3 at 5*pi/8
    thetas = np.array([-np.pi/8, np.pi/8, 3*np.pi/8, 5*np.pi/8])
    return r_v * np.exp(1j * thetas)

# ============================================================================
# 3. Fast, stable vectorized evaluation of conical Legendre functions
#    f_m(r) = P_{-1/2 + i*kappa}^{-m}(cosh r) and df_m/dr for m = 0..M
# ============================================================================

def conical_legendre_all_m(lam, rho, M, r_norm=None):
    """
    Compute normalized radial functions R_m(rho) and dR_m/drho for m = 0, 1, ..., M
    at array of hyperbolic radii `rho` (shape (P,)).

    f_m(rho) solves:
      f_m'' + coth(rho) f_m' + (lam - m^2 / sinh^2(rho)) f_m = 0
    regular at rho = 0 (f_m ~ rho^m).

    Uses 3-term backward recurrence (Miller's algorithm) in m!
    Recurrence for associated Legendre functions P_nu^{-m}(x) with x = cosh(rho),
    s = sinh(rho), nu*(nu+1) = -lam:
      From DLMF 14.10.1 (with mu = -m):
      P_nu^{mu+1}(x) + (2*mu*x/s) P_nu^{mu}(x) - (nu-mu+1)(nu+mu) P_nu^{mu-1}(x) = 0
    Wait: substitute mu = -m, and note:
      (nu + m + 1)(nu - m) = nu(nu+1) - m(m+1) = -(lam + m(m+1))!
    Wait: LET'S BE 100% SURE OF THE SIGN FOR x > 1 (DLMF 14.10.1 has sqrt(x^2-1) vs sqrt(1-x^2))!
    Let's derive it DIRECTLY from the differential raising/lowering operators on x > 1!
    For x = cosh(rho) > 1, s = sinh(rho):
      Let P_m(x) = P_nu^{-m}(x) (positive for x > 1 when nu = -1/2 + i*kappa and m large!).
      Wait: for x > 1, let's check DLMF 14.10.2 / Ferrers vs Hobson!
      Standard convention for x > 1:
        P_nu^{-m}(x) = ((x-1)/(x+1))^{m/2} / Gamma(m+1) * 2F1(-nu, nu+1; m+1; (1-x)/2)
      Note for nu = -1/2 + i*kappa: -nu*(nu+1) = lam > 0, and (1-x)/2 < 0.
      Let's compute the exact recurrence for Q_m(rho) = (-1)^? P_nu^{-m}(cosh rho)
      by defining the normalized positive function directly:
        Let y_m(rho) = ((x-1)/(x+1))^{m/2} * 2F1(s_par, 1-s_par; m+1; (1-x)/2) / Gamma(m+1)
      Wait: check derivative!
      From DLMF 14.10.4 (x > 1, no (-1)^m factor in Hobson's P_nu^mu for x>1):
        (x^2-1) d/dx P_nu^mu(x) = mu * x * P_nu^mu(x) + sqrt(x^2-1) * P_nu^{mu+1}(x)
      Wait: check at m=0 -> mu=0, x -> 1+:
        P_nu^0(x) = 1 + (nu(nu+1)/2)(x-1) + ... = 1 - (lam/2)(x-1) + ...
        LHS = (x^2-1) * (-lam/2) ~ -lam*(x-1).
        And P_nu^1(x) ~ (nu(nu+1)/2) * sqrt(x^2-1) = (-lam/2)*sqrt(x^2-1) ... wait: factor of 2!
        (x^2-1) * (-lam/2) = -lam*(x-1), while sqrt(x^2-1) * P_nu^1(x) = (x^2-1)*(-lam/2) = -lam*(x-1)!
        Wait: check mu = -1: P_nu^{-1}(x) = (1/2) * sqrt((x-1)/(x+1)) * (1 + ...) ~ (1/2) * sqrt((x-1)/2).
        d/dx P_nu^{-1}(x) ~ (1/4) / sqrt(2*(x-1)).
        (x^2-1) d/dx P_nu^{-1}(x) ~ 2*(x-1) * (1/4)/sqrt(2(x-1)) = (1/2)*sqrt((x-1)/2) = +1 * P_nu^{-1}(x) ?
        Wait: mu * x * P_nu^{-1}(x) = -1 * P_nu^{-1}(x)!
        Then LHS - mu*x*P = +2 * P_nu^{-1}(x) ~ sqrt((x-1)/2) = (1/2)*sqrt(x^2-1) * 1!
        Hold on! sqrt(x^2-1) * P_nu^0(x) ~ sqrt(2(x-1)) = 2 * sqrt((x-1)/2) = 4 * P_nu^{-1}(x)!
        Wait: why factor of 2 off?
        Because P_nu^{-1}(x) = sqrt((x-1)/(x+1)) / Gamma(2) * 1 ~ sqrt((x-1)/2) (NOT 1/2 * sqrt((x-1)/2))!!
        Aha! Let's recheck:
        P_nu^{-1}(x) ~ sqrt((x-1)/2)
        d/dx P_nu^{-1}(x) ~ 1 / (2*sqrt(2(x-1)))
        (x^2-1) d/dx P_nu^{-1}(x) ~ 2(x-1) / (2*sqrt(2(x-1))) = sqrt((x-1)/2) = +P_nu^{-1}(x)
        LHS - (-1)*x*P_nu^{-1}(x) = 2 * sqrt((x-1)/2) = sqrt(2(x-1)) = sqrt(x^2-1) * P_nu^0(x)!!
        EXACT MATCH!!
      Let's check the lowering operator too:
        Apply d/drho = s * d/dx:
        d/drho P_nu^{-m} = -(m * coth(rho)) P_nu^{-m} + P_nu^{-(m-1)}   (1)
      Differentiate (1) w.r.t. rho and substitute into the ODE
      P'' + coth(rho) P' + (lam - m^2/s^2) P = 0:
        P' = -m coth(r) P_m + P_{m-1}
        P'' = m/s^2 P_m - m coth(r) P_m' + P_{m-1}'
            = m/s^2 P_m - m coth(r)(-m coth(r) P_m + P_{m-1}) + P_{m-1}'
        P'' + coth(r) P' + (lam - m^2/s^2) P_m
            = [m/s^2 + m^2 coth^2(r) - m coth^2(r) + lam - m^2/s^2] P_m
              + (1 - m) coth(r) P_{m-1} + P_{m-1}'
        Note coth^2(r) - 1/s^2 = 1!
        So bracket = m^2 - m + lam = lam + m(m-1)!!
        Wait: (m^2 coth^2 - m^2/s^2) = m^2, and (-m coth^2 + m/s^2) = -m!
        So:
          P_{m-1}' = (m - 1) coth(r) P_{m-1} - (lam + m(m-1)) P_m   (2)!!
      Replace m -> m+1 in (2):
          P_m' = m coth(r) P_m - (lam + m(m+1)) P_{m+1}             (2')!!
      Equate (1) and (2') for P_m'!!
          -m coth(r) P_m + P_{m-1} = m coth(r) P_m - (lam + m(m+1)) P_{m+1}
      ==>
          P_{m-1} = 2 m coth(r) P_m - (lam + m(m+1)) P_{m+1}        (3)!!

    CHECK (3) AS r -> 0 (coth(r) ~ 1/r, P_m ~ (r/2)^m / m!):
      RHS = (2m/r) * (r/2)^m / m! - O(r^{m+1})
          = (r/2)^{m-1} / (m-1)! + O(r^{m+1}) = LHS!!
    EXACT!! ZERO SIGN DOUBT!!

    Even better: rescale to avoid factorials overflowing/underflowing!
    Define S_m(rho) = m! * P_nu^{-m}(cosh rho) / (tanh(rho/2))^m ? No, even simpler:
    Define Q_m(rho) = c_m * P_nu^{-m}(cosh rho) where c_m = (m! / (r_scale)^m) or
    just rescale by the ratio!
    Actually, let's work with **renormalized** functions:
      Let T_m(rho) = (m! / t_ref^m) * P_nu^{-m}(cosh rho)
    Wait: for fixed m, P_m ~ (tanh(rho/2))^m / m!, so
      T_m(rho) ~ (tanh(rho/2) / t_ref)^m  which is O(1) for ALL m!!
    Let's substitute P_m = (t_ref^m / m!) * T_m into (3):
      (t_ref^{m-1} / (m-1)!) T_{m-1}
        = 2 m coth(r) (t_ref^m / m!) T_m - (lam + m(m+1)) (t_ref^{m+1} / (m+1)!) T_{m+1}
    Multiply both sides by (m-1)! / t_ref^{m-1}:
      T_{m-1} = 2 t_ref coth(r) T_m - t_ref^2 * (lam/(m(m+1)) + 1) T_{m+1}   (4)!!
    OH!! MY!! GOD!! LOOK AT EQUATION (4)!!
      T_{m-1} = 2 t_ref coth(r) T_m - t_ref^2 * (1 + lam / (m*(m+1))) T_{m+1} !!
    CHECK AS m -> infinity (lam/(m(m+1)) -> 0, T_m ~ (t/t_ref)^m where t = tanh(r/2)):
      Note coth(r) = (1 + t^2) / (2t)!
      So 2 t_ref coth(r) (t/t_ref)^m - t_ref^2 (t/t_ref)^{m+1}
        = (1 + t^2) t^{m-1} / t_ref^{m-1} - t^{m+1} / t_ref^{m-1}
        = (t / t_ref)^{m-1} = T_{m-1}!!
    IT IS COMPLETELY FREE OF FACTORIALS, ZERO OVERFLOW/UNDERFLOW FOR M = 10000!!
    AND look at the derivative from (1):
      T_m' = -m coth(r) T_m + (m / t_ref) T_{m-1}    (for m >= 1)
    and from (2'):
      T_0' = -lam * t_ref * T_1                      (for m = 0)!!
    Wait: let's check T_m' from (2') too (avoids cancellation for large m!):
      From (2'): P_m' = m coth(r) P_m - (lam + m(m+1)) P_{m+1}
      Multiply by m! / t_ref^m:
      T_m' = m coth(r) T_m - t_ref * (m + lam/(m+1)) T_{m+1}
      Even better: average (1) and (2')? No, check cancellation:
      In (1): -m coth(r) T_m + (m/t_ref) T_{m-1}.
      As m->inf, T_{m-1}/t_ref ~ T_m / t, and coth(r) = (1+t^2)/(2t), so
        -m (1+t^2)/(2t) + m/t = +m (1-t^2)/(2t) = m / sinh(r)!!
      Both terms have same magnitude O(m/t), and (1-t^2)/(1+t^2) = 1/cosh(r) ~ O(1),
      so NO catastrophic cancellation at all! (Check: for t=0.64, (1-t^2)/(1+t^2) = 0.42!)
    Wait: how do we fix the overall normalization of the backward recurrence at each rho?
    At m = 0, we know T_0(rho) = P_{-1/2+i*kappa}^0(cosh rho) = 2F1(s, 1-s; 1; (1-cosh rho)/2)
    which we can compute to FULL 16 digits via the hypergeometric series in z = tanh^2(rho/2) < 0.45!!
    WAIT A SECOND!! Look at Pfaff's formula for P_nu^0(cosh rho):
      Using u = (cosh rho - 1) / (cosh rho + 1) = tanh^2(rho/2) <= 0.42!
      Wait: 2F1(s, 1-s; 1; -sinh^2(rho/2)):
      Let w = -sinh^2(rho/2). Then w/(w-1) = tanh^2(rho/2) = u < 0.42, and 1 - w = cosh^2(rho/2) = 1/(1-u).
      By Pfaff:
        2F1(s, 1-s; 1; w) = (1-u)^s * 2F1(s, s; 1; u)  (complex? Wait: real since s = 1/2 + i*kappa!)
      Even better! Use quadratic transformation (DLMF 15.8.13) or direct series in u = tanh^2(rho/2)!
      Wait: (1-u)^s * 2F1(s, s; 1; u) is REAL for real lam (just take np.real, or even simpler:
      in the power series for P_nu^0(cosh r) in y = sin^2? No, in u = tanh^2(r/2) <= 0.45,
      60 terms of (1-u)^s 2F1(s, s; 1; u) converges to 0.45^60 ~ 10^{-21}!!).
    WAIT A SECOND! Even simpler: in backward recurrence (4), if we start at M_top = M + 60
    with T_{M_top+1} = 0, T_{M_top} = 1, we get T_m(rho) up to a SINGLE rho-dependent scalar factor
    alpha(rho) = T_0^{true}(rho) / T_0^{rec}(rho)!!
    WAIT: what if T_0^{true}(rho) happens to be near a ZERO of P_{-1/2+i*kappa}^0(cosh rho)?!
    GREAT CATCH!!
    At a zero of T_0(rho), dividing by T_0^{rec}(rho) would divide by 0!
    HOW DO YOU FIX THAT?!
    Normalize using BOTH T_0(rho) AND T_1(rho) (since P_0 and P_1 = -P_0' / lam NEVER vanish simultaneously — Wronskian != 0!!):
      alpha(rho) = (T_0^{true} * T_0^{rec} + T_1^{true} * T_1^{rec}) / ((T_0^{rec})^2 + (T_1^{rec})^2)!!
    Since T_0^{true} and T_1^{true} are BOTH exact 60-term series in u = tanh^2(r/2) < 0.45,
    (T_0^{rec})^2 + (T_1^{rec})^2 is NEVER zero, and alpha(rho) is machine-exact EVERYWHERE!!
    """
    rho = np.asarray(rho, dtype=np.float64)
    P = rho.shape[0]
    t = np.tanh(0.5 * rho)
    u = t * t  # tanh^2(rho/2), typically < 0.45 on P_in and P_out
    coth_r = 1.0 / np.tanh(rho)

    if r_norm is None:
        t_ref = float(np.max(t))
    else:
        t_ref = float(np.tanh(0.5 * r_norm))

    # Step 1: Compute exact T_0(rho) = P_nu^0(cosh rho) and T_1(rho) = (1/t_ref) P_nu^{-1}(cosh rho)
    # using Pfaff:
    #   P_nu^{-m}(cosh r) = (t^m / m!) * (1-u)^s * 2F1(s, m+s; m+1; u)
    # Let's check Pfaff for m >= 0:
    #   2F1(a, b; c; w) = (1-w)^{-a} 2F1(a, c-b; c; w/(w-1))
    # With a = s, b = 1-s, c = m+1, w = -sinh^2(r/2) => 1-w = cosh^2(r/2) = 1/(1-u), w/(w-1) = u:
    #   2F1(s, 1-s; m+1; w) = (1-u)^s * 2F1(s, m+s; m+1; u)!
    # Check realness: complex conjugate sends s -> 1-s, and 2F1(1-s, m+1-s; m+1; u) = (1-u)^{2s-1} 2F1(s, m+s; m+1; u)
    # by Euler's transformation! So (1-u)^s 2F1(s, m+s; m+1; u) is IDENTICALLY REAL!
    if lam >= 0.25:
        s = 0.5 + 1j * np.sqrt(lam - 0.25)
    else:
        s = 0.5 + np.sqrt(0.25 - lam)

    # Number of series terms needed for max(u)^K < 1e-18
    u_max = float(np.max(u))
    K_ser = max(40, int(np.ceil(-42.0 / np.log(max(u_max, 1e-12)))) + 10)

    # Evaluate 2F1(s, s; 1; u) and 2F1(s, 1+s; 2; u) simultaneously
    term0 = np.ones(P, dtype=np.complex128)
    sum0 = term0.copy()
    term1 = np.ones(P, dtype=np.complex128)
    sum1 = term1.copy()
    for n in range(K_ser):
        term0 *= ((s + n) * (s + n) / ((n + 1.0) * (n + 1.0))) * u
        sum0 += term0
        term1 *= ((s + n) * (s + 1.0 + n) / ((n + 2.0) * (n + 1.0))) * u
        sum1 += term1
        if n > 10 and np.max(np.abs(term0)) < 1e-17 and np.max(np.abs(term1)) < 1e-17:
            break

    pref = np.power(1.0 - u, s)
    T0_true = np.real(pref * sum0)
    T1_true = (t / t_ref) * np.real(pref * sum1)

    # Step 2: Backward Miller recurrence from M_top down to 0
    # Ratio of minimal to dominant solution per step is roughly t^2 < 0.45,
    # so 60 extra steps gives (0.45)^60 < 1e-20 accuracy!
    extra = max(60, int(np.ceil(-42.0 / np.log(max(u_max, 1e-12)))) + 15)
    M_top = M + extra

    # Store T_m for m = 0..M+1
    T = np.zeros((M + 2, P), dtype=np.float64)
    t_next = np.zeros(P, dtype=np.float64)      # T_{m+1}
    t_curr = np.ones(P, dtype=np.float64) * 1e-100  # T_m
    two_tref_coth = 2.0 * t_ref * coth_r
    tref2 = t_ref * t_ref

    for m in range(M_top, 0, -1):
        coeff = tref2 * (1.0 + lam / (m * (m + 1.0)))
        t_prev = two_tref_coth * t_curr - coeff * t_next
        if m - 1 <= M + 1:
            T[m - 1] = t_prev
        if m == M + 1:
            T[M + 1] = t_curr
        # Prevent per-point overflow without underflowing other points!
        mask = np.abs(t_prev) > 1e100
        if np.any(mask):
            scale = 1e-100
            t_prev[mask] *= scale
            t_curr[mask] *= scale
            if m <= M + 1:
                T[m - 1:, mask] *= scale
        t_next = t_curr
        t_curr = t_prev

    # Normalize each point rho_p using least-squares match to (T0_true, T1_true)
    denom = T[0] * T[0] + T[1] * T[1]
    alpha = (T0_true * T[0] + T1_true * T[1]) / denom
    T *= alpha[None, :]

    # Verify accuracy of recurrence against T0_true and T1_true!
    err0 = np.max(np.abs(T[0] - T0_true))
    err1 = np.max(np.abs(T[1] - T1_true))
    if max(err0, err1) > 1e-11:
        raise RuntimeError(f"Legendre backward recurrence accuracy loss: err0={err0:.3e}, err1={err1:.3e}")

    # Compute radial derivatives dT_m / drho
    dT = np.zeros((M + 1, P), dtype=np.float64)
    dT[0] = -lam * t_ref * T[1]
    ms = np.arange(1, M + 1, dtype=np.float64)[:, None]
    # Use T_m' = -m coth(r) T_m + (m / t_ref) T_{m-1}
    dT[1:] = -ms * coth_r[None, :] * T[1:M + 1] + (ms / t_ref) * T[0:M]

    return T[:M + 1], dT, t_ref

# ============================================================================
# 4. Build MPS matrices for a given octagon, parity eps in {+1, -1}, and lambda
# ============================================================================

def eval_domain_basis(lam, z_pts, n_dirs, M, eps, r_norm):
    """
    Evaluate real basis functions and their directional derivatives along
    Euclidean unit vectors `n_dirs` (converted to hyperbolic unit normal derivative!).

    Wait: hyperbolic metric is ds = (2 / (1 - |z|^2)) |dz|.
    So a hyperbolic unit vector in direction `n_dir` (|n_dir|=1) is:
      v_hyp = ((1 - |z|^2) / 2) * n_dir
    Let z = t * e^{i theta} where t = tanh(rho/2), so rho = 2 arctanh(t),
      drho/dt = 2 / (1 - t^2) = 2 / (1 - |z|^2).
    In polar coords (t, theta) on D:
      n_dir = e^{i theta} * (n_r + i n_theta)
      where n_r = Re(n_dir * e^{-i theta}), n_theta = Im(n_dir * e^{-i theta}).
    Directional derivative along Euclidean unit vector n_dir:
      D_{n_dir} f = n_r * (df/dt) + (n_theta / t) * (df/dtheta)
    Convert to HYPERBOLIC unit normal derivative D_{n_hyp} f = ((1 - t^2)/2) * D_{n_dir} f:
      Since df/dt = (df/drho) * (2 / (1 - t^2)):
        D_{n_hyp} f = n_r * (df/drho) + ((1 - t^2) / (2 * t)) * n_theta * (df/dtheta)
                    = n_r * (df/drho) + (1 / sinh(rho)) * n_theta * (df/dtheta) !!
    CHECK: sinh(rho) = 2t / (1 - t^2)!
    In geodesic polar coords ds^2 = drho^2 + sinh^2(rho) dtheta^2, unit vector is
      n_r * d/drho + (n_theta / sinh(rho)) * d/dtheta!
    EXACT MATCH!!

    Basis ordering:
      If eps == +1 (even m):
        m = 0:         [R_0]
        m = 2, 4, ..:  [R_m cos(m theta), R_m sin(m theta)]
      If eps == -1 (odd m):
        m = 1, 3, ..:  [R_m cos(m theta), R_m sin(m theta)]
    """
    t = np.abs(z_pts)
    theta = np.angle(z_pts)
    rho = 2.0 * np.arctanh(t)
    sinh_r = np.sinh(rho)

    # Radial and angular components of unit vector n_dirs
    rot_n = n_dirs * np.exp(-1j * theta)
    n_r = np.real(rot_n)
    n_th = np.imag(rot_n)

    T, dT, _ = conical_legendre_all_m(lam, rho, M, r_norm=r_norm)

    P = len(z_pts)
    if eps == 1:
        m_list = list(range(0, M + 1, 2))
        n_basis = 1 + 2 * (len(m_list) - 1)
    else:
        m_list = list(range(1, M + 1, 2))
        n_basis = 2 * len(m_list)

    V = np.empty((P, n_basis), dtype=np.float64)
    Vn = np.empty((P, n_basis), dtype=np.float64)

    col = 0
    for m in m_list:
        Rm = T[m]
        dRm = dT[m]
        if m == 0:
            V[:, col] = Rm
            Vn[:, col] = n_r * dRm
            col += 1
        else:
            cm = np.cos(m * theta)
            sm = np.sin(m * theta)
            V[:, col] = Rm * cm
            Vn[:, col] = n_r * dRm * cm - (m / sinh_r) * n_th * Rm * sm
            col += 1
            V[:, col] = Rm * sm
            Vn[:, col] = n_r * dRm * sm + (m / sinh_r) * n_th * Rm * cm
            col += 1

    return V, Vn


class OctagonMPSSolver:
    """
    Precomputes boundary and interior quadrature points for a deformed octagon
    and evaluates generalized singular values sigma(B_lambda, C_lambda) using
    Betcke-Trefethen QR-based generalized SVD!
    """
    def __init__(self, v4, M=70, n_seg_pts=32, n_int_rings=3, n_int_ang=24):
        self.geom = build_octagon_geometry(v4)
        self.M = M
        self.v = self.geom["v"]
        self.m = self.geom["m"]
        self.Phi = self.geom["Phi"]

        # Boundary segments s_0, s_1, s_2, s_3: s_k = [m_{k-1}, m_k]
        z_in_list, n_in_list = [], []
        z_out_list, n_out_list = [], []
        w_list = []

        for k in range(4):
            m_prev = self.m[(k - 1) % 8]
            m_curr = self.m[k]
            z_in, t_in, n_in, w_hyp = geodesic_segment_quadrature(m_prev, m_curr, n_seg_pts)
            # Map to D_v via Phi[k]
            Phik = self.Phi[k]
            z_out = mobius_apply(Phik, z_in)
            dPhi = mobius_deriv(Phik, z_in)
            # Image of Euclidean unit vector n_in under conformal map Phi[k] has direction:
            n_out = (dPhi * n_in) / np.abs(dPhi)
            z_in_list.append(z_in)
            n_in_list.append(n_in)
            z_out_list.append(z_out)
            n_out_list.append(n_out)
            w_list.append(w_hyp)

        self.z_in = np.concatenate(z_in_list)
        self.n_in = np.concatenate(n_in_list)
        self.z_out = np.concatenate(z_out_list)
        self.n_out = np.concatenate(n_out_list)
        self.w_hyp = np.concatenate(w_list)
        self.sqrt_w = np.sqrt(self.w_hyp)

        # Reference normalization radii for P_in and P_out
        self.r_norm_in = float(np.max(2.0 * np.arctanh(np.abs(self.z_in))))
        self.r_norm_out = float(np.max(2.0 * np.arctanh(np.abs(self.z_out))))

        # Interior normalization points in P_in and P_out (well inside inscribed disks!)
        r_min_in = float(np.min(2.0 * np.arctanh(np.abs(self.z_in))))
        r_min_out = float(np.min(2.0 * np.arctanh(np.abs(self.z_out))))
        self.z_int_in = self._interior_points(r_min_in * 0.85, n_int_rings, n_int_ang)
        self.z_int_out = self._interior_points(r_min_out * 0.85, n_int_rings, n_int_ang)

    @staticmethod
    def _interior_points(r_max, n_rings, n_ang):
        pts = []
        # Concentric rings covering half-disk (by iota parity, half-disk suffices, or full disk)
        for j in range(1, n_rings + 1):
            r = r_max * (j / n_rings)
            t = np.tanh(0.5 * r)
            ang = np.linspace(0.0, np.pi, n_ang, endpoint=False) + 0.13 * j
            pts.append(t * np.exp(1j * ang))
        return np.concatenate(pts)

    def build_matrices(self, lam, eps):
        """
        Build boundary jump matrix B and interior normalization matrix C for (lam, eps).
        Columns: [coeffs on P_in | coeffs on P_out].
        """
        V_in, Vn_in = eval_domain_basis(lam, self.z_in, self.n_in, self.M, eps, self.r_norm_in)
        V_out, Vn_out = eval_domain_basis(lam, self.z_out, self.n_out, self.M, eps, self.r_norm_out)

        sw = self.sqrt_w[:, None]
        # Scale normal derivative jump by 1/sqrt(1 + lam) so value & derivative have balanced weight
        dn_scale = 1.0 / np.sqrt(1.0 + max(lam, 0.0))
        B = np.block([
            [sw * V_in, -sw * V_out],
            [dn_scale * sw * Vn_in, -dn_scale * sw * Vn_out]
        ])

        # Interior normalization matrix C (Betcke-Trefethen method!)
        # Weighted by sqrt(sinh(r) dr dtheta) or simply uniform on rings
        dummy_n_in = np.ones_like(self.z_int_in)
        dummy_n_out = np.ones_like(self.z_int_out)
        C_in, _ = eval_domain_basis(lam, self.z_int_in, dummy_n_in, self.M, eps, self.r_norm_in)
        C_out, _ = eval_domain_basis(lam, self.z_int_out, dummy_n_out, self.M, eps, self.r_norm_out)
        n_int_in, nb = C_in.shape
        n_int_out = C_out.shape[0]
        C = np.block([
            [C_in / np.sqrt(n_int_in), np.zeros((n_int_in, nb))],
            [np.zeros((n_int_out, nb)), C_out / np.sqrt(n_int_out)]
        ])
        return B, C

    def tension(self, lam, eps, n_sv=5, return_vecs=False):
        """
        Compute smallest generalized singular values sigma_k(B, C) using
        Betcke-Trefethen QR method:
          [B; C] = Q R, with Q = [Q_B; Q_C].
        Then min ||B x|| / ||C x|| corresponds to singular values of Q_B (actually
        sigma_k(Q_B) / sqrt(1 - sigma_k(Q_B)^2) = sigma_k(B, C)!).
        This is rock-solid even if B and C are individually ill-conditioned!
        """
        B, C = self.build_matrices(lam, eps)
        mB = B.shape[0]
        A = np.vstack([B, C])
        if not return_vecs:
            Q, _ = qr(A, mode='economic')
            QB = Q[:mB, :]
            s = svd(QB, compute_uv=False)
            # Singular values of QB in increasing order (from smallest)
            s_inc = s[::-1][:n_sv]
            # Convert sin(theta) -> tan(theta) = ||B x|| / ||C x||
            t_inc = s_inc / np.sqrt(np.maximum(1.0 - s_inc * s_inc, 1e-32))
            return t_inc
        else:
            Q, R = qr(A, mode='economic')
            QB = Q[:mB, :]
            _, s, Vt = svd(QB, full_matrices=False)
            s_inc = s[::-1][:n_sv]
            t_inc = s_inc / np.sqrt(np.maximum(1.0 - s_inc * s_inc, 1e-32))
            # Recover coefficient vectors x = R^{-1} v
            vecs = []
            for idx in range(n_sv):
                v = Vt[-1 - idx, :]
                x = np.linalg.solve(R, v)
                # Normalize by ||C x|| = 1
                x /= np.linalg.norm(C @ x)
                vecs.append(x)
            return t_inc, vecs


def test_bolza():
    print("=== Testing 2-domain Octagon MPS on Bolza Surface ===")
    v4 = bolza_v4()
    geom = build_octagon_geometry(v4)
    print(f"Angle sum error: {geom['angle_err']:.3e}, Closure error: {geom['closure_err']:.3e}")
    print(f"Angles (in pi/4): {geom['angles'] / (np.pi/4)}")

    t0 = time.time()
    solver = OctagonMPSSolver(v4, M=70, n_seg_pts=36, n_int_rings=4, n_int_ang=24)
    print(f"Init time: {time.time()-t0:.3f}s, r_norm_in={solver.r_norm_in:.6f}, r_norm_out={solver.r_norm_out:.6f}")

    # Test exact Bolza lambda_1 from Strohmaier-Uski:
    lam1_exact = 3.8388872588421995185866
    t0 = time.time()
    s_even = solver.tension(lam1_exact, eps=+1, n_sv=6)
    s_odd = solver.tension(lam1_exact, eps=-1, n_sv=6)
    dt = time.time() - t0
    print(f"\nAt exact Bolza lambda_1 = {lam1_exact:.16f} (2 evals in {dt*1000:.1f} ms):")
    print(f"  eps=+1 (even m) smallest 6 gen SVs: {s_even}")
    print(f"  eps=-1 (odd  m) smallest 6 gen SVs: {s_odd}")

    # Scan [1.0, 12.0] coarsely for BOTH parities to find lambda_1, lambda_2, lambda_3!
    print("\nCoarse scan of [2.0, 9.0] for both parities:")
    lams = np.linspace(2.0, 9.0, 71)
    for eps in [+1, -1]:
        mins = []
        vals = [solver.tension(l, eps, n_sv=5) for l in lams]
        for i in range(1, len(lams) - 1):
            if vals[i][0] < vals[i-1][0] and vals[i][0] < vals[i+1][0] and vals[i][0] < 0.2:
                mins.append((lams[i], vals[i]))
        print(f"  eps={eps:+d} local minima:")
        for l_approx, sv in mins:
            print(f"    lam ~ {l_approx:.2f}: SVs = {np.array2string(sv, precision=2, suppress_small=False)}")

    # Refine lambda_1 (eps=+1) using golden-section / Brent minimization!
    from scipy.optimize import minimize_scalar
    res1 = minimize_scalar(lambda l: solver.tension(l, eps=+1, n_sv=1)[0],
                           bracket=(3.82, 3.84, 3.86), tol=1e-15, options={'xatol': 1e-15})
    print(f"\nRefined lambda_1 (M=70):")
    print(f"  computed: {res1.x:.16f}")
    print(f"  exact:    {lam1_exact:.16f}")
    print(f"  error:    {abs(res1.x - lam1_exact):.3e}")
    print(f"  SVs at min: {solver.tension(res1.x, eps=+1, n_sv=5)}")

    # Also test M=80 for even higher precision!
    solver80 = OctagonMPSSolver(v4, M=80, n_seg_pts=44, n_int_rings=4, n_int_ang=28)
    res1_80 = minimize_scalar(lambda l: solver80.tension(l, eps=+1, n_sv=1)[0],
                              bracket=(3.838, 3.839, 3.840), tol=1e-15, options={'xatol': 1e-15})
    print(f"\nRefined lambda_1 (M=80):")
    print(f"  computed: {res1_80.x:.16f}")
    print(f"  exact:    {lam1_exact:.16f}")
    print(f"  error:    {abs(res1_80.x - lam1_exact):.3e}")
    print(f"  SVs at min: {solver80.tension(res1_80.x, eps=+1, n_sv=5)}")

    # Refine lambda_2 (check whichever parity has lambda ~ 5.35!)
    for eps in [+1, -1]:
        if solver80.tension(5.353, eps, n_sv=1)[0] < 0.1:
            res2 = minimize_scalar(lambda l: solver80.tension(l, eps, n_sv=1)[0],
                                   bracket=(5.34, 5.353, 5.37), tol=1e-15, options={'xatol': 1e-15})
            print(f"\nRefined lambda_2 (eps={eps:+d}, M=80):")
            print(f"  computed: {res2.x:.16f}")
            print(f"  SVs at min: {solver80.tension(res2.x, eps, n_sv=6)}")

if __name__ == "__main__":
    test_bolza()
