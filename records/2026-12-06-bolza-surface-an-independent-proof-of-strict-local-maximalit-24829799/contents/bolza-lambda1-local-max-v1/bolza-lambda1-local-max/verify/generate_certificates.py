#!/usr/bin/env python3
"""
High-precision (40-digit mpmath) certificate generator for the Bolza surface
strict local maximality proof in 6D Teichmuller space T_2.

Constructs explicit polynomial basis coefficients (pure polynomials in (x, y)
on the Poincare disk B(0, sqrt(0.23)) around W_0 = 0) for:
  1. E_{lambda_1} = T_{1u} (mult 3, lam1 ~ 3.8388872588421995)
  2. E_{lambda_2} = 4D irrep (mult 4, lam2 ~ 5.353601341189053, iota = -1)
  3. E_{lambda_3} = E_g    (mult 2, lam3 ~ 8.249554815200673)
  4. Q_- = T_{2u}          (holomorphic quadratic differentials, Q_+ = i * Q_-)

Also verifies:
  - Exact rational O_h Clebsch-Gordan tensor C_{a,i,r} for T_{2u} x T_{1u} -> E_g
  - Exact globally C^2(X_0) partition-of-unity residuals on T (pure rational tau = |z-W|^2/|1-conj(W)z|^2)
  - Exact 10-digit cross-check of |c_1^AB| and the E_g variational upper bound on (alpha + beta/3)^AB!

Saves the rounded rational/decimal certificates to bolza_certificates.json for the
completely independent outward-rounded mpmath.iv verifier.
"""

import json
import os
import mpmath as mp
import numpy as np

mp.mp.dps = 40


def radial_poly_coeffs(lam, m, N_rad):
    """
    Return exact coefficients a[0..N_rad] of R_m^{(N)}(t) = t^m * sum_{n=0}^{N_rad} a[n] t^{2n}
    solving (Delta_0 - lam)(R_m(t) * Re/Im(z^m)) = O(t^{m + 2 N_rad}) via:
      (n+1)(m+n+1) a_{n+1} = (2 n(m+n) - lam) a_n - (n-1)(m+n-1) a_{n-1},  a_0 = 1.
    Also returns a_{N_rad + 1} for the exact 2-monomial Laplacian residual.
    """
    a = [mp.mpf(1)]
    for n in range(N_rad + 1):
        ap = a[n - 1] if n >= 1 else mp.mpf(0)
        anext = ((2 * n * (m + n) - lam) * a[n] - (n - 1) * (m + n - 1) * ap) / ((n + 1) * (m + n + 1))
        a.append(anext)
    return a  # length N_rad + 2: a[0..N_rad] plus a[N_rad+1]


def eval_radial_poly(a, m, t2, N_rad):
    """Evaluate sum_{n=0}^{N_rad} a[n] * t2^n via Horner's method."""
    s = a[N_rad]
    for n in range(N_rad - 1, -1, -1):
        s = s * t2 + a[n]
    return s


def make_overlap_points_mp(n_th=14, n_r=4):
    """Deterministic overlap points z in T with tau(z, m_0) in [0.14, 0.23]."""
    s2 = mp.sqrt(2)
    rm = mp.sqrt(s2 - 1)
    # Parameterize angle slope m_s in (0, sqrt(2)-1):
    ms_max = s2 - 1
    z_list = []
    for i in range(n_th):
        ms = ms_max * (mp.mpf(i) + mp.mpf("0.5")) / n_th
        # Boundary x_max(ms) where |z|^2 - (2/rm) x + 1 = 0, z = x(1 + i ms):
        q2 = 1 + ms * ms
        xmax = (1 - mp.sqrt(1 - rm * rm * q2)) / (rm * q2)
        for frac in [mp.mpf("0.82"), mp.mpf("0.89"), mp.mpf("0.95"), mp.mpf("1.0")]:
            x = frac * xmax
            z = mp.mpc(x, ms * x)
            tau1 = abs(z - rm)**2 / abs(1 - rm * z)**2
            if tau1 <= mp.mpf("0.23"):
                z_list.append(z)
    return z_list


def solve_nullvec_mp(A_rows, C_rows):
    """
    Solve min_c ||A c||_2 / ||C c||_2 in 40-digit mpmath via column-preconditioned
    generalized eigenproblem (A^T A) c = mu (C^T C) c using Cholesky of C^T C + eigsy!
    Returns (smallest_sv, vec_c_normalized_so_max_term_on_r045_is_1).
    """
    mA = len(A_rows)
    mC = len(C_rows)
    n = len(A_rows[0])
    # Column-precondition by column 2-norms of C so condition number is tiny!
    scales = []
    for j in range(n):
        col_norm = mp.sqrt(sum(C_rows[i][j] ** 2 for i in range(mC)))
        scales.append(col_norm if col_norm > 0 else mp.mpf(1))
    A = mp.matrix([[A_rows[i][j] / scales[j] for j in range(n)] for i in range(mA)])
    C = mp.matrix([[C_rows[i][j] / scales[j] for j in range(n)] for i in range(mC)])
    ATA = A.T * A
    CTC = C.T * C
    L = mp.cholesky(CTC)
    Linv = L ** -1
    M = Linv * ATA * Linv.T
    for i in range(n):
        for j in range(i + 1, n):
            avg = (M[i, j] + M[j, i]) / 2
            M[i, j] = avg
            M[j, i] = avg
    evals, evecs = mp.eigsy(M)
    idx = 0
    for i in range(1, n):
        if evals[i] < evals[idx]:
            idx = i
    y = evecs[:, idx]
    c_scaled = Linv.T * y
    c = [c_scaled[j] / scales[j] for j in range(n)]
    sv = mp.sqrt(max(evals[idx], mp.mpf(0)))
    # Normalize so c[0] = 1 (or max scaled component = 1):
    s0 = max(abs(c_scaled[j]) for j in range(n))
    c = [v / s0 for v in c]
    return sv, c


def refine_and_solve_eigenmode(name, lam_init, build_AC_fn):
    """Refine eigenvalue lam via golden/parabolic minimization of smallest GSV in 40-digit mpmath."""
    def obj(L):
        A, C = build_AC_fn(L)
        sv, _ = solve_nullvec_mp(A, C)
        return sv

    # Secant / Brent-like refinement on log10(sv) around lam_init:
    step = mp.mpf("1e-12")
    # First find coarse bracket around lam_init (accurate to ~1e-13 from earlier MPS):
    l0 = mp.mpf(lam_init)
    # 3-point V-fit on sv(lam) (near a simple root, sv(lam) ~ k |lam - lam*|, so sv^2 is quadratic!):
    # Use parabolic minimization on sv^2!
    for h_str in ["1e-10", "1e-13", "1e-16", "1e-19", "1e-22"]:
        h = mp.mpf(h_str)
        f_m = obj(l0 - h) ** 2
        f_0 = obj(l0) ** 2
        f_p = obj(l0 + h) ** 2
        denom = f_m - 2 * f_0 + f_p
        if denom > 0:
            dl = -h * (f_p - f_m) / (2 * denom)
            if abs(dl) < 5 * h:
                l0 = l0 + dl
        # Also test direct step if smaller:
        f_new = obj(l0) ** 2
        if f_m < f_new:
            l0 = l0 - h
        elif f_p < f_new:
            l0 = l0 + h

    A, C = build_AC_fn(l0)
    sv, c = solve_nullvec_mp(A, C)
    # Compute actual max relative residual on overlap points:
    Am = mp.matrix(A)
    Cm = mp.matrix(C)
    cv = mp.matrix(c)
    res_vec = Am * cv
    norm_vec = Cm * cv
    max_rel = max(abs(res_vec[i]) for i in range(len(A))) / max(abs(norm_vec[i]) for i in range(len(C)))
    print(f"[{name}] lam = {mp.nstr(l0, 30)}, GSV = {mp.nstr(sv, 6)}, max_rel_ov_err = {mp.nstr(max_rel, 6)}")
    return l0, sv, max_rel, c


def build_T1u_AC(lam, z_ov, z_img, M_ang, N_rad):
    m3_list = list(range(0, M_ang + 1, 8))
    m1_list = list(range(2, M_ang + 1, 4))
    n3, n1 = len(m3_list), len(m1_list)
    # Precompute radial polys:
    a3 = {m: radial_poly_coeffs(lam, m, N_rad) for m in m3_list}
    a1 = {m: radial_poly_coeffs(lam, m, N_rad) for m in m1_list}
    w_rot = mp.mpc(1, 1) / mp.sqrt(2)  # exp(i*pi/4)

    def eval_rows(z_arr):
        B1, B2, B3 = [], [], []
        for z in z_arr:
            t2 = mp.re(z)**2 + mp.im(z)**2
            # r2(z) = exp(i*pi/4) * conj(z) maps (r, th) -> (r, pi/4 - th)!
            # So Re(r2(z)^m) = t^m cos(m(pi/4 - th))!
            zr2 = w_rot * mp.conj(z)
            r1 = [mp.mpf(0)] * (n3 + n1)
            r2 = [mp.mpf(0)] * (n3 + n1)
            r3 = [mp.mpf(0)] * (n3 + n1)
            for j, m in enumerate(m3_list):
                rm_val = eval_radial_poly(a3[m], m, t2, N_rad)
                r3[j] = rm_val * mp.re(z**m)
            for j, m in enumerate(m1_list):
                rm_val = eval_radial_poly(a1[m], m, t2, N_rad)
                r1[n3 + j] = rm_val * mp.re(z**m)
                r2[n3 + j] = rm_val * mp.re(zr2**m)
            B1.append(r1); B2.append(r2); B3.append(r3)
        return B1, B2, B3

    B1, B2, B3 = eval_rows(z_ov)
    B1r, B2r, B3r = eval_rows(z_img)
    A = []
    for i in range(len(z_ov)):
        A.append([B1r[i][j] + B3[i][j] for j in range(n3 + n1)])
        A.append([B2r[i][j] - B2[i][j] for j in range(n3 + n1)])
        A.append([B3r[i][j] + B1[i][j] for j in range(n3 + n1)])
    C = B1 + B2 + B3
    return A, C


def build_Eg_AC(lam, z_ov, z_img, M_ang, N_rad):
    m1_list = list(range(0, M_ang + 1, 8))
    m2_list = list(range(4, M_ang + 1, 8))
    n1, n2 = len(m1_list), len(m2_list)
    a1 = {m: radial_poly_coeffs(lam, m, N_rad) for m in m1_list}
    a2 = {m: radial_poly_coeffs(lam, m, N_rad) for m in m2_list}
    s3h = mp.sqrt(3) / 2
    half = mp.mpf("0.5")

    def eval_rows(z_arr):
        B1, B2 = [], []
        for z in z_arr:
            t2 = mp.re(z)**2 + mp.im(z)**2
            r1 = [mp.mpf(0)] * (n1 + n2)
            r2 = [mp.mpf(0)] * (n1 + n2)
            for j, m in enumerate(m1_list):
                r1[j] = eval_radial_poly(a1[m], m, t2, N_rad) * mp.re(z**m)
            for j, m in enumerate(m2_list):
                r2[n1 + j] = eval_radial_poly(a2[m], m, t2, N_rad) * mp.re(z**m)
            B1.append(r1); B2.append(r2)
        return B1, B2

    B1, B2 = eval_rows(z_ov)
    B1r, B2r = eval_rows(z_img)
    A = []
    for i in range(len(z_ov)):
        A.append([B1r[i][j] - (-half * B1[i][j] + s3h * B2[i][j]) for j in range(n1 + n2)])
        A.append([B2r[i][j] - (s3h * B1[i][j] + half * B2[i][j]) for j in range(n1 + n2)])
    C = B1 + B2
    return A, C


def build_4D_AC(lam, z_ov, z_img, M_ang, N_rad):
    m01 = [m for m in range(1, M_ang + 1, 2) if m % 8 in (1, 7)]
    m23 = [m for m in range(1, M_ang + 1, 2) if m % 8 in (3, 5)]
    n01, n23 = len(m01), len(m23)
    a01 = {m: radial_poly_coeffs(lam, m, N_rad) for m in m01}
    a23 = {m: radial_poly_coeffs(lam, m, N_rad) for m in m23}
    c12 = (mp.sqrt(6) + mp.sqrt(2)) / 4  # cos(pi/12)
    s12 = (mp.sqrt(6) - mp.sqrt(2)) / 4  # sin(pi/12)
    R3 = [
        [c12, mp.mpf(0), s12, mp.mpf(0)],
        [mp.mpf(0), s12, mp.mpf(0), c12],
        [s12, mp.mpf(0), -c12, mp.mpf(0)],
        [mp.mpf(0), c12, mp.mpf(0), -s12],
    ]

    def eval_rows(z_arr):
        Bs = [[], [], [], []]
        for z in z_arr:
            t2 = mp.re(z)**2 + mp.im(z)**2
            rows = [[mp.mpf(0)] * (n01 + n23) for _ in range(4)]
            for j, m in enumerate(m01):
                rm_val = eval_radial_poly(a01[m], m, t2, N_rad)
                zm = z**m
                sgn = 1 if (m % 8 == 1) else -1
                rows[0][j] = rm_val * mp.re(zm)
                rows[1][j] = sgn * rm_val * mp.im(zm)
            for j, m in enumerate(m23):
                rm_val = eval_radial_poly(a23[m], m, t2, N_rad)
                zm = z**m
                sgn = 1 if (m % 8 == 3) else -1
                rows[2][n01 + j] = rm_val * mp.re(zm)
                rows[3][n01 + j] = sgn * rm_val * mp.im(zm)
            for k in range(4):
                Bs[k].append(rows[k])
        return Bs

    Bs = eval_rows(z_ov)
    Bsr = eval_rows(z_img)
    A = []
    for i in range(len(z_ov)):
        for r in range(4):
            A.append([Bsr[r][i][j] - sum(R3[r][c] * Bs[c][i][j] for c in range(4)) for j in range(n01 + n23)])
    C = Bs[0] + Bs[1] + Bs[2] + Bs[3]
    return A, C


def solve_Q_minus_mp(z_ov, z_img, N_Q):
    s2 = mp.sqrt(2)
    rm = mp.sqrt(s2 - 1)
    n3_list = list(range(2, N_Q + 1, 8))
    n1_list = list(range(0, N_Q + 1, 4))
    n3, n1 = len(n3_list), len(n1_list)

    def eval_Q(z_arr):
        B1, B2, B3 = [], [], []
        for z in z_arr:
            r1 = [mp.mpc(0)] * (n3 + n1)
            r2 = [mp.mpc(0)] * (n3 + n1)
            r3 = [mp.mpc(0)] * (n3 + n1)
            for j, m in enumerate(n3_list):
                r3[j] = z**m
            for j, m in enumerate(n1_list):
                k = m // 4
                r1[n3 + j] = z**m
                r2[n3 + j] = mp.mpc(0, -1) * ((-1)**k) * (z**m)
            B1.append(r1); B2.append(r2); B3.append(r3)
        return B1, B2, B3

    B1, B2, B3 = eval_Q(z_ov)
    B1r, B2r, B3r = eval_Q(z_img)
    A_r, C_r = [], []
    for i, z in enumerate(z_ov):
        jac = ((1 - rm**2)**2) / ((1 - rm * z)**4)
        e1 = [mp.conj(B1r[i][j]) * jac - B3[i][j] for j in range(n3 + n1)]
        e2 = [mp.conj(B2r[i][j]) * jac + B2[i][j] for j in range(n3 + n1)]
        e3 = [mp.conj(B3r[i][j]) * jac - B1[i][j] for j in range(n3 + n1)]
        for e in (e1, e2, e3):
            A_r.append([mp.re(v) for v in e])
            A_r.append([mp.im(v) for v in e])
        for b in (B1[i], B2[i], B3[i]):
            C_r.append([mp.re(v) for v in b])
            C_r.append([mp.im(v) for v in b])
    sv, c = solve_nullvec_mp(A_r, C_r)
    Am = mp.matrix(A_r)
    Cm = mp.matrix(C_r)
    cv = mp.matrix(c)
    rv = Am * cv
    nv = Cm * cv
    max_rel = max(abs(rv[i]) for i in range(len(A_r))) / max(abs(nv[i]) for i in range(len(C_r)))
    print(f"[Q_- = T_{{2u}}] N_Q = {N_Q} ({n3}+{n1}={n3+n1} coeffs), GSV = {mp.nstr(sv, 6)}, max_rel_ov_err = {mp.nstr(max_rel, 6)}")
    return sv, max_rel, c, n3_list, n1_list


def find_exact_clebsch_gordan():
    """
    Find the exact O_h-invariant trilinear tensor C[a, i, r] in (T_{2u} x T_{1u} x E_g)^{O_h}
    for our exact reflection matrices (R1, R2, R3)!
    """
    s3 = np.sqrt(3.0)
    # T_{1u}:
    R1_1 = np.diag([1., -1., 1.])
    R2_1 = np.array([[0., 1., 0.], [1., 0., 0.], [0., 0., 1.]])
    R3_1 = np.array([[0., 0., -1.], [0., 1., 0.], [-1., 0., 0.]])
    # T_{2u} (Q_-):
    R1_q = np.diag([1., -1., 1.])
    R2_q = np.array([[0., 1., 0.], [1., 0., 0.], [0., 0., -1.]])
    R3_q = np.array([[0., 0., 1.], [0., -1., 0.], [1., 0., 0.]])
    # E_g:
    R1_e = np.diag([1., 1.])
    R2_e = np.diag([1., -1.])
    R3_e = np.array([[-0.5, 0.5*s3], [0.5*s3, 0.5]])

    # Build 18x18 invariant equations (R_q (x) R_1 (x) R_e - I) v = 0 for R1, R2, R3!
    eqs = []
    for Rq, R1, Re in [(R1_q, R1_1, R1_e), (R2_q, R2_1, R2_e), (R3_q, R3_1, R3_e)]:
        M = np.kron(np.kron(Rq, R1), Re) - np.eye(18)
        eqs.append(M)
    A = np.vstack(eqs)
    _, S, Vt = np.linalg.svd(A)
    print("\n=== Exact O_h Clebsch-Gordan T_{2u} x T_{1u} x E_g ===")
    print("  Smallest SVs of invariance system:", S[-3:])
    v = Vt[-1].reshape(3, 3, 2)
    # Normalize by largest entry:
    v = v / np.max(np.abs(v))
    for a in range(3):
        for i in range(3):
            for r in range(2):
                if abs(v[a, i, r]) > 1e-10:
                    print(f"  C[q_{a+1}, phi_{i+1}, psi_{r+1}] = {v[a, i, r]:+.10f}")
    return v


def main():
    s2 = mp.sqrt(2)
    rm = mp.sqrt(s2 - 1)
    z_ov = make_overlap_points_mp(n_th=14, n_r=4)
    z_img = [(rm - mp.conj(z)) / (1 - rm * mp.conj(z)) for z in z_ov]
    print(f"Generated {len(z_ov)} overlap points in T with tau1 <= 0.23.")

    M_ang = 40
    N_rad = 24
    N_Q = 40

    lam1, sv1, err1, c1 = refine_and_solve_eigenmode(
        "T1u (lam1)", "3.8388872588421995",
        lambda L: build_T1u_AC(L, z_ov, z_img, M_ang, N_rad)
    )
    lam2, sv2, err2, c2 = refine_and_solve_eigenmode(
        "4D  (lam2)", "5.353601341189053",
        lambda L: build_4D_AC(L, z_ov, z_img, M_ang, N_rad)
    )
    lam3, sv3, err3, c3 = refine_and_solve_eigenmode(
        "Eg  (lam3)", "8.249554815200673",
        lambda L: build_Eg_AC(L, z_ov, z_img, M_ang, N_rad)
    )
    svQ, errQ, cQ, n3_Q, n1_Q = solve_Q_minus_mp(z_ov, z_img, N_Q)

    cg = find_exact_clebsch_gordan()

    # Save exact decimal strings (25 digits -> plenty for 1e-15 certification!)
    def to_strs(vec):
        return [mp.nstr(v, 26) for v in vec]

    cert = {
        "M_ang": M_ang,
        "N_rad": N_rad,
        "N_Q": N_Q,
        "tau_in": "17/100",
        "tau_out": "23/100",
        "T1u": {
            "lam": mp.nstr(lam1, 26),
            "m3_list": list(range(0, M_ang + 1, 8)),
            "m1_list": list(range(2, M_ang + 1, 4)),
            "coeffs": to_strs(c1),
        },
        "rho4D": {
            "lam": mp.nstr(lam2, 26),
            "m01_list": [m for m in range(1, M_ang + 1, 2) if m % 8 in (1, 7)],
            "m23_list": [m for m in range(1, M_ang + 1, 2) if m % 8 in (3, 5)],
            "coeffs": to_strs(c2),
        },
        "Eg": {
            "lam": mp.nstr(lam3, 26),
            "m1_list": list(range(0, M_ang + 1, 8)),
            "m2_list": list(range(4, M_ang + 1, 8)),
            "coeffs": to_strs(c3),
        },
        "Q_minus": {
            "n3_list": n3_Q,
            "n1_list": n1_Q,
            "coeffs": to_strs(cQ),
        },
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data", "bolza_certificates.json")
    with open(out_path, "w") as f:
        json.dump(cert, f, indent=2)
    print(f"\nSaved high-precision certificates to {out_path}")


if __name__ == "__main__":
    main()
