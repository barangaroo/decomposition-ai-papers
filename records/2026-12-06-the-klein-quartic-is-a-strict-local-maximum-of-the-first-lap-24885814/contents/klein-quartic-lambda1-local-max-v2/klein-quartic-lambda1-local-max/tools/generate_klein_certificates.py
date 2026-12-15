#!/usr/bin/env python3
"""
High-precision (40-digit mpmath) certificate generator for the Klein quartic X_3
strict local maximality proof in 12D Teichmuller space T_3.

Generates data/klein_certificates.json containing
untrusted 28-digit decimal witness coefficients for:
  - rep8p (E_{lambda_1}, dim 8, lambda_1 ~ 2.67793290664725)
  - rep7p (E_{lambda_2}, dim 7, lambda_2 ~ 6.62251299458939)
  - Q_plus (holomorphic quadratic differentials 6+, dim 6; Q_- = i J_6 Q_+ gives 6-)

NOTE: This generator is NOT part of the trusted verification pipeline.
All bounds are independently certified from scratch by verify_klein_local_max.py
and the pure-integer C99 __int128 certifier certify_klein_core.c.
"""

import json
import os
import time
import mpmath as mp

mp.mp.dps = 45


def exact_klein_constants():
    """Compute exact 45-digit algebraic constants from eta = 2 cos(2pi/7) (eta^3 + eta^2 - 2 eta - 1 = 0)."""
    # Bisect f(x) = x^3 + x^2 - 2x - 1 on [1, 2]:
    lo, hi = mp.mpf(1), mp.mpf(2)
    for _ in range(170):
        mid = (lo + hi) / 2
        if mid**3 + mid**2 - 2 * mid - 1 < 0:
            lo = mid
        else:
            hi = mid
    eta = (lo + hi) / 2
    c1 = eta / 2
    c2 = (eta * eta - 2) / 2
    c3 = (-eta * eta - eta + 1) / 2
    s1 = mp.sqrt(1 - c1 * c1)
    s2 = 2 * s1 * c1
    s3 = mp.sqrt(1 - c3 * c3)
    cs = [mp.mpf(1), c1, c2, c3, c3, c2, c1]
    sn = [mp.mpf(0), s1, s2, s3, -s3, -s2, -s1]
    c_pi7 = (eta * eta + eta - 1) / 2
    s_pi7 = mp.sqrt(1 - c_pi7 * c_pi7)
    t_pi7 = s_pi7 / c_pi7
    rm = mp.sqrt(1 - 4 * s_pi7 * s_pi7)  # tanh(a) = sqrt(1 - sech^2(a))
    return eta, cs, sn, c_pi7, s_pi7, t_pi7, rm


def build_exact_reps_mp(cs, sn):
    """Build exact 45-digit D_7-canonical real orthogonal (R1, R2, R3) for 8+, 7+, 6+, 6-."""
    s7 = mp.sqrt(7)
    s2 = mp.sqrt(2)
    s3 = mp.sqrt(3)
    s27 = mp.sqrt(mp.mpf(2) / 7)
    s56 = mp.sqrt(56)

    # Real 7-point DFT F7:
    F7 = mp.zeros(7, 7)
    for j in range(7):
        F7[0, j] = 1 / s7
    for k in (1, 2, 3):
        for j in range(7):
            F7[2 * k - 1, j] = s27 * cs[(k * j) % 7]
            F7[2 * k, j] = s27 * sn[(k * j) % 7]

    def perm_mat(p):
        M = mp.zeros(8, 8)
        for j, i in enumerate(p):
            M[i, j] = mp.mpf(1)
        return M

    P1 = perm_mat([0, 6, 5, 4, 3, 2, 1, 7])
    P2 = perm_mat([1, 0, 6, 5, 4, 3, 2, 7])
    P3 = perm_mat([7, 1, 4, 5, 2, 3, 6, 0])

    # 7+:
    Q7 = mp.zeros(7, 8)
    for j in range(7):
        Q7[0, j] = 1 / s56
    Q7[0, 7] = -7 / s56
    for r in range(1, 7):
        for j in range(7):
            Q7[r, j] = F7[r, j]
    R1_7p = Q7 * P1 * Q7.T
    R2_7p = Q7 * P2 * Q7.T
    R3_7p = Q7 * P3 * Q7.T

    # 8+:
    z3 = mp.mpc(-mp.mpf(1) / 2, s3 / 2)
    z3b = mp.conj(z3)
    R3_m = mp.matrix([[mp.mpc(P3[i, j]) for j in range(8)] for i in range(8)])
    R3_m[2, 4] = z3b; R3_m[4, 2] = z3
    R3_m[3, 5] = z3;  R3_m[5, 3] = z3b

    W8 = mp.zeros(8, 8)
    for j in range(7):
        W8[j, 0] = 1 / (s7 * s2)
        W8[j, 1] = mp.mpc(0, 1 / (s7 * s2))
    W8[7, 0] = 1 / s2
    W8[7, 1] = mp.mpc(0, -1 / s2)
    for k in (1, 2, 3):
        ak = (6 * cs[k] + 1) / (2 * s7)
        bk = s3 * (cs[(3 * k) % 7] - cs[(2 * k) % 7]) / s7
        rk = mp.sqrt((1 + ak) / 2)
        ik = (1 if bk >= 0 else -1) * mp.sqrt((1 - ak) / 2)
        ph = mp.mpc(rk, ik)
        for j in range(7):
            W8[j, 2 * k] = ph * F7[2 * k - 1, j]
            W8[j, 2 * k + 1] = ph * F7[2 * k, j]

    W8H = mp.matrix([[mp.conj(W8[j, i]) for j in range(8)] for i in range(8)])
    R1_8p_c = W8H * P1 * W8
    R2_8p_c = W8H * P2 * W8
    R3_8p_c = W8H * R3_m * W8
    for M in (R1_8p_c, R2_8p_c, R3_8p_c):
        assert max(abs(mp.im(M[i, j])) for i in range(8) for j in range(8)) < mp.mpf("1e-40")
    R1_8p = mp.matrix([[mp.re(R1_8p_c[i, j]) for j in range(8)] for i in range(8)])
    R2_8p = mp.matrix([[mp.re(R2_8p_c[i, j]) for j in range(8)] for i in range(8)])
    R3_8p = mp.matrix([[mp.re(R3_8p_c[i, j]) for j in range(8)] for i in range(8)])

    # 6+:
    s3_mat = -mp.matrix([
        [2 * sn[2], 2 * sn[1], -2 * sn[3]],
        [2 * sn[1], -2 * sn[3], 2 * sn[2]],
        [-2 * sn[3], 2 * sn[2], 2 * sn[1]],
    ]) / s7
    pairs = [(0, 0), (1, 1), (2, 2), (1, 2), (2, 0), (0, 1)]
    S6 = mp.zeros(6, 6)
    for r, (i, j) in enumerate(pairs):
        for c, (k, l) in enumerate(pairs):
            if i == j and k == l:
                S6[r, c] = s3_mat[i, k] * s3_mat[j, l]
            elif i == j or k == l:
                S6[r, c] = s2 * s3_mat[i, k] * s3_mat[j, l]
            else:
                S6[r, c] = s3_mat[i, k] * s3_mat[j, l] + s3_mat[i, l] * s3_mat[j, k]
    ab = [(2, 3), (0, 4), (5, 1)]
    U6 = mp.zeros(6, 6)
    for k_idx, (a, b) in enumerate(ab):
        U6[a, 2 * k_idx] = 1 / s2;      U6[b, 2 * k_idx] = 1 / s2
        U6[a, 2 * k_idx + 1] = mp.mpc(0, 1 / s2); U6[b, 2 * k_idx + 1] = mp.mpc(0, -1 / s2)
    U6H = mp.matrix([[mp.conj(U6[j, i]) for j in range(6)] for i in range(6)])
    S6_c = U6H * S6 * U6
    assert max(abs(mp.im(S6_c[i, j])) for i in range(6) for j in range(6)) < mp.mpf("1e-40")
    S6_r = mp.matrix([[mp.re(S6_c[i, j]) for j in range(6)] for i in range(6)])
    R1_6p = mp.diag([mp.mpf(1), mp.mpf(-1), mp.mpf(1), mp.mpf(-1), mp.mpf(1), mp.mpf(-1)])
    T_6p = mp.zeros(6, 6)
    for k_idx, k in enumerate((1, 2, 3)):
        T_6p[2 * k_idx, 2 * k_idx] = cs[k];     T_6p[2 * k_idx, 2 * k_idx + 1] = -sn[k]
        T_6p[2 * k_idx + 1, 2 * k_idx] = sn[k]; T_6p[2 * k_idx + 1, 2 * k_idx + 1] = cs[k]
    R2_6p = T_6p * R1_6p
    R3_6p = R1_6p * S6_r
    return (R1_8p, R2_8p, R3_8p), (R1_7p, R2_7p, R3_7p), (R1_6p, R2_6p, R3_6p)


def radial_poly_mp(lam, m, N_rad):
    a = [mp.mpf(1)]
    for n in range(N_rad):
        ap = a[n - 1] if n >= 1 else mp.mpf(0)
        anext = ((2 * n * (m + n) - lam) * a[n] - (n - 1) * (m + n - 1) * ap) / ((n + 1) * (m + n + 1))
        a.append(anext)
    return a


def eval_radial_mp(a, t2):
    r = a[-1]
    for n in range(len(a) - 2, -1, -1):
        r = r * t2 + a[n]
    return r


def r3_mp(z, rm):
    zb = mp.conj(z)
    return (rm - zb) / (1 - rm * zb)


def build_collocation_pts(t_pi7, rm, n_s=28):
    """Points on three curves across the r3-overlap region of T_{2,3,7}."""
    pts = []
    for v in (mp.mpf("0.84"), mp.mpf("0.92"), mp.mpf("1.00")):
        for i in range(n_s):
            s = (mp.mpf(i) + mp.mpf("0.5")) / n_s
            ms = s * t_pi7
            q2 = 1 + ms * ms
            xm = (1 - mp.sqrt(1 - rm * rm * q2)) / (rm * q2)
            x = v * xm
            y = ms * x
            pts.append(mp.mpc(x, y))
    return pts


def solve_nullvec_precond(A, B0):
    """
    Column-preconditioned smallest right singular vector via symmetric eigenvalue
    problem on (A D^{-1})^T (A D^{-1}) using mp.eigh (45-digit precision).
    """
    m_rows, n_cols = A.rows, A.cols
    col_norms = []
    for j in range(n_cols):
        s = mp.fsum(B0[i, j] ** 2 for i in range(B0.rows))
        col_norms.append(mp.sqrt(s))
    # Build scaled Gram matrix G = D^{-1} A^T A D^{-1}:
    G = mp.zeros(n_cols, n_cols)
    for j in range(n_cols):
        inv_j = 1 / col_norms[j]
        for k in range(j, n_cols):
            inv_k = 1 / col_norms[k]
            dot = mp.fsum(A[i, j] * A[i, k] for i in range(m_rows)) * inv_j * inv_k
            G[j, k] = dot
            G[k, j] = dot
    evals, evecs = mp.eigh(G)
    smin = mp.sqrt(max(mp.mpf(0), evals[0]))
    v = [evecs[j, 0] / col_norms[j] for j in range(n_cols)]
    # Normalize so leading coefficient = +1 (or unit norm):
    nrm = mp.sqrt(mp.fsum(x * x for x in v))
    v = [x / nrm for x in v]
    if v[0] < 0:
        v = [-x for x in v]
    return smin, v


def build_eigen_modes(block_info, M_ang):
    modes = []
    pos = 0
    for (k, par) in block_info:
        if k == 0:
            for m in range(0, M_ang + 1, 7):
                modes.append(("cos0", pos, m, +1))
            pos += 1
        else:
            for m in range(1, M_ang + 1):
                if m % 7 == k:
                    modes.append(("pair", pos, m, +1))
                elif m % 7 == (7 - k):
                    modes.append(("pair", pos, m, -1))
            pos += 2
    return modes, pos


def eval_eigen_overlap_mp(Z_pts, Zr_pts, lam, R3, modes, d, N_rad):
    ms = sorted({md[2] for md in modes})
    a_dict = {m: radial_poly_mp(lam, m, N_rad) for m in ms}
    n_pts = len(Z_pts)
    n_modes = len(modes)
    B0 = mp.zeros(n_pts * d, n_modes)
    A = mp.zeros(n_pts * d, n_modes)
    for p_idx in range(n_pts):
        z = Z_pts[p_idx]
        zr = Zr_pts[p_idx]
        t2 = mp.re(z) ** 2 + mp.im(z) ** 2
        t2r = mp.re(zr) ** 2 + mp.im(zr) ** 2
        rad0 = {m: eval_radial_mp(a_dict[m], t2) for m in ms}
        radr = {m: eval_radial_mp(a_dict[m], t2r) for m in ms}
        zp0 = {m: z ** m for m in ms}
        zpr = {m: zr ** m for m in ms}
        for j, (kind, pos, m, sgn) in enumerate(modes):
            v0 = [mp.mpf(0)] * d
            vr = [mp.mpf(0)] * d
            if kind == "cos0":
                v0[pos] = rad0[m] * mp.re(zp0[m])
                vr[pos] = radr[m] * mp.re(zpr[m])
            else:
                v0[pos] = rad0[m] * mp.re(zp0[m])
                v0[pos + 1] = sgn * rad0[m] * mp.im(zp0[m])
                vr[pos] = radr[m] * mp.re(zpr[m])
                vr[pos + 1] = sgn * radr[m] * mp.im(zpr[m])
            for r in range(d):
                B0[p_idx * d + r, j] = v0[r]
                # (R3 vr)[r] - v0[r]:
                rv = mp.fsum(R3[r, c] * vr[c] for c in range(d) if vr[c] != 0)
                A[p_idx * d + r, j] = rv - v0[r]
    return A, B0


def refine_eig_mp(name, lam0, span, R3, block_info, Z_pts, Zr_pts, M_ang, N_rad):
    t0 = time.time()
    modes, d = build_eigen_modes(block_info, M_ang)
    lo = mp.mpf(lam0) - mp.mpf(span)
    hi = mp.mpf(lam0) + mp.mpf(span)
    gr = (mp.sqrt(5) - 1) / 2
    c1 = hi - gr * (hi - lo)
    c2 = lo + gr * (hi - lo)

    def obj(l):
        A, B0 = eval_eigen_overlap_mp(Z_pts, Zr_pts, l, R3, modes, d, N_rad)
        sv, _ = solve_nullvec_precond(A, B0)
        return sv

    f1 = obj(c1)
    f2 = obj(c2)
    for it in range(95):
        if f1 < f2:
            hi = c2; c2 = c1; f2 = f1
            c1 = hi - gr * (hi - lo)
            f1 = obj(c1)
        else:
            lo = c1; c1 = c2; f1 = f2
            c2 = lo + gr * (hi - lo)
            f2 = obj(c2)
        if abs(hi - lo) < mp.mpf("1e-24"):
            break
    lam_best = (lo + hi) / 2
    A, B0 = eval_eigen_overlap_mp(Z_pts, Zr_pts, lam_best, R3, modes, d, N_rad)
    sv, coeffs = solve_nullvec_precond(A, B0)
    print(f"  [{name}] lam = {mp.nstr(lam_best, 26)}, min_sv = {mp.nstr(sv, 5)}, n_modes = {len(modes)} ({time.time()-t0:.1f}s)")
    return lam_best, modes, coeffs


def solve_Q_plus_mp(R3_6p, Z_pts, Zr_pts, rm, N_Q):
    t0 = time.time()
    q_modes = []
    for k_idx, k in enumerate((1, 2, 3)):
        pos = 2 * k_idx
        for n in range(0, N_Q + 1):
            r = (n + 2) % 7
            if r == k:
                q_modes.append((pos, n, -1))
            elif r == (7 - k):
                q_modes.append((pos, n, +1))
    n_pts = len(Z_pts)
    n_m = len(q_modes)
    d = 6
    A = mp.zeros(2 * n_pts * d, n_m)
    B0 = mp.zeros(2 * n_pts * d, n_m)
    omr2_sq = (1 - rm * rm) ** 2
    for p_idx in range(n_pts):
        z = Z_pts[p_idx]
        zr = Zr_pts[p_idx]
        jac = omr2_sq / ((1 - rm * z) ** 4)
        for j, (pos, n, sgn) in enumerate(q_modes):
            zn = z ** n
            zrn = zr ** n
            v0 = [mp.mpc(0)] * d
            vr = [mp.mpc(0)] * d
            v0[pos] = zn
            v0[pos + 1] = mp.mpc(0, sgn) * zn
            # (r3^* q)(z) = conj(q(r3(z))) * jac:
            vr[pos] = mp.conj(zrn) * jac
            vr[pos + 1] = mp.conj(mp.mpc(0, sgn) * zrn) * jac
            for r in range(d):
                diff = vr[r] - mp.fsum(R3_6p[r, c] * v0[c] for c in range(d) if v0[c] != 0)
                idx_r = (p_idx * d + r) * 2
                A[idx_r, j] = mp.re(diff)
                A[idx_r + 1, j] = mp.im(diff)
                B0[idx_r, j] = mp.re(v0[r])
                B0[idx_r + 1, j] = mp.im(v0[r])
    sv, coeffs = solve_nullvec_precond(A, B0)
    print(f"  [Q_plus] min_sv = {mp.nstr(sv, 5)}, n_modes = {n_m} ({time.time()-t0:.1f}s)")
    return q_modes, coeffs


def main():
    t_all = time.time()
    eta, cs, sn, c_pi7, s_pi7, t_pi7, rm = exact_klein_constants()
    (_, _, R3_8p), (_, _, R3_7p), (_, _, R3_6p) = build_exact_reps_mp(cs, sn)

    M_ang = 28
    N_rad = 20
    N_Q = 30
    Z_pts = build_collocation_pts(t_pi7, rm, n_s=24)
    Zr_pts = [r3_mp(z, rm) for z in Z_pts]
    print(f"Generating 45-digit Klein quartic certificates (M_ang={M_ang}, N_rad={N_rad}, N_Q={N_Q}, {len(Z_pts)} pts)...")

    info_8p = [(0, +1), (0, +1), (1, 0), (2, 0), (3, 0)]
    info_7p = [(0, +1), (1, 0), (2, 0), (3, 0)]

    lam1, modes_8p, coeffs_8p = refine_eig_mp("rep8p", "2.677932906647", "1e-6", R3_8p, info_8p, Z_pts, Zr_pts, M_ang, N_rad)
    lam2, modes_7p, coeffs_7p = refine_eig_mp("rep7p", "6.622512994589", "1e-6", R3_7p, info_7p, Z_pts, Zr_pts, M_ang, N_rad)
    q_modes, coeffs_Qp = solve_Q_plus_mp(R3_6p, Z_pts, Zr_pts, rm, N_Q)

    def fmt(x):
        return mp.nstr(x, 28)

    cert = {
        "M_ang": M_ang,
        "N_rad": N_rad,
        "N_Q": N_Q,
        "tau_in": "10/100",
        "tau_out": "14/100",
        "rep8p": {
            "lam": fmt(lam1),
            "modes": [[md[0], md[1], md[2], md[3]] for md in modes_8p],
            "coeffs": [fmt(c) for c in coeffs_8p],
        },
        "rep7p": {
            "lam": fmt(lam2),
            "modes": [[md[0], md[1], md[2], md[3]] for md in modes_7p],
            "coeffs": [fmt(c) for c in coeffs_7p],
        },
        "Q_plus": {
            "modes": [[pos, n, sgn] for (pos, n, sgn) in q_modes],
            "coeffs": [fmt(c) for c in coeffs_Qp],
        },
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "klein_certificates.json")
    with open(out_path, "w") as f:
        json.dump(cert, f, indent=2)
    print(f"Wrote {out_path} ({os.path.getsize(out_path)} bytes) in {time.time()-t_all:.1f}s!")


if __name__ == "__main__":
    main()
