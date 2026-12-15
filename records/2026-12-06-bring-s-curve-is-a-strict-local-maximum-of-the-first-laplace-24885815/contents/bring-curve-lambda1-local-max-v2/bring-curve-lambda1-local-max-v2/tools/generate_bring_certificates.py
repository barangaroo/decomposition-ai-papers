#!/usr/bin/env python3
"""
Fast 40-digit mpmath witness generator for Bring's curve X_4 (genus 4, Delta^*(2,4,5) -> S_5 x C_2).
Uses numpy SVD to pick the largest-magnitude pivot mode, then 40-digit mpmath normal-equation
lu_solve + golden-section search (finishes all 5 certificates in ~15 seconds!).
NOT part of the rigorous proof; verify_bring_local_max.py and certify_bring_core.c treat
bring_certificates.json as untrusted input.
"""
import json
import os
import time
import numpy as np
import mpmath as mp

mp.mp.dps = 40

M_ANG = 26
N_RAD = 26
N_Q = 28
TAU_IN = "17/100"
TAU_OUT = "21/100"

phi = (1 + mp.sqrt(5)) / 2
c1 = (phi - 1) / 2
c2 = -phi / 2
s1 = mp.sqrt(1 - c1 * c1)
s2 = mp.sqrt(1 - c2 * c2)
cs = [mp.mpf(1), c1, c2, c2, c1]
sn = [mp.mpf(0), s1, s2, -s2, -s1]
c_pi5 = phi / 2
s_pi5 = mp.sqrt(1 - c_pi5 * c_pi5)
t_pi5 = s_pi5 / c_pi5
rm = mp.sqrt((mp.sqrt(5) - 1) / 4)
r_diag = mp.sqrt(1 - t_pi5 * t_pi5)
m_diag = r_diag * (c_pi5 + 1j * s_pi5)

R1_P = (1, 0, 4, 3, 2)
R2_P = (2, 1, 0, 4, 3)
R3_P = (0, 1, 4, 3, 2)


def build_exact_reps_mp():
    sq25 = mp.sqrt(mp.mpf(2) / 5)
    def p5(p):
        M = mp.zeros(5, 5)
        for j, i in enumerate(p): M[i, j] = 1
        return M
    F5 = mp.zeros(4, 5)
    for k in (1, 2):
        for i in range(5):
            j = (i - 3) % 5
            F5[2 * k - 2, i] = sq25 * cs[(k * j) % 5]
            F5[2 * k - 1, i] = sq25 * sn[(k * j) % 5]
    R4p = [F5 * p5(p) * F5.T for p in (R1_P, R2_P, R3_P)]

    subs = [tuple(sorted(((j - 2) % 5, (j + 2) % 5))) for j in range(5)] + \
           [tuple(sorted(((j - 1) % 5, (j + 1) % 5))) for j in range(5)]
    def p10(p_orig):
        pj = [(p_orig[(j + 3) % 5] - 3) % 5 for j in range(5)]
        M = mp.zeros(10, 10)
        for c, (u, v) in enumerate(subs):
            M[subs.index(tuple(sorted((pj[u], pj[v])))), c] = 1
        return M
    Q5 = mp.zeros(5, 10)
    inv_s10 = 1 / mp.sqrt(10); s_norm = mp.sqrt(mp.mpf(8) / 15)
    for j in range(5):
        Q5[0, j] = inv_s10; Q5[0, 5 + j] = -inv_s10
        Q5[1, j] = s_norm * c1 * cs[j];          Q5[1, 5 + j] = -s_norm * c2 * cs[j]
        Q5[2, j] = s_norm * c1 * sn[j];          Q5[2, 5 + j] = -s_norm * c2 * sn[j]
        Q5[3, j] = s_norm * c2 * cs[(2*j) % 5];  Q5[3, 5 + j] = -s_norm * c1 * cs[(2*j) % 5]
        Q5[4, j] = s_norm * c2 * sn[(2*j) % 5];  Q5[4, 5 + j] = -s_norm * c1 * sn[(2*j) % 5]
    R5p = [Q5 * p10(p) * Q5.T for p in (R1_P, R2_P, R3_P)]
    R5pp = [R5p[0], R5p[1], -R5p[2]]

    pairs6 = [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]
    def w2(M):
        W = mp.zeros(6, 6)
        for r, (a, b) in enumerate(pairs6):
            for c, (u, v) in enumerate(pairs6):
                W[r, c] = M[a, u] * M[b, v] - M[a, v] * M[b, u]
        return W
    is2 = 1 / mp.sqrt(2)
    U6 = mp.matrix([
        [1, 0,   0,    0,    0,    0],
        [0, 0,   0, -is2,    0, -is2],
        [0, 0, is2,    0, -is2,    0],
        [0, 0,-is2,    0, -is2,    0],
        [0, 0,   0, -is2,    0,  is2],
        [0, 1,   0,    0,    0,    0],
    ])
    R6m = [U6.T * (-w2(M)) * U6 for M in R4p]
    return {"6-": R6m, "5+": R5p, "5p+": R5pp, "4+": R4p}


def r3_map(z): return (rm - mp.conj(z)) / (1 - rm * mp.conj(z))
def gd_map(z): return (m_diag - z) / (1 - mp.conj(m_diag) * z)


def radial_poly(lam, m, t2):
    a = [mp.mpf(1)]
    for n in range(N_RAD):
        ap = a[n - 1] if n >= 1 else mp.mpf(0)
        a.append(((2 * n * (m + n) - lam) * a[n] - (n - 1) * (m + n - 1) * ap) / ((n + 1) * (m + n + 1)))
    val = mp.mpf(0)
    for n in range(N_RAD, -1, -1):
        val = val * t2 + a[n]
    return val


def build_eig_modes(nm):
    modes = []
    if nm == "6-":
        for pos in (0, 1):
            for m in range(0, M_ANG + 1, 5): modes.append(["cos0", pos, m, 1])
        pairs = ((2, 1), (4, 2))
    else:
        for m in range(0, M_ANG + 1, 5): modes.append(["cos0", 0, m, 1])
        pairs = ((1, 1), (3, 2))
    for pos, k in pairs:
        for m in range(1, M_ANG + 1):
            if m % 5 == k: modes.append(["pair", pos, m, 1])
            elif m % 5 == 5 - k: modes.append(["pair", pos, m, -1])
    return modes


def build_Q_modes(nm):
    modes = []
    if nm == "5+":
        for n in range(0, N_Q + 1):
            if (n + 2) % 5 == 0: modes.append(["1d", 0, n, 1])
        pairs = ((1, 1), (3, 2))
    else:
        pairs = ((0, 1), (2, 2))
    for pos, k in pairs:
        for n in range(0, N_Q + 1):
            r = (n + 2) % 5
            if r == k: modes.append(["2d", pos, n, -1])
            elif r == 5 - k: modes.append(["2d", pos, n, 1])
    return modes


def make_collocation_pts():
    pts_edge = []
    for k in range(1, 15):
        s = mp.mpf(k) / 15
        ms = s * t_pi5; q2 = 1 + ms * ms
        xm = (1 - mp.sqrt(1 - rm * rm * q2)) / (rm * q2)
        for v in (mp.mpf("0.88"), mp.mpf("0.98")):
            pts_edge.append(mp.mpc(v * xm, ms * v * xm))
    pts_diag = []
    rV = mp.sqrt(mp.mpf("0.15838444"))
    for du in (mp.mpf("-0.04"), mp.mpf("0.0"), mp.mpf("0.04")):
        for dv in (mp.mpf("0.0"), mp.mpf("0.04")):
            pts_diag.append(mp.mpc(rV + du, dv) * (c_pi5 + 1j * s_pi5))
    return pts_edge, pts_diag


def eval_eig_basis(modes, lam, z, d):
    t2 = abs(z) ** 2
    rc = {}
    B = mp.zeros(d, len(modes))
    for j, (kind, pos, m, sgn) in enumerate(modes):
        if m not in rc: rc[m] = radial_poly(lam, m, t2)
        R = rc[m]; zm = z ** m
        if kind == "cos0":
            B[pos, j] = R * zm.real
        else:
            B[pos, j] = R * zm.real
            B[pos + 1, j] = sgn * R * zm.imag
    return B


def solve_pinned_lsq(A, pivot):
    """Given m x n matrix A (mp.matrix), pin c[pivot] = 1 and solve min ||A c||_2 via normal eqns!"""
    m, n = A.rows, A.cols
    cols = [j for j in range(n) if j != pivot]
    # Build B (m x (n-1)) and rhs = -A[:, pivot]
    B = mp.matrix([[A[i, j] for j in cols] for i in range(m)])
    b = mp.matrix([-A[i, pivot] for i in range(m)])
    BT = B.T
    G = BT * B
    rhs = BT * b
    x = mp.lu_solve(G, rhs)
    c = [mp.mpf(0)] * n
    c[pivot] = mp.mpf(1)
    for idx, j in enumerate(cols):
        c[j] = x[idx]
    res = A * mp.matrix(c)
    err = mp.sqrt(sum(res[i] ** 2 for i in range(m)))
    return c, err


def solve_eig_high_prec(nm, Rmats, lam_init, pts_edge, pts_diag):
    d = len(Rmats[0]); R3 = Rmats[2]; Gd = (Rmats[1] * Rmats[2]) ** 2
    modes = build_eig_modes(nm); n_m = len(modes)

    def build_matrix(lam):
        rows = []
        for z in pts_edge:
            D = R3 * eval_eig_basis(modes, lam, r3_map(z), d) - eval_eig_basis(modes, lam, z, d)
            for r in range(d): rows.append([D[r, c] for c in range(n_m)])
        for z in pts_diag:
            D = Gd * eval_eig_basis(modes, lam, gd_map(z), d) - eval_eig_basis(modes, lam, z, d)
            for r in range(d): rows.append([D[r, c] for c in range(n_m)])
        return mp.matrix(rows)

    # Pick pivot with largest |c| from float64 SVD at lam_init!
    A0 = build_matrix(mp.mpf(lam_init))
    A0_np = np.array([[float(A0[i, j]) for j in range(n_m)] for i in range(A0.rows)])
    # Also weight low-degree modes: pick smallest m mode with |v_j| > 0.05!
    _, _, vt = np.linalg.svd(A0_np)
    v0 = np.abs(vt[-1])
    # Pick lowest-m mode among modes with weight >= 0.02 * max:
    pivot = int(np.argmax(v0))
    for j in range(n_m):
        if modes[j][2] <= 4 and v0[j] > 0.01 * np.max(v0):
            pivot = j; break

    def obj(lam):
        _, err = solve_pinned_lsq(build_matrix(lam), pivot)
        return err

    lo, hi = mp.mpf(lam_init) - mp.mpf("2e-5"), mp.mpf(lam_init) + mp.mpf("2e-5")
    gr = (mp.sqrt(5) - 1) / 2
    x1 = hi - gr * (hi - lo); f1 = obj(x1)
    x2 = lo + gr * (hi - lo); f2 = obj(x2)
    for _ in range(95):
        if f1 < f2:
            hi, x2, f2 = x2, x1, f1
            x1 = hi - gr * (hi - lo); f1 = obj(x1)
        else:
            lo, x1, f1 = x1, x2, f2
            x2 = lo + gr * (hi - lo); f2 = obj(x2)
        if abs(hi - lo) < mp.mpf("1e-22"): break
    lam_opt = (lo + hi) / 2
    c, err = solve_pinned_lsq(build_matrix(lam_opt), pivot)
    nrm = mp.sqrt(sum(v * v for v in c))
    c = [v / nrm for v in c]
    return lam_opt, modes, c, err / nrm


def solve_Q_high_prec(nm, Rmats, pts_edge, pts_diag):
    d = len(Rmats[0]); R3 = Rmats[2]; Gd = (Rmats[1] * Rmats[2]) ** 2
    modes = build_Q_modes(nm); n_m = len(modes)

    def eval_B(z):
        B = mp.zeros(d, n_m)
        for j, (kind, pos, n, sgn) in enumerate(modes):
            zn = z ** n
            if kind == "1d": B[pos, j] = zn
            else: B[pos, j] = zn; B[pos + 1, j] = 1j * sgn * zn
        return B

    rows_A = []
    for z in pts_edge:
        B0 = eval_B(z)
        jac = ((1 - rm * rm) ** 2) / ((1 - rm * z) ** 4)
        B1 = eval_B(r3_map(z))
        B1c = mp.matrix([[mp.conj(B1[r, c]) * jac for c in range(n_m)] for r in range(d)])
        D = B1c - R3 * B0
        for r in range(d):
            rows_A.append([D[r, c].real for c in range(n_m)])
            rows_A.append([D[r, c].imag for c in range(n_m)])
    for z in pts_diag:
        B0 = eval_B(z)
        jac_d = ((1 - r_diag * r_diag) ** 2) / ((1 - mp.conj(m_diag) * z) ** 4)
        D = eval_B(gd_map(z)) * jac_d - Gd * B0
        for r in range(d):
            rows_A.append([D[r, c].real for c in range(n_m)])
            rows_A.append([D[r, c].imag for c in range(n_m)])

    A = mp.matrix(rows_A)
    A_np = np.array([[float(A[i, j]) for j in range(n_m)] for i in range(A.rows)])
    _, _, vt = np.linalg.svd(A_np)
    v0 = np.abs(vt[-1])
    pivot = int(np.argmax(v0))
    for j in range(n_m):
        if modes[j][2] <= 4 and v0[j] > 0.01 * np.max(v0):
            pivot = j; break
    c, err = solve_pinned_lsq(A, pivot)
    nrm = mp.sqrt(sum(v * v for v in c))
    c = [v / nrm for v in c]
    return modes, c, err / nrm


def main():
    t0 = time.time()
    reps = build_exact_reps_mp()
    pts_edge, pts_diag = make_collocation_pts()
    out = {"M_ang": M_ANG, "N_rad": N_RAD, "N_Q": N_Q, "tau_in": TAU_IN, "tau_out": TAU_OUT}
    for key, rnm, l_init in [
        ("rep6m",  "6-",  "1.916896882"),
        ("rep5p",  "5+",  "2.791666178"),
        ("rep5pp", "5p+", "5.903171124"),
    ]:
        t1 = time.time()
        lam, modes, coeffs, err = solve_eig_high_prec(rnm, reps[rnm], l_init, pts_edge, pts_diag)
        print(f"  {key:6s} ({rnm:3s}): lam = {mp.nstr(lam, 25)}, res = {mp.nstr(err, 6)}, {len(modes)} modes ({time.time()-t1:.1f}s)", flush=True)
        out[key] = {"lam": mp.nstr(lam, 32), "modes": modes, "coeffs": [mp.nstr(c, 32) for c in coeffs]}
    for key, rnm in [("Q_4p", "4+"), ("Q_5p", "5+")]:
        t1 = time.time()
        modes, coeffs, err = solve_Q_high_prec(rnm, reps[rnm], pts_edge, pts_diag)
        print(f"  {key:6s} ({rnm:3s}): res = {mp.nstr(err, 6)}, {len(modes)} modes ({time.time()-t1:.1f}s)", flush=True)
        out[key] = {"modes": modes, "coeffs": [mp.nstr(c, 32) for c in coeffs]}
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bring_certificates.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"Wrote {out_path} ({os.path.getsize(out_path)} bytes) in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
