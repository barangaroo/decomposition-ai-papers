#!/usr/bin/env python3
"""
Generate complete, zero-float exact algebraic certificates for Weil involution-eigenspace spherical designs:
  1. cert_p5_s2_9design.json         : p=5,  S^2,   60 pts, 1-orbit equal-weight 9-design
  2. cert_p13_s6_7design.json        : p=13, S^6, 1092 pts, 1-orbit equal-weight 7-design (P_48 + Q_24 + Krawczyk)
  3. cert_p17_s8_7design.json        : p=17, S^8, 2448 pts, 1-orbit equal-weight 7-design (exact polys + Krawczyk)
  4. cert_p13_s6_2orbit_9design.json : p=13, S^6, 2184 pts, 2-orbit equal-weight 9-design (exact polys + Krawczyk)
  5. cert_p17_s8_3orbit_9design.json : p=17, S^8, 7344 pts, 3-orbit equal-weight 9-design (exact polys + Krawczyk)

Every Krawczyk certificate stores:
  - exact integer harmonic polynomials (as lists of [coeff_int, exp_tuple]),
  - exact rational center x0 = [num/den, ...],
  - exact rational radius r = 1 / 10^45 (or similar),
  - exact rational approximate inverse Jacobian Y = [[num/den, ...], ...],
and is pre-checked here using exact Fraction interval arithmetic before being independently
verified by TWO separate clean-room zero-float verifiers!
"""
import json
import os
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize
import sympy as sp
import mpmath as mp

from extract_harmonic_basis import harmonic_projection_from_moments
from exact_weil_explore import RealWeilRep, mu_2k
from solve_exact_designs import compile_poly_fast, eval_terms_float, eval_terms_mp

OUT_DIR = os.path.dirname(os.path.abspath(__file__))

def poly_to_json_terms(expr, xs):
    poly = sp.Poly(expr, *xs)
    return [[str(int(c)), list(alpha)] for alpha, c in poly.terms()]

def mpf_to_frac(val, scale_exp=55):
    """Round an mpmath.mpf to an exact Fraction with denominator 10^scale_exp."""
    scale = 10 ** scale_exp
    n = int(mp.nint(val * scale))
    return Fraction(n, scale)

def frac_to_str(f):
    return f"{f.numerator}/{f.denominator}"

def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])

def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])

def iv_mul(a, b):
    p = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return (min(p), max(p))

def iv_pow(a, e):
    if e == 0:
        return (Fraction(1), Fraction(1))
    if e == 1:
        return a
    if e % 2 == 0:
        if a[0] <= 0 <= a[1]:
            m = max(-a[0], a[1])
            return (Fraction(0), m ** e)
        p1, p2 = a[0] ** e, a[1] ** e
        return (min(p1, p2), max(p1, p2))
    # Odd power is monotone increasing
    return (a[0] ** e, a[1] ** e)

def eval_terms_frac(terms, x_frac):
    tot = Fraction(0)
    for c, alpha in terms:
        t = Fraction(c)
        for xi, ei in zip(x_frac, alpha):
            if ei:
                t *= xi ** ei
        tot += t
    return tot

def eval_terms_iv(terms, x_iv):
    tot = (Fraction(0), Fraction(0))
    for c, alpha in terms:
        t = (Fraction(c), Fraction(c))
        for xi, ei in zip(x_iv, alpha):
            if ei:
                t = iv_mul(t, iv_pow(xi, ei))
        tot = iv_add(tot, t)
    return tot

def build_and_check_krawczyk_system(n_vars, eval_F_frac, eval_DF_iv, x_mp, Y_mp, center_digits=60, Y_digits=25, rad_exp=45):
    """Construct exact rational (x0, r, Y) and verify Krawczyk contraction in pure Fraction arithmetic!"""
    x0 = [mpf_to_frac(v, center_digits) for v in x_mp]
    Y = [[mpf_to_frac(Y_mp[i, j], Y_digits) for j in range(n_vars)] for i in range(n_vars)]
    r = Fraction(1, 10 ** rad_exp)
    box = [(c - r, c + r) for c in x0]

    # Evaluate exact F(x0) in Fraction
    Fx0 = eval_F_frac(x0)
    # Compute delta = ||Y * F(x0)||_inf
    YFx0 = [sum(Y[i][j] * Fx0[j] for j in range(n_vars)) for i in range(n_vars)]
    delta = max(abs(v) for v in YFx0)

    # Evaluate exact interval Jacobian J(box)
    J_iv = eval_DF_iv(box)
    # Compute M_iv = I - Y * J(box) and kappa = ||M_iv||_inf = max_i sum_j max(|lo|, |hi|)
    kappa = Fraction(0)
    for i in range(n_vars):
        row_sum = Fraction(0)
        for j in range(n_vars):
            s = (Fraction(0), Fraction(0))
            for k in range(n_vars):
                yik = Y[i][k]
                if yik != 0:
                    s = iv_add(s, iv_mul((yik, yik), J_iv[k][j]))
            mij = iv_sub((Fraction(1 if i == j else 0), Fraction(1 if i == j else 0)), s)
            row_sum += max(abs(mij[0]), abs(mij[1]))
        if row_sum > kappa:
            kappa = row_sum

    lhs = delta + kappa * r
    assert kappa < 1, f"Krawczyk failed: kappa = {float(kappa)} >= 1"
    assert lhs < r, f"Krawczyk failed: delta + kappa*r = {float(lhs)} >= r = {float(r)}"
    return {
        "n_vars": n_vars,
        "radius": frac_to_str(r),
        "center": [frac_to_str(c) for c in x0],
        "Y_inv_jac": [[frac_to_str(Y[i][j]) for j in range(n_vars)] for i in range(n_vars)],
        "verified_delta_float": float(delta),
        "verified_kappa_float": float(kappa),
        "verified_margin_ratio": float((r - lhs) / r),
    }

def generate_single_orbit_krawczyk(p, basis_polys, xs, seed_floats):
    """Polish seed_floats to 120 dps and generate exact rational Krawczyk certs for each orbit."""
    n = len(xs)
    compiled = [compile_poly_fast(expr, xs) for expr in basis_polys]
    assert len(compiled) == n - 1
    mp.mp.dps = 120

    def eval_F_frac(x):
        out = [eval_terms_frac(t, x) for t, _ in compiled]
        out.append(sum(v*v for v in x) - Fraction(1))
        return out

    def eval_DF_iv(box):
        J = []
        for _, dt in compiled:
            J.append([eval_terms_iv(dt[j], box) for j in range(n)])
        J.append([iv_mul((Fraction(2), Fraction(2)), box[j]) for j in range(n)])
        return J

    certs = []
    for x_fl in seed_floats:
        x = [mp.mpf(float(v)) for v in x_fl]
        nrm = mp.sqrt(sum(v*v for v in x))
        x = [v / nrm for v in x]
        for _ in range(30):
            F = [eval_terms_mp(t, x) for t, _ in compiled]
            F.append(sum(v*v for v in x) - 1)
            if max(abs(v) for v in F) < mp.mpf('1e-105'):
                break
            J = mp.matrix(n, n)
            for i, (_, dt) in enumerate(compiled):
                for j in range(n):
                    J[i, j] = eval_terms_mp(dt[j], x)
            for j in range(n):
                J[n - 1, j] = 2 * x[j]
            dx = mp.lu_solve(J, mp.matrix([-v for v in F]))
            x = [x[j] + dx[j] for j in range(n)]
        if x[0] < 0:
            x = [-v for v in x]
        # Compute J(x)^{-1}
        J = mp.matrix(n, n)
        for i, (_, dt) in enumerate(compiled):
            for j in range(n):
                J[i, j] = eval_terms_mp(dt[j], x)
        for j in range(n):
            J[n - 1, j] = 2 * x[j]
        Y = J ** -1
        kc = build_and_check_krawczyk_system(n, eval_F_frac, eval_DF_iv, x, Y)
        certs.append(kc)
    return certs

def find_distinct_single_orbits(p, basis_polys, xs, n_starts=200):
    rep = RealWeilRep(p)
    n = rep.m + 1
    compiled = [compile_poly_fast(expr, xs) for expr in basis_polys]
    W_fix = rep.W[:n, :n]
    Dg_fix = rep.mat_d(rep.g_prim)[:n, :n]
    cent = [np.eye(n)]
    queue = [np.eye(n)]
    while queue:
        A = queue.pop()
        for G in (W_fix, Dg_fix, -np.eye(n)):
            B = G @ A
            if not any(np.max(np.abs(B - C)) < 1e-9 for C in cent):
                cent.append(B)
                queue.append(B)

    def obj(u):
        nr = np.linalg.norm(u)
        x = u / nr
        vals = [eval_terms_float(t, x) for t, _ in compiled]
        f = sum(v*v for v in vals)
        gx = np.zeros(n)
        for v, (_, dt) in zip(vals, compiled):
            for j in range(n):
                gx[j] += 2.0 * v * eval_terms_float(dt[j], x)
        return f, (gx - np.dot(gx, x)*x) / nr

    rng = np.random.default_rng(2026 + p)
    orbits = []
    for _ in range(n_starts):
        u0 = rng.normal(size=n)
        res = minimize(obj, u0, jac=True, method='BFGS', options={'gtol': 1e-13, 'maxiter': 500})
        if res.fun < 1e-18:
            x = res.x / np.linalg.norm(res.x)
            if not any(any(np.linalg.norm(C @ x - r) < 1e-5 for C in cent) for r in orbits):
                orbits.append(x)
    return orbits

def main():
    # =========================================================================
    # 1. p = 5 (S^2, 60 pts, 1-orbit equal-weight 9-design)
    # =========================================================================
    print("\n[1/5] Generating cert_p5_s2_9design.json...")
    xs5, b5 = harmonic_projection_from_moments(5, max_deg=6)
    orbs5 = find_distinct_single_orbits(5, b5[6], xs5, n_starts=30)
    kcerts5 = generate_single_orbit_krawczyk(5, b5[6], xs5, orbs5)
    cert5 = {
        "name": "p5_s2_60pt_single_orbit_9design",
        "p": 5, "d": 3, "m": 1, "strength": 9, "num_orbits": 1, "orbit_size": 60, "total_points": 60,
        "antipodal_lines": 30,
        "minpoly_t1_coeffs_asc": ["-16", "0", "120", "0", "-90", "-42", "5"],
        "minpoly_usym_coeffs_asc": ["-328", "1260", "-1470", "525"],
        "harmonic_polys_FixJ": [{"deg": 6, "terms": poly_to_json_terms(b5[6][0], xs5)}],
        "krawczyk_orbits": kcerts5,
    }
    with open(os.path.join(OUT_DIR, "cert_p5_s2_9design.json"), "w") as f:
        json.dump(cert5, f, indent=2)
    print(f"  p=5 DONE: {len(kcerts5)} real orbits Krawczyk-certified (kappa max={max(c['verified_kappa_float'] for c in kcerts5):.2e})")

    # =========================================================================
    # 2. p = 13 (S^6, 1,092 pts, 1-orbit equal-weight 7-design)
    #    Enrich existing cert_p13_s6_7design.json (which has P_48, Q_24, e2, e3, D)!
    # =========================================================================
    print("\n[2/5] Enriching cert_p13_s6_7design.json with exact polys + all 8 Krawczyk orbits...")
    xs13, b13 = harmonic_projection_from_moments(13, max_deg=8)
    orbs13 = find_distinct_single_orbits(13, b13[4] + b13[6], xs13, n_starts=200)
    assert len(orbs13) == 8, f"Expected 8 orbits for p=13, got {len(orbs13)}"
    kcerts13 = generate_single_orbit_krawczyk(13, b13[4] + b13[6], xs13, orbs13)
    p13_path = os.path.join(OUT_DIR, "cert_p13_s6_7design.json")
    with open(p13_path, "r") as f:
        cert13 = json.load(f)
    cert13["name"] = "p13_s6_1092pt_single_orbit_7design"
    cert13["m"] = 3
    cert13["strength"] = 7
    cert13["num_orbits"] = 1
    cert13["total_points"] = 1092
    cert13["harmonic_polys_FixJ"] = [
        {"deg": 4, "terms": poly_to_json_terms(b13[4][0], xs13)},
        {"deg": 6, "terms": poly_to_json_terms(b13[6][0], xs13)},
        {"deg": 6, "terms": poly_to_json_terms(b13[6][1], xs13)},
    ]
    cert13["krawczyk_orbits"] = kcerts13
    with open(p13_path, "w") as f:
        json.dump(cert13, f, indent=2)
    print(f"  p=13 7-design DONE: 8 real orbits Krawczyk-certified (kappa max={max(c['verified_kappa_float'] for c in kcerts13):.2e})")

    # =========================================================================
    # 3. p = 17 (S^8, 2,448 pts, 1-orbit equal-weight 7-design)
    # =========================================================================
    print("\n[3/5] Generating cert_p17_s8_7design.json with exact polys + all 12 Krawczyk orbits...")
    xs17, b17 = harmonic_projection_from_moments(17, max_deg=6)
    orbs17 = find_distinct_single_orbits(17, b17[4] + b17[6], xs17, n_starts=200)
    kcerts17 = generate_single_orbit_krawczyk(17, b17[4] + b17[6], xs17, orbs17)
    cert17 = {
        "name": "p17_s8_2448pt_single_orbit_7design",
        "p": 17, "d": 9, "m": 4, "strength": 7, "num_orbits": 1, "orbit_size": 2448, "total_points": 2448,
        "antipodal_lines": 1224,
        "harmonic_polys_FixJ": [
            {"deg": 4, "terms": poly_to_json_terms(b17[4][0], xs17)},
            {"deg": 6, "terms": poly_to_json_terms(b17[6][0], xs17)},
            {"deg": 6, "terms": poly_to_json_terms(b17[6][1], xs17)},
            {"deg": 6, "terms": poly_to_json_terms(b17[6][2], xs17)},
        ],
        "krawczyk_orbits": kcerts17,
    }
    with open(os.path.join(OUT_DIR, "cert_p17_s8_7design.json"), "w") as f:
        json.dump(cert17, f, indent=2)
    print(f"  p=17 7-design DONE: {len(kcerts17)} real orbits Krawczyk-certified (kappa max={max(c['verified_kappa_float'] for c in kcerts17):.2e})")

    # =========================================================================
    # 4. p = 13 (S^6, 2,184 pts, 2-orbit EQUAL-WEIGHT 9-design in Fix(J)^2)
    # =========================================================================
    print("\n[4/5] Generating cert_p13_s6_2orbit_9design.json...")
    polys9_13 = b13[4] + b13[6] + b13[8]
    compiled9 = [compile_poly_fast(expr, xs13) for expr in polys9_13]
    assert len(compiled9) == 6
    n4 = 4

    def obj9_2orb(params):
        u_raw, v_raw = params[:4], params[4:]
        nu, nv = np.linalg.norm(u_raw), np.linalg.norm(v_raw)
        u, v = u_raw/nu, v_raw/nv
        vals = [eval_terms_float(t, u) + eval_terms_float(t, v) for t, _ in compiled9]
        f = sum(val*val for val in vals)
        gu, gv = np.zeros(4), np.zeros(4)
        for val, (_, dt) in zip(vals, compiled9):
            for j in range(4):
                gu[j] += 2.0 * val * eval_terms_float(dt[j], u)
                gv[j] += 2.0 * val * eval_terms_float(dt[j], v)
        return f, np.concatenate([(gu - np.dot(gu, u)*u)/nu, (gv - np.dot(gv, v)*v)/nv])

    # Build full centralizer C_G(d(iota)) on Fix(J) (6 projective matrices: <d(2), W>) for strict pair deduplication!
    rep13_dedup = RealWeilRep(13)
    W_fix13 = rep13_dedup.W[:4, :4]
    D2_fix13 = rep13_dedup.mat_d(2)[:4, :4]
    cent13 = []
    cur_d = np.eye(4)
    for _ in range(3):
        cent13.append(cur_d.copy())
        cent13.append((W_fix13 @ cur_d).copy())
        cur_d = D2_fix13 @ cur_d

    def same_orbit_13(a, b):
        return any(abs(float(np.dot(a, M @ b))) > 1.0 - 1e-6 for M in cent13)

    rng = np.random.default_rng(99913)
    sols9 = []
    for _ in range(30):
        res = minimize(obj9_2orb, rng.normal(size=8), jac=True, method='BFGS', options={'gtol': 1e-13, 'maxiter': 800})
        if res.fun < 1e-18:
            u = res.x[:4] / np.linalg.norm(res.x[:4])
            v = res.x[4:] / np.linalg.norm(res.x[4:])
            if same_orbit_13(u, v):
                continue
            dup = False
            for u0, v0 in sols9:
                if (same_orbit_13(u, u0) and same_orbit_13(v, v0)) or (same_orbit_13(u, v0) and same_orbit_13(v, u0)):
                    dup = True
                    break
            if not dup:
                sols9.append((u, v))
            if len(sols9) >= 2:
                break

    mp.mp.dps = 120
    def eval_F9_frac(x):
        u, v = x[:4], x[4:]
        out = [eval_terms_frac(t, u) + eval_terms_frac(t, v) for t, _ in compiled9]
        out.append(sum(z*z for z in u) - Fraction(1))
        out.append(sum(z*z for z in v) - Fraction(1))
        return out

    def eval_DF9_iv(box):
        bu, bv = box[:4], box[4:]
        J = []
        for _, dt in compiled9:
            row = [eval_terms_iv(dt[j], bu) for j in range(4)] + [eval_terms_iv(dt[j], bv) for j in range(4)]
            J.append(row)
        J.append([iv_mul((Fraction(2), Fraction(2)), bu[j]) for j in range(4)] + [(Fraction(0), Fraction(0))] * 4)
        J.append([(Fraction(0), Fraction(0))] * 4 + [iv_mul((Fraction(2), Fraction(2)), bv[j]) for j in range(4)])
        return J

    kcerts9_13 = []
    for u_fl, v_fl in sols9:
        x = [mp.mpf(float(z)) for z in u_fl] + [mp.mpf(float(z)) for z in v_fl]
        for _ in range(30):
            u, v = x[:4], x[4:]
            F = [eval_terms_mp(t, u) + eval_terms_mp(t, v) for t, _ in compiled9]
            F.append(sum(z*z for z in u) - 1)
            F.append(sum(z*z for z in v) - 1)
            if max(abs(z) for z in F) < mp.mpf('1e-105'):
                break
            J = mp.matrix(8, 8)
            for i, (_, dt) in enumerate(compiled9):
                for j in range(4):
                    J[i, j] = eval_terms_mp(dt[j], u)
                    J[i, 4 + j] = eval_terms_mp(dt[j], v)
            for j in range(4):
                J[6, j] = 2 * u[j]
                J[7, 4 + j] = 2 * v[j]
            dx = mp.lu_solve(J, mp.matrix([-z for z in F]))
            x = [x[j] + dx[j] for j in range(8)]
        if x[0] < 0:
            x[:4] = [-z for z in x[:4]]
        if x[4] < 0:
            x[4:] = [-z for z in x[4:]]
        u, v = x[:4], x[4:]
        J = mp.matrix(8, 8)
        for i, (_, dt) in enumerate(compiled9):
            for j in range(4):
                J[i, j] = eval_terms_mp(dt[j], u)
                J[i, 4 + j] = eval_terms_mp(dt[j], v)
        for j in range(4):
            J[6, j] = 2 * u[j]
            J[7, 4 + j] = 2 * v[j]
        Y = J ** -1
        kc = build_and_check_krawczyk_system(8, eval_F9_frac, eval_DF9_iv, x, Y)
        kcerts9_13.append(kc)

    cert9_13 = {
        "name": "p13_s6_2184pt_2orbit_equal_weight_9design",
        "p": 13, "d": 7, "m": 3, "strength": 9, "num_orbits": 2, "orbit_size": 1092, "total_points": 2184,
        "antipodal_lines": 1092,
        "harmonic_polys_FixJ": [
            {"deg": 4, "terms": poly_to_json_terms(b13[4][0], xs13)},
            {"deg": 6, "terms": poly_to_json_terms(b13[6][0], xs13)},
            {"deg": 6, "terms": poly_to_json_terms(b13[6][1], xs13)},
            {"deg": 8, "terms": poly_to_json_terms(b13[8][0], xs13)},
            {"deg": 8, "terms": poly_to_json_terms(b13[8][1], xs13)},
            {"deg": 8, "terms": poly_to_json_terms(b13[8][2], xs13)},
        ],
        "krawczyk_pairs": kcerts9_13,
    }
    with open(os.path.join(OUT_DIR, "cert_p13_s6_2orbit_9design.json"), "w") as f:
        json.dump(cert9_13, f, indent=2)
    print(f"  p=13 2-orbit 9-design DONE: {len(kcerts9_13)} pairs Krawczyk-certified (kappa max={max(c['verified_kappa_float'] for c in kcerts9_13):.2e})")

    # =========================================================================
    # 5. p = 17 (S^8, 7,344 pts, 3-orbit EQUAL-WEIGHT 9-design in Fix(J)^3)
    #    10 exact harmonic invariants (deg 4:1, deg 6:3, deg 8:6) + 3 unit-sphere eqs
    #    + 2 clean coordinate pins (u_1 = 0, v_1 = 0) = 15 eqs in 15 vars!
    # =========================================================================
    print("\n[5/5] Extracting H_8^G for p=17 and generating cert_p17_s8_3orbit_9design.json...")
    xs17_8, b17_8 = harmonic_projection_from_moments(17, max_deg=8)
    polys9_17 = b17_8[4] + b17_8[6] + b17_8[8]
    assert len(polys9_17) == 10
    compiled9_17 = [compile_poly_fast(expr, xs17_8) for expr in polys9_17]

    # Pin u[1] = 0 and v[1] = 0 (indices 1 and 6 in 15-var vector [u0..u4, v0..v4, w0..w4])!
    # Wait: optimize in the 13 free variables (u0,u2,u3,u4, v0,v2,v3,v4, w0,w1,w2,w3,w4) -> 10 eqs in 10 projective vars!
    def unpack13(p13):
        u = np.array([p13[0], 0.0, p13[1], p13[2], p13[3]])
        v = np.array([p13[4], 0.0, p13[5], p13[6], p13[7]])
        w = np.array(p13[8:13])
        return u, v, w

    def obj9_3orb17(p13):
        u_r, v_r, w_r = unpack13(p13)
        nu, nv, nw = np.linalg.norm(u_r), np.linalg.norm(v_r), np.linalg.norm(w_r)
        u, v, w = u_r/nu, v_r/nv, w_r/nw
        vals = [eval_terms_float(t, u) + eval_terms_float(t, v) + eval_terms_float(t, w) for t, _ in compiled9_17]
        f = sum(val*val for val in vals)
        gu, gv, gw = np.zeros(5), np.zeros(5), np.zeros(5)
        for val, (_, dt) in zip(vals, compiled9_17):
            for j in range(5):
                gu[j] += 2.0 * val * eval_terms_float(dt[j], u)
                gv[j] += 2.0 * val * eval_terms_float(dt[j], v)
                gw[j] += 2.0 * val * eval_terms_float(dt[j], w)
        gu = (gu - np.dot(gu, u)*u) / nu
        gv = (gv - np.dot(gv, v)*v) / nv
        gw = (gw - np.dot(gw, w)*w) / nw
        return f, np.array([gu[0], gu[2], gu[3], gu[4], gv[0], gv[2], gv[3], gv[4], gw[0], gw[1], gw[2], gw[3], gw[4]])

    rng17 = np.random.default_rng(17009)
    sol17_3 = None
    for trial in range(40):
        res = minimize(obj9_3orb17, rng17.normal(size=13), jac=True, method='BFGS', options={'gtol': 1e-13, 'maxiter': 1000})
        if res.fun < 1e-18:
            u, v, w = unpack13(res.x)
            u /= np.linalg.norm(u); v /= np.linalg.norm(v); w /= np.linalg.norm(w)
            sol17_3 = (u, v, w)
            print(f"  Found pinned (u1=v1=0) 3-orbit S^8 9-design on trial {trial+1} (f={res.fun:.2e})!")
            break
    assert sol17_3 is not None, "Did not find pinned u1=v1=0 3-orbit S^8 9-design in 40 starts"

    # Polish in 13 active vars (keeping u[1] == 0, v[1] == 0 IDENTICALLY!)
    mp.mp.dps = 120
    u_fl, v_fl, w_fl = sol17_3
    # Active 13 vars: [u0, u2, u3, u4, v0, v2, v3, v4, w0, w1, w2, w3, w4]
    def expand13(z13, zero):
        return ([z13[0], zero, z13[1], z13[2], z13[3]],
                [z13[4], zero, z13[5], z13[6], z13[7]],
                list(z13[8:13]))

    z = [mp.mpf(float(val)) for val in [u_fl[0], u_fl[2], u_fl[3], u_fl[4],
                                        v_fl[0], v_fl[2], v_fl[3], v_fl[4],
                                        w_fl[0], w_fl[1], w_fl[2], w_fl[3], w_fl[4]]]
    for _ in range(30):
        u, v, w = expand13(z, mp.mpf(0))
        F = [eval_terms_mp(t, u) + eval_terms_mp(t, v) + eval_terms_mp(t, w) for t, _ in compiled9_17]
        F.append(sum(a*a for a in u) - 1)
        F.append(sum(a*a for a in v) - 1)
        F.append(sum(a*a for a in w) - 1)
        if max(abs(a) for a in F) < mp.mpf('1e-105'):
            break
        J = mp.matrix(13, 13)
        u_map = [0, 2, 3, 4]
        for i, (_, dt) in enumerate(compiled9_17):
            for c_idx, j in enumerate(u_map):
                J[i, c_idx] = eval_terms_mp(dt[j], u)
                J[i, 4 + c_idx] = eval_terms_mp(dt[j], v)
            for j in range(5):
                J[i, 8 + j] = eval_terms_mp(dt[j], w)
        for c_idx, j in enumerate(u_map):
            J[10, c_idx] = 2 * u[j]
            J[11, 4 + c_idx] = 2 * v[j]
        for j in range(5):
            J[12, 8 + j] = 2 * w[j]
        dz = mp.lu_solve(J, mp.matrix([-a for a in F]))
        z = [z[k] + dz[k] for k in range(13)]

    u, v, w = expand13(z, mp.mpf(0))
    J = mp.matrix(13, 13)
    u_map = [0, 2, 3, 4]
    for i, (_, dt) in enumerate(compiled9_17):
        for c_idx, j in enumerate(u_map):
            J[i, c_idx] = eval_terms_mp(dt[j], u)
            J[i, 4 + c_idx] = eval_terms_mp(dt[j], v)
        for j in range(5):
            J[i, 8 + j] = eval_terms_mp(dt[j], w)
    for c_idx, j in enumerate(u_map):
        J[10, c_idx] = 2 * u[j]
        J[11, 4 + c_idx] = 2 * v[j]
    for j in range(5):
        J[12, 8 + j] = 2 * w[j]
    Y13 = J ** -1

    def eval_F13_frac(z13):
        uf, vf, wf = expand13(z13, Fraction(0))
        out = [eval_terms_frac(t, uf) + eval_terms_frac(t, vf) + eval_terms_frac(t, wf) for t, _ in compiled9_17]
        out.append(sum(a*a for a in uf) - Fraction(1))
        out.append(sum(a*a for a in vf) - Fraction(1))
        out.append(sum(a*a for a in wf) - Fraction(1))
        return out

    def eval_DF13_iv(box13):
        z0 = (Fraction(0), Fraction(0))
        bu, bv, bw = expand13(box13, z0)
        J_iv = []
        for _, dt in compiled9_17:
            row = ([eval_terms_iv(dt[j], bu) for j in u_map]
                   + [eval_terms_iv(dt[j], bv) for j in u_map]
                   + [eval_terms_iv(dt[j], bw) for j in range(5)])
            J_iv.append(row)
        J_iv.append([iv_mul((Fraction(2), Fraction(2)), bu[j]) for j in u_map] + [z0]*9)
        J_iv.append([z0]*4 + [iv_mul((Fraction(2), Fraction(2)), bv[j]) for j in u_map] + [z0]*5)
        J_iv.append([z0]*8 + [iv_mul((Fraction(2), Fraction(2)), bw[j]) for j in range(5)])
        return J_iv

    kc17_3 = build_and_check_krawczyk_system(13, eval_F13_frac, eval_DF13_iv, z, Y13)
    cert9_17 = {
        "name": "p17_s8_7344pt_3orbit_equal_weight_9design",
        "p": 17, "d": 9, "m": 4, "strength": 9, "num_orbits": 3, "orbit_size": 2448, "total_points": 7344,
        "antipodal_lines": 3672,
        "pinned_coords": {"u_1": "0", "v_1": "0"},
        "harmonic_polys_FixJ": [
            {"deg": 4, "terms": poly_to_json_terms(b17_8[4][0], xs17_8)},
        ] + [{"deg": 6, "terms": poly_to_json_terms(e, xs17_8)} for e in b17_8[6]]
          + [{"deg": 8, "terms": poly_to_json_terms(e, xs17_8)} for e in b17_8[8]],
        "krawczyk_triples_13var": [kc17_3],
    }
    with open(os.path.join(OUT_DIR, "cert_p17_s8_3orbit_9design.json"), "w") as f:
        json.dump(cert9_17, f, indent=2)
    print(f"  p=17 3-orbit 9-design DONE: Krawczyk-certified (kappa={kc17_3['verified_kappa_float']:.2e}, delta={kc17_3['verified_delta_float']:.2e})")
    print("\nALL 5 EXACT ALGEBRAIC CERTIFICATES GENERATED AND PRE-VERIFIED!")

if __name__ == "__main__":
    main()
