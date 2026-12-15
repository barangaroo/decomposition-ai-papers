#!/usr/bin/env python3
"""Independent clean-room verifier for all Belyi covers, local bounds,
archimedean R_arch(b) Rouche enclosures, and height cutoffs in Theorems A, B, C.

Uses exact rational linear-form arithmetic (verify/exactlib.py: LL) + outward-rounded
mpmath.iv (50-digit precision) and an independent degree-12 factorization Rouche proof
for Gamma(2) cap Gamma_0(3):
    4*N0(v) - 27*b*D0(v) = (H(v) - i*t*K(v)) * (H(v) + i*t*K(v)),  t = sqrt(27*(1 - b)).

Refuses python -O (assertions required).
"""
if not __debug__:
    raise RuntimeError("verify_covers.py requires assertions; do not run with -O.")

import json
import os
import sys
import time
from fractions import Fraction as Fr

import mpmath as mp
from mpmath import iv
import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exactlib as el

mp.mp.dps = 50
iv.dps = 50

S_0 = el.LL.const(0)
S_U1 = el.LL.log(2) * Fr(1, 2)
S_H0 = (el.LL.log(2) - el.LL.log(3) * Fr(1, 2)) * Fr(1, 2)  # (1/2) log(2/sqrt(3))
S_H1 = S_H0 + el.LL.log(3) * Fr(1, 2)                      # (1/2) log(2*sqrt(3))

LOG2 = iv.log(iv.mpf(2))
LOG3 = iv.log(iv.mpf(3))
PI_IV = iv.pi


def F_iv(q):
    q = Fr(q)
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def to_f(x):
    return float(mp.mpf(x.b)) if hasattr(x, "b") else float(x)


def fmt_hi(x, n=6):
    return mp.nstr(mp.mpf(x.b) if hasattr(x, "b") else mp.mpf(x), n)


def int_min_lines_LL(u0, u1, lines):
    """Exact LL value of int_{u0}^{u1} min_{(m,b)} (m*u + b) du/u^2."""
    u0, u1 = Fr(u0), Fr(u1)
    if u1 <= u0:
        return el.LL()
    pts = {u0, u1}
    for i in range(len(lines)):
        m1, b1 = lines[i]
        for j in range(i + 1, len(lines)):
            m2, b2 = lines[j]
            if m1 != m2:
                u = (b2 - b1) / (m1 - m2)
                if u0 < u < u1:
                    pts.add(u)
    pts = sorted(pts)
    tot = el.LL()
    for a, b in zip(pts[:-1], pts[1:]):
        um = (a + b) / 2
        bm, bb = min(lines, key=lambda mb: mb[0] * um + mb[1])
        for z in (a, b):
            assert bm * z + bb == min(m * z + ic for m, ic in lines)
        tot = tot + el.LL.log(b / a) * bm + el.LL.const(bb * (Fr(1, a) - Fr(1, b)))
    return tot


def paired_gain_LL(profile, p, c, d, S_LL, w):
    """Exact LL lower bound on local gain using Paper 1 Lemma 4.2(i)-(ii) and eq. (4.15)."""
    p = int(p)
    c, d, w = Fr(c), Fr(d), Fr(w)
    assert c >= 0 and d <= c and w >= 0
    R = el.R_of(profile)
    zmax = max(Fr(zh) for _, zh, _ in profile)
    kmax = 1
    while Fr(p) ** kmax <= zmax:
        kmax += 1
    kmax += 1  # guarantee p**k * u > zmax for k >= kmax

    def a_of(z):
        for zl, zh, r in profile:
            if Fr(zl) <= z < Fr(zh):
                return r
        return 0

    pts = {Fr(1), Fr(p)}
    for zl, zh, _ in profile:
        for e in (Fr(zl), Fr(zh)):
            pk = 1
            for _ in range(kmax + 1):
                v = e / pk
                if 1 < v < p:
                    pts.add(v)
                pk *= p
    if w > 0 and c > 0:
        uc = c / w
        if 1 < uc < p:
            pts.add(uc)
    pts = sorted(pts)

    tot = el.LL()
    for u0, u1 in zip(pts[:-1], pts[1:]):
        um = (u0 + u1) / 2
        a = [a_of((p ** k) * um) for k in range(kmax + 1)]
        if w == 0:
            du = Fr(1, u0) - Fr(1, u1)
            ell = max(Fr(0), -d)
            if a[0] == 2 and a[1] == 2:
                val = min(Fr(0), (2 - (p + 1) * ell) / p)
                for k in range(2, kmax + 1):
                    if a[k] == 2:
                        val += -ell / (p ** k)
                tot = tot + el.LL.const(val * du)
            elif a[0] == 2:
                bonus = sum(Fr(1, p ** k) for k in range(1, kmax + 1) if a[k] == 1)
                val = min(Fr(0), -ell + bonus)
                for k in range(1, kmax + 1):
                    if a[k] == 2:
                        val += -ell / (p ** k)
                tot = tot + el.LL.const(val * du)
            else:
                if a[1] == 2 and a[2] == 2:
                    val = Fr(1, p) * min(Fr(0), (2 - (p + 1) * ell) / p)
                    for k in range(3, kmax + 1):
                        if a[k] == 2:
                            val += -ell / (p ** k)
                    tot = tot + el.LL.const(val * du)
                elif a[1] == 2:
                    bonus = sum(Fr(1, p ** (k - 1)) for k in range(2, kmax + 1) if a[k] == 1)
                    val = Fr(1, p) * min(Fr(0), -ell + bonus)
                    for k in range(2, kmax + 1):
                        if a[k] == 2:
                            val += -ell / (p ** k)
                    tot = tot + el.LL.const(val * du)
                else:
                    for k in range(2, kmax + 1):
                        if a[k] == 2:
                            tot = tot + el.LL.const(-ell * du / (p ** k))
        else:
            if a[0] == 2 and a[1] == 1 and w * um <= c:
                jlines = [
                    (w / 2, c / p),
                    (w / 2, d + Fr(1, p)),
                    (3 * w / 2, Fr(2, p)),
                    (-w / 2, d + (c + 1) / p),
                ]
                tot = tot + int_min_lines_LL(u0, u1, jlines)
                k_start = 2
            else:
                k_start = 0
            for k in range(k_start, kmax + 1):
                pk = p ** k
                if a[k] == 1:
                    tot = tot + int_min_lines_LL(u0, u1, [(pk * w / 2, Fr(0)), (-pk * w / 2, c)]) / pk
                elif a[k] == 2:
                    tot = tot + int_min_lines_LL(u0, u1, [(pk * w, Fr(0)), (Fr(0), d), (-pk * w, 2 * c)]) / pk
    return (tot - S_LL * w) / R


def O_p_LL(profile, p, ell):
    return paired_gain_LL(profile, p, Fr(0), -Fr(ell), S_0, Fr(0))


def best_gain_LL(profile, p, c, d, S_LL, paired=False):
    """Find rational w maximizing certified lower bound, returning (LL_val, w)."""
    c = Fr(c)
    fn = (lambda w: paired_gain_LL(profile, p, c, d, S_LL, w)) if paired else (lambda w: el.gain(profile, w, c, d, S_LL))
    if c <= 0:
        return fn(Fr(0)), Fr(0)
    best_lo = None
    best_w = Fr(0)
    steps = max(20, int(float(c) * 20) + 5)
    for k in range(steps + 1):
        w = Fr(k, 20)
        lo = fn(w).iv().a
        if best_lo is None or lo > best_lo:
            best_lo, best_w = lo, w
    ctr = best_w
    for dk in range(-8, 9):
        w = ctr + Fr(dk, 100)
        if w < 0:
            continue
        lo = fn(w).iv().a
        if lo > best_lo:
            best_lo, best_w = lo, w
    return fn(best_w), best_w


# ==============================================================================
# STEP 1: SYMBOLIC VERIFICATION OF BELYI COVERS, METRICS, RAMIFICATION, BAD PRIMES
# ==============================================================================
def verify_symbolic():
    v, B, C = sp.symbols("v B C")
    # 1a. D_2: 4*C*v^2 - B*(v^2 - 1)^2 = 0
    N_D2 = (v ** 2 - 1) ** 2
    D_D2 = 4 * v ** 2
    assert sp.expand(N_D2 + D_D2 - (v ** 2 + 1) ** 2) == 0
    assert sp.factorint(abs(int(sp.resultant(N_D2, D_D2, v)))) == {2: 8}
    # Metric I_2: det = 1, short flags (0,1),(1,0) -> norm^2 = 1 -> S_0 = 0; long (1,1),(-1,1) -> norm^2 = 2 -> S_U1 = (1/2)log2
    G_I2 = sp.Matrix([[1, 0], [0, 1]])
    assert G_I2.det() == 1
    for vec in [(0, 1), (1, 0)]:
        x = sp.Matrix(vec)
        assert (x.T * G_I2 * x)[0] == 1
    for vec in [(1, 1), (-1, 1)]:
        x = sp.Matrix(vec)
        assert (x.T * G_I2 * x)[0] == 2

    # 1b. C_6 / F_12 over Q
    z3 = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
    z3_2 = sp.Rational(-1, 2) - sp.I * sp.sqrt(3) / 2
    F12 = sp.expand((C * (v - z3) ** 6 + B * (v - z3_2) ** 6) * (B * (v - z3) ** 6 + C * (v - z3_2) ** 6))
    assert not F12.has(sp.I) and not F12.has(sp.sqrt(3))
    assert sp.expand(F12.subs(B, -C) - 27 * C ** 2 * v ** 2 * (v - 1) ** 2 * (v + 1) ** 2 * (v + 2) ** 2 * (2 * v + 1) ** 2) == 0
    assert sp.expand(F12.subs(B, 0) - C ** 2 * (v ** 2 + v + 1) ** 6) == 0
    assert sp.expand(F12.subs(C, 0) - B ** 2 * (v ** 2 + v + 1) ** 6) == 0
    G_hex_p = (2 / sp.sqrt(3)) * sp.Matrix([[1, sp.Rational(1, 2)], [sp.Rational(1, 2), 1]])
    assert sp.simplify(G_hex_p.det() - 1) == 0
    for vec in [(0, 1), (1, 0), (-1, 1)]:
        x = sp.Matrix(vec)
        assert sp.simplify((x.T * G_hex_p * x)[0] - 2 / sp.sqrt(3)) == 0
    for vec in [(1, 1), (-2, 1), (-1, 2)]:
        x = sp.Matrix(vec)
        assert sp.simplify((x.T * G_hex_p * x)[0] - 2 * sp.sqrt(3)) == 0

    # 1c. Gamma(2) cap Gamma_0(3): degree 24 over Q and exact degree-12 factorization!
    g = sp.expand((v ** 2 - v + 1) * (v ** 6 - 3 * v ** 5 + 60 * v ** 4 - 115 * v ** 3 + 60 * v ** 2 - 3 * v + 1))
    N0 = sp.expand(g ** 3)
    K = sp.expand(v * (v - 1) * (v - 2) ** 3 * (v + 1) ** 3 * (2 * v - 1) ** 3)
    D0 = sp.expand(K ** 2)
    fM1 = v ** 4 - 14 * v ** 3 + 24 * v ** 2 - 14 * v + 1
    fM2 = v ** 4 + 10 * v ** 3 - 12 * v ** 2 + 4 * v - 2
    fM3 = 2 * v ** 4 - 4 * v ** 3 + 12 * v ** 2 - 10 * v - 1
    H = sp.expand(fM1 * fM2 * fM3)
    M0 = sp.expand(H ** 2)
    assert sp.expand(4 * N0 - 27 * D0 - M0) == 0
    # Verify exact factorization: 4*N0 - 27*b*D0 = H^2 + 27*(1 - b)*K^2
    b_s = sp.Symbol("b")
    assert sp.expand((4 * N0 - 27 * b_s * D0) - (H ** 2 + 27 * (1 - b_s) * K ** 2)) == 0
    # Verify S_3 invariance and bad primes = {2, 3}
    assert sp.simplify((4 * N0 / (27 * D0)).subs(v, 1 - v) - 4 * N0 / (27 * D0)) == 0
    assert sp.simplify((4 * N0 / (27 * D0)).subs(v, 1 / v) - 4 * N0 / (27 * D0)) == 0
    assert set(sp.factorint(abs(int(sp.resultant(4 * N0, 27 * D0, v)))).keys()) == {2, 3}
    # Metric G_hex_m = (2/sqrt 3)[[1, -1/2], [-1/2, 1]]
    G_hex_m = (2 / sp.sqrt(3)) * sp.Matrix([[1, sp.Rational(-1, 2)], [sp.Rational(-1, 2), 1]])
    assert sp.simplify(G_hex_m.det() - 1) == 0
    for vec in [(0, 1), (1, 0), (1, 1)]:
        x = sp.Matrix(vec)
        assert sp.simplify((x.T * G_hex_m * x)[0] - 2 / sp.sqrt(3)) == 0
    for vec in [(2, 1), (-1, 1), (1, 2)]:
        x = sp.Matrix(vec)
        assert sp.simplify((x.T * G_hex_m * x)[0] - 2 * sp.sqrt(3)) == 0

    H_c = [int(c) for c in sp.Poly(H, v).all_coeffs()]
    K_raw = [int(c) for c in sp.Poly(K, v).all_coeffs()]
    K_c = [0] * (13 - len(K_raw)) + K_raw
    g_c = [int(c) for c in sp.Poly(g, v).all_coeffs()]
    assert len(H_c) == 13 and len(K_c) == 13 and H_c[0] == 2
    print("[PASS] Step 1: Symbolic verification of D_2, C_6, Gamma(2) cap Gamma_0(3), SL_2(R) metrics, and degree-12 factorization H^2 + 27(1-b)K^2")
    return H_c, K_c, g_c, [int(c) for c in sp.Poly(4 * N0, v).all_coeffs()], [0, 0] + [int(c) for c in sp.Poly(27 * D0, v).all_coeffs()]


# ==============================================================================
# STEP 2: INDEPENDENT FAST DEGREE-12 INTERVAL ROUCHE PROOF OF R_arch(b) ON [-1, 1]
# ==============================================================================
def eval_poly_iv(coeffs, z):
    res = iv.mpc(0)
    for c in coeffs:
        res = res * z + c
    return res


def certify_R_arch_deg12(H_c, K_c, g_c, N4_c, D27_c):
    """
    Independent degree-12 Rouche certification of R_arch(b) for ALL b in [-1, 1]
    using 4*N0(v) - 27*b*D0(v) = P_+(v; t) * P_-(v; t), where
        P_+(v; t) = H(v) - i*t*K(v),  t = sqrt(27*(1 - b)) in [0, sqrt(54)].
    Since P_-(v; t) = conj(P_+(conj(v); t)) and ||(conj(v), 1)||_inf = ||(v, 1)||_inf,
        R_arch(b) = (log 2 + sum_{j=1}^{12} log ||(v_j^+(t), 1)||_inf) / 12.
    At t = sqrt(27) (b = 0), P_+ has 4 triple roots (half the roots of g(v)=0), handled via 4 clusters of size 3!
    Everywhere else on [0, sqrt(54)], P_+(v; t) has 12 simple roots!
    """
    t0 = time.time()
    H_iv = [iv.mpc(c) for c in H_c]
    K_iv = [iv.mpc(c) for c in K_c]
    t_zero = iv.sqrt(iv.mpf(27))  # b = 0
    t_neg1 = iv.sqrt(iv.mpf(54))  # b = -1

    # Find exact 4 roots of g(v)=0 that satisfy P_+(v; sqrt(27)) = 0 (each has multiplicity 3 in P_+!)
    g_roots = mp.polyroots([mp.mpf(c) for c in g_c], maxsteps=200, extraprec=30)
    t_z_mp = mp.sqrt(mp.mpf(27))
    pplus_b0_roots = []
    for r in g_roots:
        val_p = sum(mp.mpf(H_c[i]) * (r ** (12 - i)) for i in range(13)) - mp.mpc(0, t_z_mp) * sum(mp.mpf(K_c[i]) * (r ** (12 - i)) for i in range(13))
        val_m = sum(mp.mpf(H_c[i]) * (r ** (12 - i)) for i in range(13)) + mp.mpc(0, t_z_mp) * sum(mp.mpf(K_c[i]) * (r ** (12 - i)) for i in range(13))
        if abs(val_p) < abs(val_m):
            assert abs(val_p) < mp.mpf("1e-35")
            pplus_b0_roots.append(r)
    assert len(pplus_b0_roots) == 4
    clusters_b0 = [[r, r, r] for r in pplus_b0_roots]

    def rouche_deg12(t_lo, t_hi, t_ref, clusters, R_cap, rel_r=None):
        """
        Zero-arc exact triangle-inequality Rouche check on P_+(v; t) = H(v) - i*t*K(v)
        for ALL t in [t_lo, t_hi], using factored K(z) = z*(z-1)*(z-2)^3*(z+1)^3*(2z-1)^3.
        If rel_r is None (simple-root mode), chooses optimal per-root radius r_i ~ 2.5 * dt * |K(c_i)/P'(c_i)|!
        """
        dt = max(abs(t_lo - t_ref).b, abs(t_hi - t_ref).b)
        all_r = [r for grp in clusters for r in grp]
        assert len(all_r) == 12
        centers = [sum(grp) / len(grp) for grp in clusters]
        radii = []
        for i, c in enumerate(centers):
            min_d = min(abs(c - centers[j]) for j in range(len(centers)) if j != i)
            if rel_r is not None:
                r = min(min_d * mp.mpf("0.35"), rel_r * (abs(c) + mp.mpf("1.0")))
            else:
                # Estimate |dr_i/dt| = |K(c)| / |2 * prod_{j!=i}(c - c_j)|
                Kc = abs(c) * abs(c - 1) * (abs(c - 2) ** 3) * (abs(c + 1) ** 3) * (abs(2 * c - 1) ** 3)
                Pp = mp.mpf(2)
                for j, cj in enumerate(centers):
                    if j != i:
                        Pp *= abs(c - cj)
                r = min(min_d * mp.mpf("0.30"), mp.mpf("2.5") * mp.mpf(dt) * (Kc / Pp) + mp.mpf("1e-12"))
            radii.append(r)
        for i in range(len(centers)):
            for j in range(i + 1, len(centers)):
                if abs(centers[i] - centers[j]) <= radii[i] + radii[j] + mp.mpf("1e-9"):
                    return None

        # Precompute upper bound on R_arch BEFORE Rouche checks!
        s_log = iv.mpf(0)
        for c, grp, r in zip(centers, clusters, radii):
            c_iv = iv.mpc(c.real, c.imag)
            r_iv = iv.mpf(r)
            dh = abs(c_iv - iv.mpc(iv.mpf("0.5"), iv.mpf(0))) + r_iv
            n2 = (iv.mpf(2) / iv.sqrt(iv.mpf(3))) * (dh * dh + iv.mpf("0.75"))
            s_log += iv.mpf(len(grp)) * iv.log(n2) / 2
        R_ub = (LOG2 + s_log) / 12
        if R_ub.b > R_cap:
            return None

        # Build exact interval coefficients of 2 * prod(z - r_j) and diff_c = P_+(.; t_ref) - p_approx
        p_approx = [iv.mpc(2)]
        for r in all_r:
            rc = iv.mpc(r.real, r.imag)
            np_ = [iv.mpc(0)] * (len(p_approx) + 1)
            for idx, cf in enumerate(p_approx):
                np_[idx] += cf
                np_[idx + 1] -= cf * rc
            p_approx = np_
        coeffs_ref = [H_iv[i] - iv.mpc(0, t_ref) * K_iv[i] for i in range(13)]
        diff_abs = [abs(coeffs_ref[i] - p_approx[i]).b for i in range(13)]

        # Exact circle-boundary Rouche via triangle inequality (valid for EVERY z with |z - c| = r):
        all_r_iv = [iv.mpc(r.real, r.imag) for r in all_r]
        idx_start = 0
        for c, grp, r in zip(centers, clusters, radii):
            m_grp = len(grp)
            c_iv = iv.mpc(c.real, c.imag)
            r_iv = iv.mpf(r)
            p_lo = iv.mpf(2)
            for j, rj_iv in enumerate(all_r_iv):
                if idx_start <= j < idx_start + m_grp:
                    d_lo = r_iv - abs(c_iv - rj_iv)
                else:
                    d_lo = abs(c_iv - rj_iv) - r_iv
                if d_lo.a <= 0:
                    return None
                p_lo *= iv.mpf(d_lo.a)
            idx_start += m_grp
            z_max = (abs(c_iv) + r_iv).b
            e1 = iv.mpf(0)
            zp = iv.mpf(1)
            for k in range(12, -1, -1):
                e1 += iv.mpf(diff_abs[k]) * zp
                zp *= iv.mpf(z_max)
            k_hi = (
                (abs(c_iv) + r_iv)
                * (abs(c_iv - 1) + r_iv)
                * ((abs(c_iv - 2) + r_iv) ** 3)
                * ((abs(c_iv + 1) + r_iv) ** 3)
                * ((abs(2 * c_iv - 1) + 2 * r_iv) ** 3)
            )
            e2 = iv.mpf(dt) * k_hi
            if not ((e1 + e2).b < p_lo.a):
                return None
        return R_ub

    def solve_t_interval(t_lo, t_hi, R_cap, depth=0):
        assert depth <= 22, f"Max depth hit on [{t_lo.a}, {t_hi.b}]"
        if t_lo.a <= t_zero.b and t_hi.b >= t_zero.a:
            for rel_r in (mp.mpf("0.08"), mp.mpf("0.04"), mp.mpf("0.02"), mp.mpf("0.01")):
                res = rouche_deg12(t_lo, t_hi, t_zero, clusters_b0, R_cap, rel_r=rel_r)
                if res is not None:
                    return res, 1
        else:
            t_mid_mp = (mp.mpf(t_lo.a) + mp.mpf(t_hi.b)) / 2
            t_ref = iv.mpf(t_mid_mp)
            coeffs_mp = [mp.mpf(H_c[i]) - mp.mpc(0, t_mid_mp) * mp.mpf(K_c[i]) for i in range(13)]
            rts = mp.polyroots(coeffs_mp, maxsteps=200, extraprec=25)
            assert len(rts) == 12
            clusters = [[r] for r in rts]
            res = rouche_deg12(t_lo, t_hi, t_ref, clusters, R_cap, rel_r=None)
            if res is not None:
                return res, 1
        t_mid = iv.mpf((mp.mpf(t_lo.a) + mp.mpf(t_hi.b)) / 2)
        r1, n1 = solve_t_interval(t_lo, t_mid, R_cap, depth + 1)
        r2, n2 = solve_t_interval(t_mid, t_hi, R_cap, depth + 1)
        return (r1 if r1.b >= r2.b else r2), (n1 + n2)

    R_pos_cap = mp.mpf("0.7000")
    R_sgn_cap = mp.mpf("0.7125")
    t_b0_lo = iv.mpf("5.1955")
    t_b0_hi = iv.mpf("5.1968")
    assert t_b0_lo.b < t_zero.a and t_zero.b < t_b0_hi.a

    r_pos_a, n_pa = solve_t_interval(iv.mpf(0), t_b0_lo, R_pos_cap)
    r_b0, n_b0 = solve_t_interval(t_b0_lo, t_b0_hi, R_pos_cap)
    R_pos = r_pos_a if r_pos_a.b >= r_b0.b else r_b0
    r_neg_a, n_na = solve_t_interval(t_b0_hi, t_neg1, R_sgn_cap)
    R_sgn = R_pos if R_pos.b >= r_neg_a.b else r_neg_a

    assert R_pos.b <= R_pos_cap
    assert R_sgn.b <= R_sgn_cap

    # Negative/scope sanity check: verify b > 1 has 12 REAL roots and |b| > 1 makes R_arch exceed 0.9!
    c_b2 = [mp.mpf(N4_c[i]) - mp.mpf(2) * mp.mpf(D27_c[i]) for i in range(25)]
    rts_b2 = mp.polyroots(c_b2, maxsteps=200, extraprec=30)
    real_b2 = sum(1 for r in rts_b2 if abs(r.imag) < mp.mpf("1e-20"))
    assert real_b2 == 12, f"Expected 12 real roots at b=2, got {real_b2}"
    c_bm1000 = [mp.mpf(N4_c[i]) + mp.mpf(1000) * mp.mpf(D27_c[i]) for i in range(25)]
    rts_bm1000 = mp.polyroots(c_bm1000, maxsteps=200, extraprec=30)
    R_bm1000 = (mp.log(4) + sum(mp.log((2 / mp.sqrt(3)) * (abs(r - mp.mpf("0.5")) ** 2 + mp.mpf("0.75"))) / 2 for r in rts_bm1000)) / 24
    assert R_bm1000 > mp.mpf("0.90"), f"Expected R_arch(-1000) > 0.90, got {R_bm1000}"

    dt_s = time.time() - t0
    print(f"[PASS] Step 2: Independent deg-12 Rouche certified R_arch(b) in {dt_s:.2f}s:")
    print(f"       b in [0, 1]:  R_arch <= {fmt_hi(R_pos, 8)} ({n_pa + n_b0} subintervals)")
    print(f"       b in [-1, 1]: R_arch <= {fmt_hi(R_sgn, 8)} ({n_pa + n_b0 + n_na} subintervals)")
    print(f"       Scope guard: b=2 has {real_b2} real roots; R_arch(-1000) = {mp.nstr(R_bm1000, 6)} > 0.90 (confirms |y^3|<=|z^k| necessity)")
    return R_pos, R_sgn


# ==============================================================================
# STEP 3: INDEPENDENT CERTIFICATION OF THEOREMS A, B, C IN EXACT LL + mpmath.iv
# ==============================================================================
def verify_theorem_A():
    seg_D = [(Fr(1), Fr(2), 2), (Fr(2), Fr(5), 1)]
    seg_X = [(Fr(1), Fr(4), 2)]
    Phi_D = el.Phi(seg_D)
    Phi_X = el.Phi(seg_X)
    assert Phi_D == (el.LL.log(2) * 132 - el.LL.log(3) * 137 + el.LL.log(5) * 90 + el.LL.log(7) * 21 - el.LL.gamma0() * 69) / 156
    assert Phi_X == (el.LL.log(2) * 69 - el.LL.log(3) * 7 - el.LL.log(5) * 15 - el.LL.gamma0() * 9) / 18

    g0_5, w0_5 = best_gain_LL(seg_D, 5, Fr(5, 2), Fr(3, 2), S_H0, paired=False)
    g1_5, w1_5 = best_gain_LL(seg_D, 5, Fr(5, 2), Fr(3, 2), S_H1, paired=False)
    G0_5 = g0_5 / 5
    G1_5 = g1_5 / 5
    Delta_D5 = (G0_5 + G1_5 - el.LL.const(Fr(1, 6))).iv()
    assert Delta_D5.a > 0

    # Asymptotic slopes on D for p=3 certification of Theorem A1!
    T0_D, _ = best_gain_LL(seg_D, 5, Fr(1), Fr(1), S_H0, paired=False)
    T1_D, _ = best_gain_LL(seg_D, 5, Fr(1), Fr(1), S_H1, paired=False)
    assert (T0_D / 2 - G0_5).iv().a > 0
    assert (T1_D / 2 - G1_5).iv().a > 0

    # Explicit p=3 certification on Cover D for order-5 rates G0(5), G1(5):
    # - 3 nmid ABC or 3|A (m>=3): ell = 1/2 => lam3_off = -O_{D,3}(1/2) = 7/78 exact!
    lam3_off_D = -O_p_LL(seg_D, 3, Fr(1, 2))
    assert lam3_off_D == el.LL.const(Fr(7, 78))
    # - 3|B (j=0, m>=5): at m=5, c=1, d=0, e=1/2
    g3B_5, w3B_5 = best_gain_LL(seg_D, 3, Fr(1), Fr(0), S_H0, paired=True)
    lam3_B5 = (G0_5 * 5 - (g3B_5 + el.LL.const(Fr(1, 2)))).iv()
    assert lam3_B5.b < (iv.mpf(7) / 78).a
    # - 3|C (j=1, m>=5): at m=5, c=2, d=1, e=0
    g3C_5, w3C_5 = best_gain_LL(seg_D, 3, Fr(2), Fr(1), S_H1, paired=True)
    lam3_C5 = (G1_5 * 5 - g3C_5).iv()
    assert lam3_C5.b < (iv.mpf(7) / 78).a
    # For m > 5, Paper 1 Lemma 5.1 adds (m-5)*T_j/2 > (m-5)*G_j(5), so loss strictly decreases!
    lam3_D = iv.mpf(7) / 78

    # p=2 on D: O_{D,2}(1) = -2/13 exact, delta_2 = 1/6 => lam2_D = 2/13 - 1/6 = -1/78 exact!
    O2_D1 = O_p_LL(seg_D, 2, Fr(1))
    assert O2_D1 == el.LL.const(Fr(-2, 13))
    lam2_D = (-O2_D1 - el.LL.const(Fr(1, 6))).iv()
    assert lam2_D.b <= (-iv.mpf(1) / 78 + iv.mpf("1e-40")).b

    # Theorem A2 (Z[i]): R_D(2,1,1) = (2/3) log 2
    num_A2 = LOG3 / 4 + LOG2 * 2 / 3 + Phi_D.iv() + lam3_D * LOG3 + lam2_D * LOG2
    H_alpha_A2 = num_A2 / (Delta_D5 * LOG2)
    assert H_alpha_A2.b < 47

    # Theorem A1 Cover D (a* = 4/5).  As in the paper (Lemma 3.3, Regime I), the archimedean term is
    # bounded over the whole regime a0 <= 4/5 by monotonicity of R_D in each argument ([P1, Lemma 3.3]):
    # R_D(a0, 1, 1 - a0) <= R_D(4/5, 1, 1) = (1/2) log Z, Z the root of Z^3 - 3*(4/5)^(2/3)*Z - 4 = 0.
    # (Evaluating at the single point (4/5, 1, 1/5), constant 12/5, gives the smaller 43.61 bits, but that
    # point alone is not an upper bound over the regime; we certify the conservative bound the paper uses.)
    a_star = Fr(4, 5)
    Z_hi = iv.mpf("2.267")
    assert (Z_hi ** 3 - 3 * (F_iv(a_star) ** (iv.mpf(2) / 3)) * Z_hi - iv.mpf(4)).a > 0
    num_A1_D = LOG3 / 4 + iv.log(Z_hi) / 2 + Phi_D.iv() + lam3_D * LOG3 + lam2_D * LOG2 + G1_5.iv() * (-iv.log(F_iv(1 - a_star)))
    H_A1_D = num_A1_D / (Delta_D5 * LOG2)
    assert H_A1_D.b < 49.588, H_A1_D

    # Theorem A1 Cover X (r >= 3): Paper 1 Lemma 6.5 (lam3_X <= 5/36) and Paper 1 Lemma 7.2 (R_X* < 0.368, 0.3652)
    g0_X3, w0_X3 = best_gain_LL(seg_X, 5, Fr(3), Fr(2), S_H0, paired=False)
    g1_X3, w1_X3 = best_gain_LL(seg_X, 5, Fr(3), Fr(2), S_H1, paired=False)
    G3_X = (g0_X3 + g1_X3) / 12
    Delta_X3 = (G3_X - el.LL.const(Fr(1, 12))).iv()
    assert Delta_X3.a > 0
    O2_X = O_p_LL(seg_X, 2, Fr(3, 2))
    lam2_X = (G3_X - (O2_X + el.LL.const(Fr(1, 12)))).iv()
    lam3_X = iv.mpf(5) / 36
    num_X_top = LOG3 / 4 + iv.mpf("0.368") + Phi_X.iv() + lam3_X * LOG3 + lam2_X * LOG2
    num_X_mid = LOG3 / 4 + iv.mpf("0.3652") + Phi_X.iv() + lam3_X * LOG3 + lam2_X * LOG2 + G3_X.iv() * (-iv.log(F_iv(a_star)))
    H_A1_X = max((num_X_top / (Delta_X3 * LOG2)).b, (num_X_mid / (Delta_X3 * LOG2)).b)
    assert H_A1_X < 69

    print(f"[PASS] Step 3A (Theorem A):")
    print(f"       A1 Cover D p=3 (m=5): 3|B loss <= {fmt_hi(lam3_B5, 5)} (w={w3B_5}), 3|C loss <= {fmt_hi(lam3_C5, 5)} (w={w3C_5}) < 7/78 = 0.08974")
    print(f"       A1: H_D <= {fmt_hi(H_A1_D, 6)} (<50), H_X <= {fmt_hi(H_A1_X, 6)} (<69) | A2: H_alpha <= {fmt_hi(H_alpha_A2, 6)} (<47, z^k < 2^94)")
    return dict(H_A1_D=to_f(H_A1_D), H_A1_X=to_f(H_A1_X), H_alpha_A2=to_f(H_alpha_A2))


def verify_theorem_B():
    def cert_D2(segs, jmin, a_star):
        Phi = el.Phi(segs).iv()
        gB, wB = best_gain_LL(segs, 5, Fr(jmin, 2), Fr(jmin, 2) - 1, S_0)
        gC, wC = best_gain_LL(segs, 5, Fr(jmin, 2), Fr(jmin, 2) - 1, S_U1)
        GB, GC = gB / jmin, gC / jmin
        Delta = (GB + GC - el.LL.const(Fr(1, 4))).iv()
        assert Delta.a > 0
        TB, _ = best_gain_LL(segs, 5, Fr(1), Fr(1), S_0)
        TC, _ = best_gain_LL(segs, 5, Fr(1), Fr(1), S_U1)
        assert (TB / 2 - GB).iv().a > 0 and (TC / 2 - GC).iv().a > 0

        lam2_A = (-O_p_LL(segs, 2, Fr(1))).iv()
        M0_B = max(jmin + 4, int(mp.ceil(((3 * TB.iv() - iv.mpf(1) / 2 - lam2_A) / (TB.iv() / 2 - GB.iv())).b)) + 2)
        assert Fr(M0_B, 2) - 3 >= 0  # tail positivity d >= 0!
        lam2_B = mp.mpf(-100)
        for m in range(jmin, M0_B + 1):
            sd = 1 if (m % 2 == 0) else 2
            cm, dm = Fr(m, 2) - 1, Fr(m, 2) - 1 - sd
            gi, _ = best_gain_LL(segs, 5, cm, dm, S_0, False)
            gp, _ = best_gain_LL(segs, 2, cm, dm, S_0, True)
            g_lo = max(gi.iv().a, gp.iv().a)
            loss = (m * GB.iv()).b - (g_lo + mp.mpf("0.5"))
            lam2_B = max(lam2_B, loss)
        assert (M0_B * (GB.iv() - TB.iv() / 2) + 3 * TB.iv() - iv.mpf(1) / 2).b <= max(lam2_A.b, lam2_B)

        M0_C = max(jmin + 4, int(mp.ceil(((2 * TC.iv() - lam2_A) / (TC.iv() / 2 - GC.iv())).b)) + 2)
        assert Fr(M0_C, 2) - 2 >= 0
        lam2_C = mp.mpf(-100)
        for m in range(jmin, M0_C + 1):
            sd = 1 if (m % 2 == 0) else 2
            cm, dm = Fr(m, 2), Fr(m, 2) - sd
            gi, _ = best_gain_LL(segs, 5, cm, dm, S_U1, False)
            gp, _ = best_gain_LL(segs, 2, cm, dm, S_U1, True)
            g_lo = max(gi.iv().a, gp.iv().a)
            loss = (m * GC.iv()).b - g_lo
            lam2_C = max(lam2_C, loss)
        assert (M0_C * (GC.iv() - TC.iv() / 2) + 2 * TC.iv()).b <= max(lam2_A.b, lam2_C)

        lam2 = max(lam2_A.b, lam2_B, lam2_C)
        num = LOG2 / 2 + Phi + iv.mpf(lam2) * LOG2 + GC.iv() * (-iv.log(F_iv(1 - a_star)))
        return to_f(num / (Delta * LOG2)), to_f(lam2)

    def cert_C6(segs, jmin, a_star):
        Phi = el.Phi(segs).iv()
        g0, _ = best_gain_LL(segs, 5, Fr(2), Fr(1), S_H0)
        g1, _ = best_gain_LL(segs, 5, Fr(2), Fr(1), S_H1)
        GA = (g0 + g1) / 4
        Delta = (GA - el.LL.const(Fr(1, 6))).iv()
        assert Delta.a > 0
        T0, _ = best_gain_LL(segs, 5, Fr(1), Fr(1), S_H0)
        T1, _ = best_gain_LL(segs, 5, Fr(1), Fr(1), S_H1)
        slope = (T0 + T1) / 2
        assert (slope - GA).iv().a > 0

        m_odd = jmin if (jmin % 2 == 1) else (jmin + 1)
        lam2_BC = (-O_p_LL(segs, 2, max(Fr(0), Fr(2) - Fr(m_odd, 6)))).iv()
        M0_2A = max(6, int(mp.ceil(((2 * slope.iv() - lam2_BC) / (slope.iv() - GA.iv())).b)) + 2)
        assert M0_2A - 2 >= 0
        lam2_A = mp.mpf(-100)
        for m in range(2, M0_2A + 1):
            cm, dm = Fr(m - 1), Fr(m - 2)
            g0_lo = max(best_gain_LL(segs, 5, cm, dm, S_H0, False)[0].iv().a, best_gain_LL(segs, 2, cm, dm, S_H0, True)[0].iv().a)
            g1_lo = max(best_gain_LL(segs, 5, cm, dm, S_H1, False)[0].iv().a, best_gain_LL(segs, 2, cm, dm, S_H1, True)[0].iv().a)
            lam2_A = max(lam2_A, (m * GA.iv()).b - (g0_lo + g1_lo) / 2)
        assert (M0_2A * (GA.iv() - slope.iv()) + 2 * slope.iv()).b <= max(lam2_BC.b, lam2_A)
        lam2 = max(lam2_BC.b, lam2_A)

        lam3_off = (-O_p_LL(segs, 3, Fr(1, 2))).iv()
        M0_3A = max(6, int(mp.ceil((((5 * T0.iv() + 3 * T1.iv()) / 4 - iv.mpf(1) / 4 - lam3_off) / (slope.iv() - GA.iv())).b)) + 2)
        assert Fr(2 * M0_3A - 5, 2) >= 0
        lam3_A = mp.mpf(-100)
        for m in range(2, M0_3A + 1):
            cs, ds = Fr(2 * m - 3, 2), Fr(2 * m - 5, 2)
            cl, dl = Fr(2 * m - 1, 2), Fr(2 * m - 3, 2)
            gs_lo = max(best_gain_LL(segs, 5, cs, ds, S_H0, False)[0].iv().a, best_gain_LL(segs, 3, cs, ds, S_H0, True)[0].iv().a)
            gl_lo = max(best_gain_LL(segs, 5, cl, dl, S_H1, False)[0].iv().a, best_gain_LL(segs, 3, cl, dl, S_H1, True)[0].iv().a)
            lam3_A = max(lam3_A, (m * GA.iv()).b - ((gs_lo + mp.mpf("0.5")) + gl_lo) / 2)
        assert (M0_3A * (GA.iv() - slope.iv()) + (5 * T0.iv() + 3 * T1.iv()) / 4 - iv.mpf(1) / 4).b <= max(lam3_off.b, lam3_A)
        lam3 = max(lam3_off.b, lam3_A)

        R_top = LOG3 / 4 + LOG2 / 3
        R_mid = LOG3 / 4 + iv.log(iv.mpf(1) + F_iv(1 - a_star) ** (iv.mpf(1) / 3)) / 2
        c23 = Phi + iv.mpf(lam2) * LOG2 + iv.mpf(lam3) * LOG3
        H_top = ((R_top + c23) / (Delta * LOG2)).b
        H_mid = ((R_mid + c23 + GA.iv() * (-iv.log(F_iv(a_star)))) / (Delta * LOG2)).b
        return to_f(max(H_top, H_mid)), to_f(lam2), to_f(lam3)

    seg_D2_6 = [(Fr(1), Fr(33, 20), 2), (Fr(33, 20), Fr(3), 1)]
    seg_D2_7 = [(Fr(1), Fr(9, 4), 2), (Fr(9, 4), Fr(3), 1)]
    seg_C6 = [(Fr(1), Fr(39, 20), 2), (Fr(39, 20), Fr(19, 4), 1)]
    H_D2_6, _ = cert_D2(seg_D2_6, 6, Fr(17, 20))
    H_C6_6, _, _ = cert_C6(seg_C6, 6, Fr(17, 20))
    H_B6 = max(H_D2_6, H_C6_6)
    assert H_B6 < 98.0
    H_D2_7, _ = cert_D2(seg_D2_7, 7, Fr(87, 100))
    H_C6_7, _, _ = cert_C6(seg_C6, 7, Fr(87, 100))
    H_B7 = max(H_D2_7, H_C6_7)
    assert H_B7 < 95.0
    print(f"[PASS] Step 3B (Theorem B): j,k>=6 -> H <= {H_B6:.3f} (D2={H_D2_6:.3f}, C6={H_C6_6:.3f}, <98); j,k>=7 -> H <= {H_B7:.3f} (D2={H_D2_7:.3f}, C6={H_C6_7:.3f}, <95)")
    return dict(H_B6=H_B6, H_D2_6=H_D2_6, H_C6_6=H_C6_6, H_B7=H_B7, H_D2_7=H_D2_7, H_C6_7=H_C6_7)


def verify_theorem_C(R_pos, R_sgn):
    C_profiles = {
        8:  [(Fr(1), Fr(13, 5), 2), (Fr(13, 5), Fr(7, 2), 1)],
        9:  [(Fr(1), Fr(13, 5), 2), (Fr(13, 5), Fr(17, 4), 1)],
        10: [(Fr(1), Fr(13, 5), 2), (Fr(13, 5), Fr(4), 1)],
        11: [(Fr(1), Fr(21, 8), 2), (Fr(21, 8), Fr(4), 1)],
        12: [(Fr(1), Fr(53, 20), 2), (Fr(53, 20), Fr(4), 1)],
        13: [(Fr(1), Fr(27, 10), 2), (Fr(27, 10), Fr(4), 1)],
        14: [(Fr(1), Fr(11, 4), 2), (Fr(11, 4), Fr(4), 1)],
        15: [(Fr(1), Fr(14, 5), 2), (Fr(14, 5), Fr(4), 1)],
        16: [(Fr(1), Fr(57, 20), 2), (Fr(57, 20), Fr(4), 1)],
        17: [(Fr(1), Fr(29, 10), 2), (Fr(29, 10), Fr(4), 1)],
        18: [(Fr(1), Fr(29, 10), 2), (Fr(29, 10), Fr(4), 1)],
        19: [(Fr(1), Fr(29, 10), 2), (Fr(29, 10), Fr(4), 1)],
    }
    out = {}
    print("[PASS] Step 3C (Theorem C, |y^3| <= |z^k|, b in [-1, 1] \\ {0}):")
    for k, segs in C_profiles.items():
        Phi = el.Phi(segs).iv()
        g0, _ = best_gain_LL(segs, 5, Fr(k, 2), Fr(k, 2) - 1, S_H0)
        g1, _ = best_gain_LL(segs, 5, Fr(k, 6), Fr(k, 6) - 1, S_H1)
        Gz = (g0 / 4 + g1 * Fr(3, 4)) / k
        Delta = (Gz - el.LL.const(Fr(1, 24))).iv()
        assert Delta.a > 0
        T0, _ = best_gain_LL(segs, 5, Fr(1), Fr(1), S_H0)
        T1, _ = best_gain_LL(segs, 5, Fr(1), Fr(1), S_H1)
        slope = (T0 + T1) / 8
        assert (slope - Gz).iv().a > 0

        lam2_y = (-O_p_LL(segs, 2, Fr(5, 3)) - el.LL.const(Fr(1, 12))).iv()
        lam2_x = (-O_p_LL(segs, 2, Fr(3, 2))).iv()
        c2_tail = T0.iv() + iv.mpf(3) * T1.iv() / 2
        M0_2 = max(k + 4, int(mp.ceil(((c2_tail - max(lam2_y.b, lam2_x.b)) / (slope.iv() - Gz.iv())).b)) + 2)
        assert Fr(M0_2, 6) - 2 >= 0 and Fr(M0_2 - 4, 2) - 2 >= 0
        lam2_z = mp.mpf(-100)
        for m in range(k, M0_2 + 1):
            sd = 1 if (m % 2 == 0) else 2
            cs, ds = Fr(m - 4, 2), Fr(m - 4, 2) - sd
            cl, dl = Fr(m, 6), Fr(m, 6) - sd
            gs = max(best_gain_LL(segs, 5, cs, ds, S_H0, False)[0].iv().a, best_gain_LL(segs, 2, cs, ds, S_H0, True)[0].iv().a)
            gl = max(best_gain_LL(segs, 5, cl, dl, S_H1, False)[0].iv().a, best_gain_LL(segs, 2, cl, dl, S_H1, True)[0].iv().a)
            lam2_z = max(lam2_z, (m * Gz.iv()).b - (gs / 4 + 3 * gl / 4))
        assert (M0_2 * (Gz.iv() - slope.iv()) + c2_tail).b <= max(lam2_y.b, lam2_x.b, lam2_z)
        lam2 = max(lam2_y.b, lam2_x.b, lam2_z)

        lam3_off = (-O_p_LL(segs, 3, Fr(1, 2))).iv()
        c3_tail = iv.mpf(5) * T0.iv() / 8 + iv.mpf(9) * T1.iv() / 8 - iv.mpf(1) / 8
        M0_3 = max(k + 4, int(mp.ceil(((c3_tail - lam3_off.b) / (slope.iv() - Gz.iv())).b)) + 2)
        assert Fr(M0_3 + 3, 6) - 2 >= 0 and Fr(M0_3 - 3, 2) - 1 >= 0
        lam3_z = mp.mpf(-100)
        for m in range(k, M0_3 + 1):
            sds = 0 if (m % 3 == 0) else 1
            sdl = 1 if (m % 3 == 0) else 2
            cs, ds = Fr(m - 3, 2), Fr(m - 3, 2) - sds
            cl, dl = Fr(m + 3, 6), Fr(m + 3, 6) - sdl
            gs = max(best_gain_LL(segs, 5, cs, ds, S_H0, False)[0].iv().a, best_gain_LL(segs, 3, cs, ds, S_H0, True)[0].iv().a)
            gl = max(best_gain_LL(segs, 5, cl, dl, S_H1, False)[0].iv().a, best_gain_LL(segs, 3, cl, dl, S_H1, True)[0].iv().a)
            lam3_z = max(lam3_z, (m * Gz.iv()).b - (gs / 4 + 3 * gl / 4 + mp.mpf(1) / 8))
        assert (M0_3 * (Gz.iv() - slope.iv()) + c3_tail).b <= max(lam3_off.b, lam3_z)
        lam3 = max(lam3_off.b, lam3_z)

        c23 = Phi + iv.mpf(lam2) * LOG2 + iv.mpf(lam3) * LOG3
        H_pos = to_f((R_pos + c23) / (Delta * LOG2))
        H_sgn = to_f((R_sgn + c23) / (Delta * LOG2))
        out[k] = dict(H_pos=H_pos, H_sgn=H_sgn, lam2=to_f(lam2), lam3=to_f(lam3), M0_2=M0_2, M0_3=M0_3)
        print(f"       k>={k:2d}: H_pos <= {H_pos:7.3f} (int {int(mp.ceil(H_pos)):3d}) | H_sgn <= {H_sgn:7.3f} (int {int(mp.ceil(H_sgn)):3d}) | l2={to_f(lam2):.4f}, l3={to_f(lam3):.4f}")

    # Key assertions matching locked Theorems A, B, C cutoffs:
    assert out[13]["H_pos"] < 112.0 and out[13]["H_sgn"] < 114.0
    assert out[14]["H_pos"] < 106.0 and out[14]["H_sgn"] < 107.0
    assert out[15]["H_pos"] < 101.0 and out[15]["H_sgn"] < 102.0
    assert out[17]["H_pos"] < 94.0 and out[17]["H_sgn"] < 95.0
    assert out[19]["H_pos"] < 90.0 and out[19]["H_sgn"] < 91.0
    return out


def main():
    t0 = time.time()
    H_c, K_c, g_c, N4_c, D27_c = verify_symbolic()
    R_pos, R_sgn = certify_R_arch_deg12(H_c, K_c, g_c, N4_c, D27_c)
    res_A = verify_theorem_A()
    res_B = verify_theorem_B()
    res_C = verify_theorem_C(R_pos, R_sgn)
    print(f"\nALL INDEPENDENT COVER VERIFICATION CHECKS PASSED in {time.time() - t0:.2f}s!")
    # Cross-check against covers/certified_cutoffs.json if present
    json_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "covers", "certified_cutoffs.json")
    if os.path.exists(json_path):
        with open(json_path) as f:
            cj = json.load(f)
        assert res_A["H_A1_X"] <= cj["Theorem_A"]["A1_H_certified_int"]
        assert res_A["H_alpha_A2"] <= cj["Theorem_A"]["A2_H_alpha_certified_int"]
        assert res_B["H_B6"] <= cj["Theorem_B"]["jk_ge_6"]["H_certified_int"]
        assert res_B["H_B7"] <= cj["Theorem_B"]["jk_ge_7"]["H_certified_int"]
        for k, row in res_C.items():
            c_row = cj["Theorem_C"]["by_k"][str(k)]
            assert row["H_pos"] <= c_row["H_pos_int"]
            assert row["H_sgn"] <= c_row["H_sgn_int"]
        print("[PASS] Cross-check against covers/certified_cutoffs.json PASSED!")


if __name__ == "__main__":
    main()
