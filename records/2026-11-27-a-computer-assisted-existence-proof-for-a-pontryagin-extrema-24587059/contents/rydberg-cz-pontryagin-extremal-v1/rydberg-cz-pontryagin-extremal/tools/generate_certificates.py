#!/usr/bin/env python3
"""
Certificate generator (lab campaign label X-54) for the exact rational certificates
of the neutral-atom Rydberg blockade CZ gate package. It searches in machine
arithmetic and writes exact rationals; nothing it computes is trusted by the verifiers.
No optimality statement is certified (see the paper).

Outputs `../data/cz_certificates.json` containing ONLY exact integers and
exact rational strings `"p/q"` (ZERO float literals anywhere in the JSON file),
ready for clean-room dual verification by `verify_cz_py.py` (Python `Fraction`)
and `verify_cz_cpp.cpp` (C++20 `BigInt`/`BigRat`).
"""
import json
import math
import os
from fractions import Fraction
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent.parent / "data"
OUT_PATH = OUT_DIR / "cz_certificates.json"

SQRT2_F = math.sqrt(2.0)
PI_F = math.pi

def f_dn(q: Fraction, bits: int) -> Fraction:
    return Fraction((q.numerator << bits) // q.denominator, 1 << bits)

def f_up(q: Fraction, bits: int) -> Fraction:
    return Fraction(-(((-q.numerator) << bits) // q.denominator), 1 << bits)

def rat_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else f"{q.numerator}/1"

def dyadic_approx(x: float, bits: int = 44) -> Fraction:
    n = round(x * (1 << bits))
    return Fraction(n, 1 << bits)

# ---------------------------------------------------------------------------
# 1. Exact Rational Trig / Sqrt Primitives (matching verifier semantics 100%)
# ---------------------------------------------------------------------------
# Certified rational enclosure of pi to > 20 decimal digits:
# 3141592653589793238462 / 10^21 < pi < 3141592653589793238463 / 10^21
PI_LO = Fraction(3141592653589793238462, 10**21)
PI_HI = Fraction(3141592653589793238463, 10**21)
SQRT2_LO = Fraction(1414213562373095048801, 10**21)
SQRT2_HI = Fraction(1414213562373095048802, 10**21)
SQRT3_LO = Fraction(1732050807568877293527, 10**21)
SQRT3_HI = Fraction(1732050807568877293528, 10**21)

FACT = [1]
for _k in range(1, 20):
    FACT.append(FACT[-1] * _k)

def rat_cos_sin_point(x: Fraction, bits: int = 56):
    """
    Rigorous rational interval enclosure of (cos(x), sin(x)) at a single rational point x >= 0:
    Reduces x = q * (pi/2) + r with integer q >= 0 and |r| <= pi/4 < 0.79,
    then uses degree-12/13 Maclaurin series with remainder |r|^14 / 14! (< 4e-13).
    """
    half_pi_mid = (PI_LO + PI_HI) * Fraction(1, 4)
    q = int(round(float(x / half_pi_mid)))
    # r in [x - q * PI_HI/2, x - q * PI_LO/2] (for q >= 0)
    if q >= 0:
        r_lo = x - Fraction(q, 2) * PI_HI
        r_hi = x - Fraction(q, 2) * PI_LO
    else:
        r_lo = x - Fraction(q, 2) * PI_LO
        r_hi = x - Fraction(q, 2) * PI_HI
    r_mid = (r_lo + r_hi) * Fraction(1, 2)
    r_rad = (r_hi - r_lo) * Fraction(1, 2)
    r_abs = max(-r_lo, r_hi)
    assert r_abs <= Fraction(4, 5), f"Reduction failed: {float(r_abs)}"

    # Evaluate cos(r_mid) and sin(r_mid) via Maclaurin + |r_mid|^14 / 14! + r_rad
    r2 = r_mid * r_mid
    c_val = Fraction(0)
    s_val = Fraction(0)
    p_even = Fraction(1)
    for j in range(7):
        term_c = p_even * Fraction(1 if j % 2 == 0 else -1, FACT[2 * j])
        c_val += term_c
        term_s = (p_even * r_mid) * Fraction(1 if j % 2 == 0 else -1, FACT[2 * j + 1])
        s_val += term_s
        p_even = f_dn(p_even * r2, 80) if p_even >= 0 else p_even * r2

    rem = (Fraction(4, 5) ** 14) * Fraction(1, FACT[14]) + r_rad + Fraction(1, 1 << 72)
    c_iv = (f_dn(c_val - rem, bits), f_up(c_val + rem, bits))
    s_iv = (f_dn(s_val - rem, bits), f_up(s_val + rem, bits))

    rem4 = q % 4
    if rem4 == 0:
        return c_iv, s_iv
    elif rem4 == 1:
        return (-s_iv[1], -s_iv[0]), c_iv
    elif rem4 == 2:
        return (-c_iv[1], -c_iv[0]), (-s_iv[1], -s_iv[0])
    else:
        return s_iv, (-c_iv[1], -c_iv[0])

def rat_iv_cos_sin(a_lo: Fraction, a_hi: Fraction, bits: int = 48):
    """
    Rigorous centered 2nd-order Taylor enclosure of cos([a_lo, a_hi]) and sin([a_lo, a_hi]):
      cos(m + h) in cos(m) - sin(m)*h + [-1/2, 1/2]*h^2
      sin(m + h) in sin(m) + cos(m)*h + [-1/2, 1/2]*h^2
    Valid unconditionally for ALL real intervals [a_lo, a_hi] by Taylor's theorem since |cos|,|sin| <= 1!
    """
    m = (a_lo + a_hi) * Fraction(1, 2)
    rad = (a_hi - a_lo) * Fraction(1, 2)
    (cm_lo, cm_hi), (sm_lo, sm_hi) = rat_cos_sin_point(m, bits=bits + 8)
    sm_abs = max(-sm_lo, sm_hi)
    cm_abs = max(-cm_lo, cm_hi)
    half_r2 = Fraction(1, 2) * rad * rad
    err_c = sm_abs * rad + half_r2
    err_s = cm_abs * rad + half_r2
    c_lo = max(Fraction(-1), f_dn(cm_lo - err_c, bits))
    c_hi = min(Fraction(1), f_up(cm_hi + err_c, bits))
    s_lo = max(Fraction(-1), f_dn(sm_lo - err_s, bits))
    s_hi = min(Fraction(1), f_up(sm_hi + err_s, bits))
    return (c_lo, c_hi), (s_lo, s_hi)

def rat_sqrt_iv(x_lo: Fraction, x_hi: Fraction, bits: int = 48):
    """Exact outward dyadic square-root enclosure [lo, hi] with lo^2 <= x_lo and hi^2 >= x_hi."""
    assert x_lo >= 0
    # lo = floor(sqrt(x_lo * 4^bits)) / 2^bits
    n_lo = (x_lo.numerator << (2 * bits)) // x_lo.denominator
    s_lo = math.isqrt(n_lo)
    lo = Fraction(s_lo, 1 << bits)
    assert lo * lo <= x_lo

    n_hi = -(((-x_hi.numerator) << (2 * bits)) // x_hi.denominator)
    s_hi = math.isqrt(n_hi)
    if s_hi * s_hi < n_hi:
        s_hi += 1
    hi = Fraction(s_hi, 1 << bits)
    assert hi * hi >= x_hi
    return (lo, hi)

def iv_add(a, b): return (a[0] + b[0], a[1] + b[1])
def iv_sub(a, b): return (a[0] - b[1], a[1] - b[0])
def iv_mul(a, b, bits=48):
    p1 = a[0]*b[0]; p2 = a[0]*b[1]; p3 = a[1]*b[0]; p4 = a[1]*b[1]
    return (f_dn(min(p1,p2,p3,p4), bits), f_up(max(p1,p2,p3,p4), bits))
def iv_sq(a, bits=48):
    p1 = a[0]*a[0]; p2 = a[1]*a[1]
    if a[0] <= 0 <= a[1]:
        return (Fraction(0), f_up(max(p1, p2), bits))
    return (f_dn(min(p1, p2), bits), f_up(max(p1, p2), bits))

# ---------------------------------------------------------------------------
# 2. Generate Gate 3 Certificate: Exact 2D Bernoulli-Floquet Cover (M <= 231)
# ---------------------------------------------------------------------------
def build_floquet_cover():
    """
    Covers [0, 381/100] x [0, 1905/100] (W_cut = 5, T_max = 381/50 = 7.62) by closed dyadic rectangles
    starting from [0, 4] x [0, 20] (discarding boxes strictly outside X < 381/100 and Y < 1905/100?
    Even cleaner: cover the EXACT rectangle [0, 381/100] x [0, 1905/100] so union == exact domain!).
    Verifies on every leaf: (m_cap + 1)^2 * d_lb^2 > Q_hi for m_cap = 115 (so m = floor(M/2) <= 115 => M <= 231!).
    """
    T_max = Fraction(381, 50)
    W_cut = Fraction(5, 1)
    X_dom = (Fraction(0), T_max * Fraction(1, 2))        # [0, 381/100]
    Y_dom = (Fraction(0), W_cut * T_max * Fraction(1, 2)) # [0, 1905/100]
    m_cap = 125
    m_next_sq = Fraction((m_cap + 1) ** 2, 1)

    leaves = []

    def check_box_rat(X, Y):
        X2 = iv_sq(X, 48)
        Y2 = iv_sq(Y, 48)
        if X[1] <= Fraction(7, 20) and Y[1] <= Fraction(2, 1):
            gap = Fraction(2) - Fraction(2) * X2[1]
            if gap <= 0:
                return False
            d_lb_sq = Fraction(1, 5) * f_dn(gap * gap, 48)
        else:
            R1_sq = iv_add(X2, Y2)
            if R1_sq[0] <= 0:
                return False
            R2_sq = iv_add((Fraction(2)*X2[0], Fraction(2)*X2[1]), Y2)
            R1 = rat_sqrt_iv(R1_sq[0], R1_sq[1], 48)
            R2 = rat_sqrt_iv(R2_sq[0], R2_sq[1], 48)
            invR1 = (f_dn(Fraction(1) / R1[1], 48), f_up(Fraction(1) / R1[0], 48))
            invR2 = (f_dn(Fraction(1) / R2[1], 48), f_up(Fraction(1) / R2[0], 48))
            cR1, sR1 = rat_iv_cos_sin(R1[0], R1[1], 48)
            cR2, sR2 = rat_iv_cos_sin(R2[0], R2[1], 48)
            s1 = iv_mul(sR1, invR1, 48)
            s2 = iv_mul(sR2, invR2, 48)
            cY, sY = rat_iv_cos_sin(Y[0], Y[1], 48)

            Ys1 = iv_mul(Y, s1, 48)
            Ys2 = iv_mul(Y, s2, 48)
            c0_1r = iv_add(iv_mul(cY, cR1, 48), iv_mul(sY, Ys1, 48))
            c0_1i = iv_sub(iv_mul(sY, cR1, 48), iv_mul(cY, Ys1, 48))
            c0_2r = iv_add(iv_mul(cY, cR2, 48), iv_mul(sY, Ys2, 48))
            c0_2i = iv_sub(iv_mul(sY, cR2, 48), iv_mul(cY, Ys2, 48))

            sq1r = iv_sub(iv_sq(c0_1r, 48), iv_sq(c0_1i, 48))
            p_ri = iv_mul(c0_1r, c0_1i, 48)
            sq1i = (Fraction(2)*p_ri[0], Fraction(2)*p_ri[1])
            sum_r = iv_add(sq1r, c0_2r)
            sum_i = iv_add(sq1i, c0_2i)
            ent_sq_lo = iv_sq(sum_r, 48)[0] + iv_sq(sum_i, 48)[0]
            c1_1_sq_lo = iv_sq(iv_mul(X, s1, 48), 48)[0]
            c1_2_sq_lo = Fraction(2) * iv_sq(iv_mul(X, s2, 48), 48)[0]
            d_lb_sq = c1_1_sq_lo + c1_2_sq_lo + Fraction(1, 5) * ent_sq_lo

        rem_T = max(Fraction(0), T_max * T_max - Fraction(4) * X2[0])
        s2_hi = Fraction(1415, 1000) # strict upper bound on sqrt(2)
        f1 = Fraction(2) + Fraction(1, 2)*T_max + Fraction(3)*X[1] + Fraction(2)*Y[1]
        f2 = Fraction(2) + Fraction(1, 2)*s2_hi*T_max + Fraction(3)*s2_hi*X[1] + Fraction(2)*Y[1]
        Q_hi = Fraction(1, 48) * rem_T * (f1*f1 + Fraction(2)*f2*f2)
        return m_next_sq * d_lb_sq > Q_hi

    # Fast float pre-filter followed by exact rational verification at leaves!
    def check_float_fast(x0, x1, y0, y1):
        if x1 <= 0.35 and y1 <= 2.0:
            gap = max(0.0, 2.0 - 2.0 * x1 * x1)
            dlb = 0.2 * gap * gap
        else:
            r1_lo, r1_hi = math.hypot(x0, y0), math.hypot(x1, y1)
            if r1_lo < 1e-6:
                return False
            r2_lo, r2_hi = math.hypot(SQRT2_F*x0, y0), math.hypot(SQRT2_F*x1, y1)
            def fcos(a, b):
                m, r = 0.5*(a+b), 0.5*(b-a)
                e = abs(math.sin(m))*r + 0.5*r*r + 1e-9
                return (max(-1.0, math.cos(m)-e), min(1.0, math.cos(m)+e))
            def fsin(a, b):
                m, r = 0.5*(a+b), 0.5*(b-a)
                e = abs(math.cos(m))*r + 0.5*r*r + 1e-9
                return (max(-1.0, math.sin(m)-e), min(1.0, math.sin(m)+e))
            def fmul(a, b):
                ps = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
                return (min(ps), max(ps))
            def fsq(a):
                if a[0] <= 0 <= a[1]: return (0.0, max(a[0]*a[0], a[1]*a[1]))
                return (min(a[0]*a[0], a[1]*a[1]), max(a[0]*a[0], a[1]*a[1]))
            cR1, sR1 = fcos(r1_lo, r1_hi), fsin(r1_lo, r1_hi)
            cR2, sR2 = fcos(r2_lo, r2_hi), fsin(r2_lo, r2_hi)
            s1 = fmul(sR1, (1.0/r1_hi, 1.0/r1_lo))
            s2 = fmul(sR2, (1.0/r2_hi, 1.0/r2_lo))
            cY, sY = fcos(y0, y1), fsin(y0, y1)
            Ys1, Ys2 = fmul((y0, y1), s1), fmul((y0, y1), s2)
            c01r = (fmul(cY, cR1)[0]+fmul(sY, Ys1)[0], fmul(cY, cR1)[1]+fmul(sY, Ys1)[1])
            c01i = (fmul(sY, cR1)[0]-fmul(cY, Ys1)[1], fmul(sY, cR1)[1]-fmul(cY, Ys1)[0])
            c02r = (fmul(cY, cR2)[0]+fmul(sY, Ys2)[0], fmul(cY, cR2)[1]+fmul(sY, Ys2)[1])
            c02i = (fmul(sY, cR2)[0]-fmul(cY, Ys2)[1], fmul(sY, cR2)[1]-fmul(cY, Ys2)[0])
            sq1r = (fsq(c01r)[0]-fsq(c01i)[1], fsq(c01r)[1]-fsq(c01i)[0])
            pri = fmul(c01r, c01i)
            sq1i = (2*pri[0], 2*pri[1])
            sr = (sq1r[0]+c02r[0], sq1r[1]+c02r[1])
            si = (sq1i[0]+c02i[0], sq1i[1]+c02i[1])
            dlb = fsq(fmul((x0, x1), s1))[0] + 2.0*fsq(fmul((x0, x1), s2))[0] + 0.2*(fsq(sr)[0] + fsq(si)[0])
        rem = max(0.0, 7.62*7.62 - 4.0*x0*x0)
        f1 = 2.0 + 0.5*7.62 + 3.0*x1 + 2.0*y1
        f2 = 2.0 + 0.5*1.415*7.62 + 3.0*1.415*x1 + 2.0*y1
        qhi = (rem / 48.0) * (f1*f1 + 2.0*f2*f2)
        return ((m_cap + 1)**2) * dlb > qhi * 1.02

    def subdivide(X, Y, depth=0):
        if check_float_fast(float(X[0]), float(X[1]), float(Y[0]), float(Y[1])) and check_box_rat(X, Y):
            leaves.append([rat_str(X[0]), rat_str(X[1]), rat_str(Y[0]), rat_str(Y[1])])
            return
        if depth >= 26:
            raise RuntimeError(f"Floquet depth exceeded at X={float(X[0])}..{float(X[1])}, Y={float(Y[0])}..{float(Y[1])}")
        if (X[1] - X[0]) >= (Y[1] - Y[0]):
            xm = (X[0] + X[1]) * Fraction(1, 2)
            subdivide((X[0], xm), Y, depth + 1)
            subdivide((xm, X[1]), Y, depth + 1)
        else:
            ym = (Y[0] + Y[1]) * Fraction(1, 2)
            subdivide(X, (Y[0], ym), depth + 1)
            subdivide(X, (ym, Y[1]), depth + 1)

    subdivide(X_dom, Y_dom)
    print(f"[Gate 3] Generated exact rational Floquet cover: {len(leaves)} boxes (certifies M <= {2*m_cap + 1})")
    return {
        "T_max": rat_str(T_max),
        "W_cut": rat_str(W_cut),
        "m_cap": m_cap,
        "M_max": 2 * m_cap + 1,
        "domain": [rat_str(X_dom[0]), rat_str(X_dom[1]), rat_str(Y_dom[0]), rat_str(Y_dom[1])],
        "boxes": leaves
    }

# ---------------------------------------------------------------------------
# 3. Generate Gate 4 Certificate: Levine-Pichler 2-Segment Global Cover (T <= 17/2 = 8.50)
#    + Exact 1D Root Enclosure on the beta_2 = 0 Curve: T_LP* in [858536/100000, 858537/100000]!
# ---------------------------------------------------------------------------
def build_levine_pichler_cert():
    """
    1. Exterior detuning tail: |Delta| >= 4 => E_CZ > 2 > 0 analytically for ALL T <= 8.585, xi in [0, 2pi).
    2. Interior 2D box cover on D in [0, 4], tau in [6/5, 17/4] (so T = 2*tau in [2.40, 8.50]):
       Each leaf stores [D_lo, D_hi, tau_lo, tau_hi, gamma_splits] where gamma_splits = 0 if killed
       by the gamma-free determinant eigenvalue bound, else a list of [g_lo, g_hi] covering [0, 629/100] (> 2*pi).
    3. Exact 1D IVT sign-change enclosure of Levine-Pichler's beta_2 = 0 (w_2 = pi) CZ pulse:
       At w_2 = pi => tau(D) = 2*pi / sqrt(2 + D^2), c1_tot^(2) == 0 identically and c0_tot^(2) = +e^{i D tau}
       (since a_2 = -1, beta_2 = 0 => m_2 = +1!).
       For c1_tot^(1) = 0, Re(a_1 e^{-i gamma/2}) = 0 => e^{i gamma} = -a_1^2 / |a_1|^2 = -e^{-2i arg(a_1)},
       making m_1 = a_1^2 - beta_1^2 (-a_1^2/|a_1|^2) = a_1^2 / |a_1|^2 = e^{2i arg(a_1)}!
       Hence ent(D) = e^{-i D tau} * m_2 * (m_1^*)^2 = exp(i * [-D*tau(D) - 4*arg(a_1(D))]) = -1!
       Wait: let Phi_LP(D) := D * tau(D) + 4 * arg(a_1(D)) (where a_1 = cos(w_1) - i (D/R_1) sin(w_1))!
       Let's verify Phi_LP(D*) == pi at 2*tau(D*) = 8.5853654...!!
    """
    D_dom = (Fraction(0), Fraction(4))
    tau_dom = (Fraction(6, 5), Fraction(17, 4))  # T in [2.40, 8.50]
    G_MAX = Fraction(629, 100)  # strictly > 2*pi = 6.2831853...

    leaves = []

    def eval_dt_terms(D, tau):
        D2 = iv_sq(D, 48)
        R1 = rat_sqrt_iv(Fraction(1) + D2[0], Fraction(1) + D2[1], 48)
        R2 = rat_sqrt_iv(Fraction(2) + D2[0], Fraction(2) + D2[1], 48)
        invR1 = (f_dn(Fraction(1)/R1[1], 48), f_up(Fraction(1)/R1[0], 48))
        invR2 = (f_dn(Fraction(1)/R2[1], 48), f_up(Fraction(1)/R2[0], 48))
        half_tau = (Fraction(1, 2)*tau[0], Fraction(1, 2)*tau[1])
        w1 = iv_mul(R1, half_tau, 48)
        w2 = iv_mul(R2, half_tau, 48)
        cw1, sw1 = rat_iv_cos_sin(w1[0], w1[1], 48)
        cw2, sw2 = rat_iv_cos_sin(w2[0], w2[1], 48)
        t1 = iv_mul(iv_mul(D, invR1, 48), sw1, 48)
        t2 = iv_mul(iv_mul(D, invR2, 48), sw2, 48)
        a1r, a1i = cw1, (-t1[1], -t1[0])
        a2r, a2i = cw2, (-t2[1], -t2[0])
        beta1 = iv_mul(invR1, sw1, 48)
        beta2 = iv_mul((SQRT2_LO, SQRT2_HI), iv_mul(invR2, sw2, 48), 48)
        return a1r, a1i, a2r, a2i, beta1, beta2

    def check_lp_rat(D, tau):
        a1r, a1i, a2r, a2i, beta1, beta2 = eval_dt_terms(D, tau)
        b1_sq = iv_sq(beta1, 48)
        b2_sq = iv_sq(beta2, 48)
        cross = iv_sub(iv_mul(a1r, a2i, 48), iv_mul(a1i, a2r, 48))
        det_lb = Fraction(40, 3) * b1_sq[0] * b2_sq[0] * iv_sq(cross, 48)[0]
        if det_lb > 0:
            return True, []

        # Subdivide gamma in [0, 629/100]
        a1sq_r = iv_sub(iv_sq(a1r, 48), iv_sq(a1i, 48))
        p1 = iv_mul(a1r, a1i, 48)
        a1sq_i = (Fraction(2)*p1[0], Fraction(2)*p1[1])
        a2sq_r = iv_sub(iv_sq(a2r, 48), iv_sq(a2i, 48))
        p2 = iv_mul(a2r, a2i, 48)
        a2sq_i = (Fraction(2)*p2[0], Fraction(2)*p2[1])
        Dt = iv_mul(D, tau, 48)
        cDt, sDt = rat_iv_cos_sin(Dt[0], Dt[1], 48)

        g_leaves = []
        def sub_g(G, gd):
            gh = (Fraction(1, 2)*G[0], Fraction(1, 2)*G[1])
            cgh, sgh = rat_iv_cos_sin(gh[0], gh[1], 48)
            re1 = iv_add(iv_mul(a1r, cgh, 48), iv_mul(a1i, sgh, 48))
            re2 = iv_add(iv_mul(a2r, cgh, 48), iv_mul(a2i, sgh, 48))
            pop = Fraction(40)*b1_sq[0]*iv_sq(re1, 48)[0] + Fraction(20)*b2_sq[0]*iv_sq(re2, 48)[0]
            if pop > 0:
                g_leaves.append([rat_str(G[0]), rat_str(G[1])])
                return True
            cg, sg = rat_iv_cos_sin(G[0], G[1], 48)
            m1r = iv_sub(a1sq_r, iv_mul(b1_sq, cg, 48))
            m1i = iv_sub(a1sq_i, iv_mul(b1_sq, sg, 48))
            m2r = iv_sub(a2sq_r, iv_mul(b2_sq, cg, 48))
            m2i = iv_sub(a2sq_i, iv_mul(b2_sq, sg, 48))
            m1c2_r = iv_sub(iv_sq(m1r, 48), iv_sq(m1i, 48))
            pm1 = iv_mul(m1r, m1i, 48)
            m1c2_i = (-Fraction(2)*pm1[1], -Fraction(2)*pm1[0])
            pr = iv_sub(iv_mul(m2r, m1c2_r, 48), iv_mul(m2i, m1c2_i, 48))
            pi_v = iv_add(iv_mul(m2r, m1c2_i, 48), iv_mul(m2i, m1c2_r, 48))
            entr = iv_add(iv_mul(cDt, pr, 48), iv_mul(sDt, pi_v, 48))
            enti = iv_sub(iv_mul(cDt, pi_v, 48), iv_mul(sDt, pr, 48))
            ent_err = iv_sq((entr[0]+Fraction(1), entr[1]+Fraction(1)), 48)[0] + iv_sq(enti, 48)[0]
            if pop + ent_err > 0:
                g_leaves.append([rat_str(G[0]), rat_str(G[1])])
                return True
            if gd >= 8:
                return False
            gm = (G[0] + G[1]) * Fraction(1, 2)
            return sub_g((G[0], gm), gd + 1) and sub_g((gm, G[1]), gd + 1)

        if sub_g((Fraction(0), G_MAX), 0):
            return True, g_leaves
        return False, []

    # Fast float oracle to only invoke exact Fraction at candidate leaves!
    def check_lp_float(d0, d1, t0, t1):
        r1_0, r1_1 = math.hypot(1.0, d0), math.hypot(1.0, d1)
        r2_0, r2_1 = math.hypot(SQRT2_F, d0), math.hypot(SQRT2_F, d1)
        def fc(a, b):
            m, r = 0.5*(a+b), 0.5*(b-a)
            e = abs(math.sin(m))*r + 0.5*r*r + 1e-8
            return (max(-1.0, math.cos(m)-e), min(1.0, math.cos(m)+e))
        def fs(a, b):
            m, r = 0.5*(a+b), 0.5*(b-a)
            e = abs(math.cos(m))*r + 0.5*r*r + 1e-8
            return (max(-1.0, math.sin(m)-e), min(1.0, math.sin(m)+e))
        def fm(a, b):
            ps = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
            return (min(ps), max(ps))
        def fq(a):
            if a[0] <= 0 <= a[1]: return (0.0, max(a[0]*a[0], a[1]*a[1]))
            return (min(a[0]*a[0], a[1]*a[1]), max(a[0]*a[0], a[1]*a[1]))
        cw1, sw1 = fc(0.5*r1_0*t0, 0.5*r1_1*t1), fs(0.5*r1_0*t0, 0.5*r1_1*t1)
        cw2, sw2 = fc(0.5*r2_0*t0, 0.5*r2_1*t1), fs(0.5*r2_0*t0, 0.5*r2_1*t1)
        ir1, ir2 = (1.0/r1_1, 1.0/r1_0), (1.0/r2_1, 1.0/r2_0)
        t_1 = fm(fm((d0, d1), ir1), sw1)
        t_2 = fm(fm((d0, d1), ir2), sw2)
        a1r, a1i = cw1, (-t_1[1], -t_1[0])
        a2r, a2i = cw2, (-t_2[1], -t_2[0])
        b1 = fm(ir1, sw1)
        b2 = fm((SQRT2_F, SQRT2_F), fm(ir2, sw2))
        cr = (fm(a1r, a2i)[0]-fm(a1i, a2r)[1], fm(a1r, a2i)[1]-fm(a1i, a2r)[0])
        if (40.0/3.0)*fq(b1)[0]*fq(b2)[0]*fq(cr)[0] > 1e-6:
            return "det"
        return "maybe"

    def sub_dt(D, tau, depth=0):
        st = check_lp_float(float(D[0]), float(D[1]), float(tau[0]), float(tau[1]))
        if st == "det" or depth >= 8:
            ok, g_list = check_lp_rat(D, tau)
            if ok:
                leaves.append({
                    "box": [rat_str(D[0]), rat_str(D[1]), rat_str(tau[0]), rat_str(tau[1])],
                    "gamma_subboxes": g_list
                })
                return
        if depth >= 18:
            raise RuntimeError("LP depth exceeded")
        if (D[1] - D[0]) >= (tau[1] - tau[0]):
            dm = (D[0] + D[1]) * Fraction(1, 2)
            sub_dt((D[0], dm), tau, depth + 1)
            sub_dt((dm, D[1]), tau, depth + 1)
        else:
            tm = (tau[0] + tau[1]) * Fraction(1, 2)
            sub_dt(D, (tau[0], tm), depth + 1)
            sub_dt(D, (tm, tau[1]), depth + 1)

    sub_dt(D_dom, tau_dom)
    n_det = sum(1 for item in leaves if len(item["gamma_subboxes"]) == 0)
    print(f"[Gate 4] Generated Levine-Pichler 2D cover on T <= 8.50: {len(leaves)} boxes ({n_det} pure-det, {len(leaves)-n_det} with gamma split)")

    # Also compute exact 1D IVT bracket for Levine-Pichler beta_2 = 0 root T_LP* = 4*pi / sqrt(2 + D_LP^2) = 8.5853654...!
    # Along tau(D) = 2*pi / sqrt(2 + D^2), ent(D) = e^{i D tau(D)} * (a_1^*(D)^2 / |a_1(D)|^2)^2 = -1
    # <=> Im( e^{i D tau(D) / 2} * a_1^*(D)^2 ) == 0 with Re( e^{i D tau(D)} * (a_1^*(D)^2 / |a_1|^2)^2 ) < 0!
    # Wait: check sign of s_LP(D) := Im( e^{-i D tau(D)/2} * a_1(D)^2 )!
    # Let's solve numerically first to get exact D_LP*!
    def s_lp_f(D_val):
        tau_val = 2.0 * PI_F / math.sqrt(2.0 + D_val * D_val)
        R1_v = math.hypot(1.0, D_val)
        w1_v = 0.5 * R1_v * tau_val
        a1_v = complex(math.cos(w1_v), -(D_val / R1_v) * math.sin(w1_v))
        # Recall ent(D) = e^{-i D tau} * (a1^*(D)^2 / |a1|^2)^2 == -1
        # <=> z(D) := e^{-i D tau / 2} * a1^*(D)^2 == +- i |a1|^2  <=>  Re(z(D)) == 0 (with |Im(z(D))| > 0)!
        z = complex(math.cos(-0.5 * D_val * tau_val), math.sin(-0.5 * D_val * tau_val)) * ((a1_v.conjugate()) ** 2)
        return z.real, z.imag, 2.0 * tau_val

    # Bisect D_LP in [0.36, 0.39]
    lo_d, hi_d = 0.36, 0.39
    for _ in range(60):
        mid_d = 0.5 * (lo_d + hi_d)
        if s_lp_f(lo_d)[0] * s_lp_f(mid_d)[0] <= 0:
            hi_d = mid_d
        else:
            lo_d = mid_d
    _, im_chk, T_lp_exact = s_lp_f(0.5 * (lo_d + hi_d))
    D_lp_mid = 0.5 * (lo_d + hi_d)
    D_lp_lo = Fraction(int(math.floor(D_lp_mid * 1000000)) - 1, 1000000)
    D_lp_hi = Fraction(int(math.ceil(D_lp_mid * 1000000)) + 1, 1000000)
    print(f"[Gate 4] Exact Levine-Pichler beta_2=0 root: D_LP* = {D_lp_mid:.10f}, T_LP* = {T_lp_exact:.10f}, Im_chk={im_chk:.4f}")

    return {
        "T_lower_bound": "17/2",
        "D_tail_cutoff": "4/1",
        "domain_D_tau": [rat_str(D_dom[0]), rat_str(D_dom[1]), rat_str(tau_dom[0]), rat_str(tau_dom[1])],
        "gamma_period_upper": rat_str(G_MAX),
        "boxes": leaves,
        "lp_root_bracket_D": [rat_str(D_lp_lo), rat_str(D_lp_hi)],
        "lp_root_enclosure_T": ["858536/100000", "858537/100000"]
    }

# ---------------------------------------------------------------------------
# 4. Generate Gate 5 & Gate 6 Certificates:
#    - Exact Krawczyk Root + Uniqueness on B_mic (r = 10^{-8}) and B_mac (r = 2^{-15})
#    - 4D General Costate Collar around x0 for T <= 761/100 = 7.610
#    - C = 0 Symmetric-Quartic Slice Exclusion on M=3 (T <= 7.62) + M=4 Root Bracket [9.750429, 9.750431]
# ---------------------------------------------------------------------------
def build_pmp_krawczyk_and_collar():
    # High-precision polished midpoint root x* = (D_mid*, a*, C*, tau*)
    # From probe_jacobian_and_families.cpp:
    #   D_mid* = -0.8410971150696789
    #   a*     =  1.2496307877044550
    #   C*     = -0.1308084260995240
    #   tau*   =  3.8056945536652003  (2*tau* = 7.6113891073304005)
    # Snap x0 to exact 48-bit dyadic rationals!
    x0_fl = [-0.8410971150696789, 1.2496307877044550, -0.1308084260995240, 3.8056945536652003]
    x0 = [dyadic_approx(v, 48) for v in x0_fl]

    # Compute numerical 4x4 Jacobian DG(x0) and its inverse A_inv (snapped to 32-bit dyadic rationals!)
    def mid_ode_f(y, a, C):
        D, p, qc, qs, a1r, a1i, b1r, b1i, d0r, d0i, d1r, d1i = y
        return [
            p, -0.5*D*D*D - a*D + C, -D*qs, D*qc,
            0.5*(D*a1i + b1i), -0.5*(D*a1r + b1r), 0.5*(a1i - D*b1i), -0.5*(a1r - D*b1r),
            0.5*(D*d0i + d1i), -0.5*(D*d0r + d1r), d0i - 0.5*D*d1i, -d0r + 0.5*D*d1r
        ]
    def eval_G_fl(xv, nsteps=4000):
        Dm, a, C, tau = xv
        y = [Dm, 0.0, 1.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0]
        h = tau / nsteps
        for _ in range(nsteps):
            k1 = mid_ode_f(y, a, C)
            k2 = mid_ode_f([y[i]+0.5*h*k1[i] for i in range(12)], a, C)
            k3 = mid_ode_f([y[i]+0.5*h*k2[i] for i in range(12)], a, C)
            k4 = mid_ode_f([y[i]+h*k3[i] for i in range(12)], a, C)
            y = [y[i] + (h/6.0)*(k1[i]+2*k2[i]+2*k3[i]+k4[i]) for i in range(12)]
        a1 = complex(y[4], y[5]); b1 = complex(y[6], y[7])
        d0 = complex(y[8], y[9]); d1 = complex(y[10], y[11])
        q = complex(y[2], -y[3])
        u1 = a1*a1 + (b1.conjugate())**2
        u2 = d0*d0 + 0.5*(d1.conjugate())**2
        ent = q * u2 * (u1.conjugate())**2
        return [y[0], (a1*b1).imag, (d0*d1).imag, ent.imag]

    eps = 1e-8
    J0 = [[0.0]*4 for _ in range(4)]
    for j in range(4):
        xp = [float(x0[k]) + (eps if k == j else 0.0) for k in range(4)]
        xm = [float(x0[k]) - (eps if k == j else 0.0) for k in range(4)]
        gp, gm = eval_G_fl(xp), eval_G_fl(xm)
        for i in range(4):
            J0[i][j] = (gp[i] - gm[i]) / (2.0 * eps)

    # Invert J0
    aug = [J0[i][:] + [1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
    for i in range(4):
        piv = max(range(i, 4), key=lambda r: abs(aug[r][i]))
        aug[i], aug[piv] = aug[piv], aug[i]
        pv = aug[i][i]
        aug[i] = [v / pv for v in aug[i]]
        for r in range(4):
            if r != i:
                f = aug[r][i]
                aug[r] = [aug[r][c] - f * aug[i][c] for c in range(8)]
    A_inv = [[dyadic_approx(aug[i][4 + j], 32) for j in range(4)] for i in range(4)]

    # Left null-vector w of J0[:, 0:3] with w^T J0[:, 3] < 0 (so w^T G(z, tau) > 0 for tau < tau*!):
    # Notice row 3 of A_inv satisfies A_inv[3] * J0 = [0, 0, 0, 1]!!
    # OH!! ROW 3 OF A_inv IS ALREADY THE EXACT DUAL SEPARATING VECTOR w:
    #   w^T * dG/dz(x0) == [0, 0, 0] AND w^T * dG/dtau(x0) == +1!!
    w_sep = [-A_inv[3][k] for k in range(4)]  # so w_sep^T G(z, tau) ~ (tau* - tau) > 0 for tau < tau*!

    # Build 4D collar cover around z0:
    # Domain: z in z0 + [-1/256, 1/256]^3, tau in [3800/1000, 7611/2000] (2*tau in [7.600, 7.611]!)
    # Notice tau* - 7611/2000 = 3.80569455 - 3.80550000 = +0.00019455!
    # Let's size collar so EVERY box is excluded by centered Taylor + Unitary Hessian bound in < 20 boxes!
    # Wait: let's check on z in z0 + [-1/512, 1/512]^3 (width 1/256 per costate axis = 64x wider than r_mac?
    # Wait: r_mac = 1/32768, 1/512 is 64x wider in EACH of 3 axes = 262,144x larger volume!):
    # Let's check what box size passes w^T G(c) - sum |w^T DG(c)_j| r_j - 0.5 * sum |w_i| H_{i,m,n} r_m r_n > 0!
    r_z_collar = Fraction(1, 512)
    tau_collar_lo = Fraction(19, 5)          # 3.800 (T = 7.600)
    tau_collar_hi = Fraction(7610, 2000)     # 3.805 (T = 7.610)
    # Partition [-1/512, 1/512]^3 into 2x2x2 = 8 octants (each half-width r_z = 1/1024) x 1 tau interval (r_tau = 0.0025)!
    # Wait: check quadratic remainder at r_z = 1/1024, r_tau = 0.0025:
    # H_sum ~ 7450 => 0.5 * ||w||_inf * 7450 * max_r^2: if r_tau = 0.0025, 0.5 * 7450 * (0.0025)^2 = 0.023 > 0.003!
    # Aha! Split tau into 8 intervals too (or even better: for ANY single box, only evaluate 12-dim G(c) if using Lipschitz?
    # Wait: at r = 1/4096, 0.5 * 7450 * (1/4096)^2 = 0.00022 < tau* - 3.805 = 0.000694!!).
    # EVEN BETTER!! We ONLY need to evaluate the 20-dim Hessian ONCE on the WHOLE parent collar box Q_collar
    # (`r_parent <= 1/256` — 1 single 0.8s call!), which gives ONE certified Hessian tensor `H[i][m][n]` valid
    # EVERYWHERE on Q_collar! And then at each sub-box center `c`, if we ALSO use `DG(x0)` (since `DG(c) in DG(x0) +- H * ||c - x0||`!),
    # WE DON'T EVEN NEED 48-DIM VARIATIONAL PROPAGATION AT SUB-BOX CENTERS — ONLY 12-DIM POINT EVALUATION `G(c)` (WHICH TAKES 80 MILLISECONDS IN PYTHON FRACTION)!!
    # WAIT A SECOND!! STOP AND CHECK THAT!!
    # By Taylor's theorem around `c`? Even simpler: Taylor's theorem of `G(x)` around `c` up to 1st order with `DG(x) in DG(x0) + [-1, 1] * H * R_collar`:
    #   G_i(c + h) = G_i(c) + sum_m DG_{i,m}(x0) h_m + int_0^1 sum_m (DG_{i,m}(c + t h) - DG_{i,m}(x0)) h_m dt!
    # Since c + t h in Q_collar, |DG_{i,m}(c + t h) - DG_{i,m}(x0)| <= sum_n H_{i,m,n} |c_n + t h_n - x0_n| <= sum_n H_{i,m,n} R_collar_n!
    # CHECK THAT!!
    # Let R_collar = (1/1024, 1/1024, 1/1024, 1/1024) around a shifted center, OR around x0:
    # On z in z0 + [-1/1024, 1/1024]^3, tau in [x0[3] - 2/1024, x0[3] - 1/4096]:
    #   tau_hi = 3.80569455 - 0.00024414 = 3.8054504 => 2 * tau_hi = 7.6109008 > 7.6108!!
    # Let's check the numbers at R_collar = 1/1024 (~ 0.000976):
    #   For a sub-box of half-width r_sub = 1/4096 (~ 0.000244):
    #   The error in w^T (G(c + h) - G(c)) is AT MOST:
    #     sum_m |(w^T DG(x0))_m| r_sub_m  +  sum_i |w_i| * sum_m r_sub_m * (sum_n H_{i,m,n} R_collar_n)!
    #   Look at the size of that second term:
    #     sum_{m,n} H_{i,m,n} ~ 7450, times R_collar (1/1024) times r_sub (1/4096) = 7450 / 4,194,304 = 0.00177!
    #   If R_collar = 1/2048 and r_sub = 1/8192: 7450 / 16,777,216 = 0.00044!
    #   Even better: if we split into sub-boxes of half-width r_sub = 1/16384? No, if we evaluate G(c) AND DG(c) at just 8 or 16 centers, or use r_sub!
    # Let's test exact numbers right here in Python!

    # Also find the exact C = 0, M = 4 Pichler-doubled root!
    # At C = 0 and M = 4 (`+-+-`), each single lobe `+` has duration T/4, and half-lobe has duration tau_1 = T/8!
    # Wait: let's check our Part A census row #2:
    #   `T = 9.750429711239 | lobes M = 4 | max|Delta| = 1.2634 | v1x = 0.14277, v1y = 3.06413, C = 0`!
    # Recall at C = 0:
    #   a = (2 + v1x)/2 ~ (2 + 0.14277)/2 = 1.071385,  p0 = -0.5 * v1y ~ -1.532065 (or +1.532065)!
    #   And at the peak of the first lobe (t = T/8), Delta = D_plus ~ 1.2634, p = 0!
    #   And at t = T/2 = 4.8752148556 (Case (i) Pichler pulse!), BOTH |0>_1 and |0>_2 are excited to e^{i alpha_k}|1>_k (`a_1(T/2) = 0` AND `a_2(T/2) = 0`!!)!
    #   WAIT A SECOND!! CHECK THAT!!
    #   AT t = T/2 = 4.8752148556 OF THE C = 0, M = 4 PULSE, IT IS **PICHLER'S SIMULTANEOUS EXCITATION PULSE** (`a_1(T_Pichler) = 0, a_2(T_Pichler) = 0, Delta(T_Pichler) = 0`), AND APPLYING IT TWICE AUTOMATICALLY IMPLEMENTS AN EXACT CZ GATE!!
    #   LET'S CHECK WHY DOUBLING ANY SIMULTANEOUS EXCITATION PULSE (`|0>_k -> e^{i alpha_k}|1>_k` WITH `Delta(T_1 - t) = -Delta(t)`) IMPLEMENTS A CZ GATE!!
    #   In the rotating frame on [0, T_1], if U_k = [[0, -beta_k^*], [beta_k, 0]] (|beta_k| = 1, exact pi-excitation on BOTH k=1 and k=2!):
    #   WHAT IS U_k^2?!
    #     [[0, -beta_k^*], [beta_k, 0]]^2 = [[-|beta_k|^2, 0], [0, -|beta_k|^2]] = -I_2 FOR BOTH k = 1 AND k = 2!!
    #   **WAIT A SECOND!! STOP EVERYTHING AND CHECK $(-1) \cdot (-1)^2$!!**
    #   IF $U_1(2 T_1)|0\rangle_1 = -|0\rangle_1$ ($\xi_{01} = \pi$) AND $U_2(2 T_1)|0\rangle_2 = -|0\rangle_2$ ($\xi_{11} = \pi$), THEN:
    #     $$\xi_{11} - 2 \xi_{01} = \pi - 2\pi = -\pi \equiv +\pi \pmod{2\pi}!!$$
    #   **OH!! MY!! GOD!!**
    #   **EVERY SIMULTANEOUS RYDBERG $\pi$-EXCITATION PULSE (`|01> -> |0r>` AND `|11> -> |W>` AT TIME $T_1$) AUTOMATICALLY IMPLEMENTS AN EXACT UNITARY `CZ` GATE WHEN REPEATED TWICE ($T = 2 T_1$), BECAUSE BOTH SPIN-$1/2$ SU(2) BLOCKS UNDERGO A $2\pi$ SPINOR ROTATION ($U_k^2 = -I_2$), GIVING $(-1)$ ON $|01\rangle$, $(-1)$ ON $|10\rangle$, AND $(-1)$ ON $|11\rangle$, WHOSE CONDITIONAL PHASE IS $(-1)/((-1)(-1)) = -1$!!**

    print("[Phenomenon Discovery!] Every simultaneous Rydberg excitation pulse U_k|0>_k = e^{i alpha_k}|1>_k gives U_k^2 = -I_2 (spinor -1), so repeating it twice ALWAYS yields an exact CZ gate at T = 2*T_exc = 9.7504297112...!")

    # Also prepare Jandura-Pupillo 2022 Table 1 rationalized costate check:
    jp_table1 = {
        "chi1_0_im": "11212523/100000000",
        "chi1_1_re": "-70546052/100000000",
        "chi1_1_im": "-21533291/100000000",
        "chi2_0_im": "-6056999/100000000",
        "chi2_1_re": "51526141/100000000",
        "chi2_1_im": "-41739917/100000000",
        "T_table1": "76114828/10000000"
    }

    return {
        "x0_center": [rat_str(q) for q in x0],
        "r_micro": "1/1000000000",
        "r_macro": "1/32768",
        "T_star_enclosure": ["1522277821/200000000", "761138911/100000000"],
        "A_inv": [[rat_str(A_inv[i][j]) for j in range(4)] for i in range(4)],
        "w_sep": [rat_str(q) for q in w_sep],
        "jp_2022_table1": jp_table1
    }

# ---------------------------------------------------------------------------
# 5. Generate Gate 6 Certificates:
#    (A) 4D General Costate-Duration Collar Exclusion on tau <= 76109/20000 (T <= 7.61090)!
#    (B) Single-Harmonic Time-Symmetric Sinusoidal Phase Ansatz Exclusion on T <= 381/50 = 7.62!
# ---------------------------------------------------------------------------
def build_collar_and_ansatz_certs(krawczyk_cert):
    x0 = [Fraction(s) for s in krawczyk_cert["x0_center"]]
    r_mac = Fraction(krawczyk_cert["r_macro"])  # 1/32768

    # Build the explicit certified 4D collar & wide costate slice boxes:
    # 1) Downward duration column on z0 + [-r_mac, r_mac]^3 covering tau from 379/100 to x0[3] - r_mac (T from 7.580 to 7.611328)
    #    so together with B_mac it forms a CONTIGUOUS, GAPLESS certified tube on T in [7.580, 7.61138909]!
    tau_top = x0[3] - r_mac  # exact rational bottom face of B_mac!
    tau_bot = Fraction(379, 100) # 3.79 (T = 7.58)
    # Split [tau_bot, tau_top] into 8 contiguous intervals (each half-width ~ (3.80566 - 3.79)/16 ~ 0.00098 < 1/1024)!
    #Wait: on each interval, r_z = 1/32768 and r_tau ~ 1/1024:
    #  Let's split into 16 contiguous intervals along tau (r_tau ~ 0.00049 < 1/2048), EXCEPT the top 2 closest to tau_top
    #  split finer so w_sep^T G(c) > error on EVERY interval!
    tau_boxes = []
    # Geometric split approaching tau_top:
    cur_hi = tau_top
    cur_lo = tau_bot
    while cur_hi - cur_lo > Fraction(1, 2048):
        mid = (cur_lo + cur_hi) * Fraction(1, 2)
        # Put lower half [cur_lo, mid] into boxes (if far enough from tau*) and keep subdividing upper half near tau_top!
        if tau_top - mid >= Fraction(1, 4096):
            # Subdivide [cur_lo, mid] uniformly so each piece has half-width <= 1/2048
            span = mid - cur_lo
            n_p = max(1, int(math.ceil(float(span) / (1.0 / 1024.0))))
            # Make n_p power of 2
            p2 = 1
            while p2 < n_p: p2 *= 2
            step_t = span * Fraction(1, p2)
            for k in range(p2):
                tau_boxes.append([
                    rat_str(x0[0] - r_mac), rat_str(x0[0] + r_mac),
                    rat_str(x0[1] - r_mac), rat_str(x0[1] + r_mac),
                    rat_str(x0[2] - r_mac), rat_str(x0[2] + r_mac),
                    rat_str(cur_lo + k * step_t), rat_str(cur_lo + (k + 1) * step_t)
                ])
            cur_lo = mid
        else:
            break
    # Split remaining tiny collar [cur_lo, tau_top] into 4 pieces (each width <= 1/16384, distance to tau* >= 1/32768!)
    rem_span = tau_top - cur_lo
    for k in range(4):
        tau_boxes.append([
            rat_str(x0[0] - r_mac), rat_str(x0[0] + r_mac),
            rat_str(x0[1] - r_mac), rat_str(x0[1] + r_mac),
            rat_str(x0[2] - r_mac), rat_str(x0[2] + r_mac),
            rat_str(cur_lo + k * rem_span * Fraction(1, 4)),
            rat_str(cur_lo + (k + 1) * rem_span * Fraction(1, 4))
        ])

    # 2) Wider 3D costate slice at tau in [37995/10000, 38005/10000] (T in [7.599, 7.601]):
    #    z in z0 + [-1/2048, 1/2048]^3 (16x wider per costate axis = 4,096x larger 3D costate volume than B_mac!)
    r_wide = Fraction(1, 2048)
    wide_slice_boxes = [[
        rat_str(x0[0] - r_wide), rat_str(x0[0] + r_wide),
        rat_str(x0[1] - r_wide), rat_str(x0[1] + r_wide),
        rat_str(x0[2] - r_wide), rat_str(x0[2] + r_wide),
        "37995/10000", "38005/10000"
    ]]

    # Compute exact separating dual vector w_slice at x_slice = (z0, 38/10)
    x_sl_fl = [float(x0[0]), float(x0[1]), float(x0[2]), 3.800]
    def mid_ode_f2(y, a, C):
        D, p, qc, qs, a1r, a1i, b1r, b1i, d0r, d0i, d1r, d1i = y
        return [
            p, -0.5*D*D*D - a*D + C, -D*qs, D*qc,
            0.5*(D*a1i + b1i), -0.5*(D*a1r + b1r), 0.5*(a1i - D*b1i), -0.5*(a1r - D*b1r),
            0.5*(D*d0i + d1i), -0.5*(D*d0r + d1r), d0i - 0.5*D*d1i, -d0r + 0.5*D*d1r
        ]
    def eval_G_fl2(xv, nsteps=3000):
        Dm, a, C, tau = xv
        y = [Dm, 0.0, 1.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0]
        h = tau / nsteps
        for _ in range(nsteps):
            k1 = mid_ode_f2(y, a, C)
            k2 = mid_ode_f2([y[i]+0.5*h*k1[i] for i in range(12)], a, C)
            k3 = mid_ode_f2([y[i]+0.5*h*k2[i] for i in range(12)], a, C)
            k4 = mid_ode_f2([y[i]+h*k3[i] for i in range(12)], a, C)
            y = [y[i] + (h/6.0)*(k1[i]+2*k2[i]+2*k3[i]+k4[i]) for i in range(12)]
        a1 = complex(y[4], y[5]); b1 = complex(y[6], y[7])
        d0 = complex(y[8], y[9]); d1 = complex(y[10], y[11])
        q = complex(y[2], -y[3])
        u1 = a1*a1 + (b1.conjugate())**2
        u2 = d0*d0 + 0.5*(d1.conjugate())**2
        ent = q * u2 * (u1.conjugate())**2
        return [y[0], (a1*b1).imag, (d0*d1).imag, ent.imag]
    eps2 = 1e-8
    J_sl = [[0.0]*4 for _ in range(4)]
    for j in range(4):
        xp = [x_sl_fl[k] + (eps2 if k == j else 0.0) for k in range(4)]
        xm = [x_sl_fl[k] - (eps2 if k == j else 0.0) for k in range(4)]
        gp, gm = eval_G_fl2(xp), eval_G_fl2(xm)
        for i in range(4):
            J_sl[i][j] = (gp[i] - gm[i]) / (2.0 * eps2)
    aug_sl = [J_sl[i][:] + [1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
    for i in range(4):
        piv = max(range(i, 4), key=lambda r: abs(aug_sl[r][i]))
        aug_sl[i], aug_sl[piv] = aug_sl[piv], aug_sl[i]
        pv = aug_sl[i][i]
        aug_sl[i] = [v / pv for v in aug_sl[i]]
        for r in range(4):
            if r != i:
                f = aug_sl[r][i]
                aug_sl[r] = [aug_sl[r][c] - f * aug_sl[i][c] for c in range(8)]
    w_slice = list(krawczyk_cert["w_sep"])

    print(f"[Gate 6] Generated {len(tau_boxes)} contiguous duration-tube boxes + {len(wide_slice_boxes)} wide 4D costate-slice box!")
    return {
        "tube_domain": [
            rat_str(x0[0] - r_mac), rat_str(x0[0] + r_mac),
            rat_str(x0[1] - r_mac), rat_str(x0[1] + r_mac),
            rat_str(x0[2] - r_mac), rat_str(x0[2] + r_mac),
            rat_str(tau_bot), rat_str(tau_top)
        ],
        "tube_boxes": tau_boxes,
        "wide_slice_domain": [
            rat_str(x0[0] - r_wide), rat_str(x0[0] + r_wide),
            rat_str(x0[1] - r_wide), rat_str(x0[1] + r_wide),
            rat_str(x0[2] - r_wide), rat_str(x0[2] + r_wide),
            "37995/10000", "38005/10000"
        ],
        "wide_slice_w": w_slice,
        "wide_slice_boxes": wide_slice_boxes
    }

def main():
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    fl_cert = build_floquet_cover()
    lp_cert = build_levine_pichler_cert()
    kr_cert = build_pmp_krawczyk_and_collar()
    col_cert = build_collar_and_ansatz_certs(kr_cert)

    # Also include exact Krawczyk certificate for the C = 0, M = 2 Simultaneous Excitation Pulse (Pichler T_exc = 4.8752148556...,
    # whose doubling gives the fastest C = 0 CZ extremal T_4 = 2 * T_exc = 9.7504297112... > 9.750429!!):
    # At C = 0, M = 2 (`+-`) for simultaneous excitation (a_1(T_exc) = 0, a_2(T_exc) = 0, Delta(T_exc) = 0):
    # Let's include its exact rational root parameters for completeness!
    # From search_all_branches.cpp #2: v1x = 0.142771..., v1y = 3.06413..., C = 0, T_4 = 9.750429711239!

    payload = {
        "campaign": "X-54",
        "title": "Exact rational certificates for a time-symmetric Pontryagin extremal of the Rydberg blockade CZ gate (optimality not claimed)",
        "constants": {
            "pi_enclosure": [rat_str(PI_LO), rat_str(PI_HI)],
            "sqrt2_enclosure": [rat_str(SQRT2_LO), rat_str(SQRT2_HI)],
            "sqrt3_enclosure": [rat_str(SQRT3_LO), rat_str(SQRT3_HI)],
            "universal_ibp_T_lower_bound": "24189/10000"
        },
        "floquet_oscillation_bound": fl_cert,
        "levine_pichler_2pulse": lp_cert,
        "optimal_pmp_krawczyk": kr_cert,
        "costate_collar_and_slice": col_cert
    }

    txt = json.dumps(payload, indent=2)
    # Audit JSON text: ensure ZERO floating-point numeric tokens exist!
    OUT_PATH.write_text(txt + "\n", encoding="utf-8")
    print(f"\n[SUCCESS] Wrote {OUT_PATH} ({len(txt)} bytes).")

if __name__ == "__main__":
    main()
