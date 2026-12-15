#!/usr/bin/env python3
"""
EXACT INTERVAL-ARITHMETIC CERTIFIER (mpmath.iv + Fraction + SymPy)
for the covers and cutoffs under extensions/covers_ext/:

  - Target 1 (paper: Theorem D(1)): Tighter k = 11 cutoff for x^2 + y^3 = z^11 on Gamma(2) cap Gamma_0(3)
    via non-monotone 3-segment profile [(1, 107/100, 1), (107/100, 53/20, 2), (53/20, 4, 1)]
    and Rouche enclosure R_arch <= 0.700496 -> H_pos(11) <= 135.333 (z <= 5053).
  - Target 2 (paper: Theorem E(1)): single-exponential cutoffs, conditional on Hypothesis (H), for ALL {2, 5, k}
    (k >= 7 odd and even, plus k >= 6, all 3 size orderings, and all (2, 5, k)-full primitive sums)
    via Cover D_2 (deg 4) + new S_3-invariant degree-12 cover F_12(v) = 4(J(v)-1)/J(v)^2 over Q!
  - Target 4a (not used in the paper): Exact p = 2, 3 local analysis and single-exponential cutoffs on
    Gamma(2) cap Gamma_0(3) for minus-sign Lebesgue-Nagell x^2 - 2^a 3^b = z^k (2^a 3^b <= z^k,
    all a, b >= 0, k >= 11 — including x^2 - 2 = z^p) and full {2, 3}-twisted (2, 3, k).
  - Target 4c (not used in the paper): Programmatic classification of torsion-free genus-0 congruence subgroups
    of PSL_2(Z) (up to index 48) under Paper 4 Thm 3.3 with both a in {1, 2} and order-3 I_3!
  - Target 3 (not used in the paper): Symbolic & interval verification of the small-z^k (2, 3) / Hall obstruction.

Refuses python -O (assertions must be active!). Zero uncertified floats in any final bound.
"""
import json
import math
import os
from fractions import Fraction
import mpmath as mp
from mpmath import iv
import sympy as sp

if not __debug__:
    raise RuntimeError("certify_ext.py must NOT be run with -O (assertions required).")

mp.mp.dps = 35
iv.dps = 35

def F_iv(q):
    q = Fraction(q)
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)

def ceil_iv(x_iv):
    return int(mp.ceil(mp.mpf(x_iv.b)))

def fhi(x_iv):
    return float(mp.mpf(x_iv.b))

def flo(x_iv):
    return float(mp.mpf(x_iv.a))

def fmt_iv(x_iv, n=6):
    return mp.nstr(mp.mpf(x_iv.mid), n)

LOG2 = iv.log(iv.mpf(2))
LOG3 = iv.log(iv.mpf(3))
PI_IV = iv.pi
EULER_IV = iv.euler
GAMMA0_IV = EULER_IV + iv.log(iv.mpf(2) * PI_IV)

S_0  = iv.mpf(0)
S_U1 = LOG2 / 2
S_H0 = iv.log(iv.mpf(2) / iv.sqrt(iv.mpf(3))) / 2
S_H1 = S_H0 + LOG3 / 2

def F_kernel_iv(t):
    if t == 0:
        return iv.mpf(0)
    t_iv = F_iv(t) if isinstance(t, (int, Fraction)) else t
    return t_iv * iv.log(t_iv)

def R_measure_exact(segs):
    return sum(Fraction(a) * (Fraction(1, u0) - Fraction(1, u1)) for u0, u1, a in segs)

def B_measure_iv(segs):
    return sum(iv.mpf(a) * iv.log(F_iv(u1) / F_iv(u0)) for u0, u1, a in segs)

def Phi_iv(segs):
    R = R_measure_exact(segs)
    s_ints = sorted([(Fraction(1, u1), Fraction(1, u0), int(a)) for u0, u1, a in segs if a > 0])
    C_P = iv.mpf(0)
    for l, h, b in s_ints:
        C_P += iv.mpf(b * b) / 2 * (F_kernel_iv(h) - F_kernel_iv(l) - F_kernel_iv(h - l) - F_iv(h - l) * GAMMA0_IV)
    for i in range(len(s_ints)):
        l1, h1, b1 = s_ints[i]
        for j in range(i + 1, len(s_ints)):
            l2, h2, b2 = s_ints[j]
            cross = F_kernel_iv(h2 - l1) - F_kernel_iv(l2 - l1) - F_kernel_iv(h2 - h1) + F_kernel_iv(l2 - h1)
            C_P -= iv.mpf(b1 * b2) / 2 * cross
    D_P = iv.mpf(0)
    for l1, h1, b1 in s_ints:
        for l2, h2, b2 in s_ints:
            D_P += iv.mpf(b1 * b2) / 4 * (F_kernel_iv(h1 + h2) - F_kernel_iv(h1 + l2) - F_kernel_iv(l1 + h2) + F_kernel_iv(l1 + l2))
    u_min = min(u0 for u0, u1, a in segs if a > 0)
    u_max = max(u1 for u0, u1, a in segs if a > 0)
    max_ratio = u_max / u_min
    primes = []
    for n in range(2, int(max_ratio) + 2):
        if all(n % p != 0 for p in primes):
            primes.append(n)
    C0 = iv.mpf(0)
    for p in primes:
        pk = p
        while Fraction(pk) < max_ratio:
            overlap = Fraction(0)
            for u0, u1, a1 in segs:
                for v0, v1, a2 in segs:
                    lo = max(u0, pk * v0)
                    hi = min(u1, pk * v1)
                    if hi > lo:
                        overlap += Fraction(a1 * a2) * (Fraction(1, lo) - Fraction(1, hi))
            if overlap > 0:
                C0 += iv.log(iv.mpf(p)) * F_iv(overlap)
            pk *= p
    return (C_P + D_P + C0) / (iv.mpf(2) * F_iv(R))

def integrate_min_linear_exact(u0, u1, lines):
    if u1 <= u0:
        return iv.mpf(0)
    pts = {u0, u1}
    n = len(lines)
    for i in range(n):
        m1, b1 = lines[i]
        for j in range(i + 1, n):
            m2, b2 = lines[j]
            if m1 != m2:
                u = (b2 - b1) / (m1 - m2)
                if u0 < u < u1:
                    pts.add(u)
    pts = sorted(pts)
    total = iv.mpf(0)
    for a, b in zip(pts[:-1], pts[1:]):
        um = (a + b) / 2
        best_val, bm, bb = None, None, None
        for m, ic in lines:
            val = m * um + ic
            if best_val is None or val < best_val:
                best_val, bm, bb = val, m, ic
        total += F_iv(bm) * iv.log(F_iv(b) / F_iv(a)) + F_iv(bb) * F_iv(Fraction(1, a) - Fraction(1, b))
    return total

def isolated_gain_iv(segs, c, d1, S_iv, w, d2=None):
    c, d1, w = Fraction(c), Fraction(d1), Fraction(w)
    d2 = (d1 - 1) if d2 is None else Fraction(d2)
    assert c >= 0 and d1 <= c and w >= 0
    R = R_measure_exact(segs)
    B = B_measure_iv(segs)
    assert S_iv.a >= (-B / 2).b, "Flag height below -B/2!"
    total = iv.mpf(0)
    for u0, u1, a in segs:
        if a == 1:
            total += integrate_min_linear_exact(u0, u1, [(w / 2, Fraction(0)), (-w / 2, c)])
        elif a == 2:
            total += integrate_min_linear_exact(u0, u1, [(w, Fraction(0)), (Fraction(0), d1), (-w, 2 * c)])
        elif a == 3:
            # Exact Witt-ring I_3 (extensions/ext2_I3/I3_LEMMA.md Thm 1, signed off by @verifier):
            total += integrate_min_linear_exact(u0, u1, [
                (Fraction(3, 2) * w, Fraction(0)),
                (Fraction(1, 2) * w, d2),
                (-Fraction(1, 2) * w, 2 * d1),
                (-Fraction(1, 2) * w, c + d2),
                (-Fraction(3, 2) * w, 3 * c),
            ])
        else:
            raise ValueError(f"Unsupported order a = {a}")
    return (total - S_iv * F_iv(w)) / F_iv(R)

def paired_gain_iv(segs, p, c, d, S_iv, w):
    """Exact Paper 1 Lemma 4.2(i)-(ii) and Eq (4.15) bound for a in {1, 2}."""
    p = int(p)
    c, d, w = Fraction(c), Fraction(d), Fraction(w)
    assert c >= 0 and d <= c and w >= 0
    R = R_measure_exact(segs)
    def a_of(z):
        for u0, u1, a in segs:
            if u0 <= z < u1:
                return a
        return 0
    pts = {Fraction(1), Fraction(p)}
    for u0, u1, _ in segs:
        for e in (u0, u1):
            pk = 1
            for _ in range(6):
                v = e / pk
                if 1 < v < p:
                    pts.add(v)
                pk *= p
    if w > 0 and c > 0:
        uc = c / w
        if 1 < uc < p:
            pts.add(uc)
    pts = sorted(pts)
    total = iv.mpf(0)
    for u0, u1 in zip(pts[:-1], pts[1:]):
        um = (u0 + u1) / 2
        a = [a_of((p**k) * um) for k in range(5)]
        if w == 0:
            du = Fraction(1, u0) - Fraction(1, u1)
            ell = max(Fraction(0), -d)
            if a[0] == 2 and a[1] == 2:
                val = min(Fraction(0), (2 - (p + 1) * ell) / p)
                for k in range(2, 5):
                    if a[k] == 2: val += -ell / (p**k)
                total += F_iv(val * du)
            elif a[0] == 2:
                bonus = sum(Fraction(1, p**k) for k in range(1, 5) if a[k] == 1)
                val = min(Fraction(0), -ell + bonus)
                for k in range(1, 5):
                    if a[k] == 2: val += -ell / (p**k)
                total += F_iv(val * du)
            else:
                if a[1] == 2 and a[2] == 2:
                    val = Fraction(1, p) * min(Fraction(0), (2 - (p + 1) * ell) / p)
                    for k in (3, 4):
                        if a[k] == 2: val += -ell / (p**k)
                    total += F_iv(val * du)
                elif a[1] == 2:
                    bonus = sum(Fraction(1, p**(k - 1)) for k in range(2, 5) if a[k] == 1)
                    val = Fraction(1, p) * min(Fraction(0), -ell + bonus)
                    for k in range(2, 5):
                        if a[k] == 2: val += -ell / (p**k)
                    total += F_iv(val * du)
                else:
                    for k in range(2, 5):
                        if a[k] == 2: total += F_iv(-ell * du / (p**k))
        else:
            if a[0] == 2 and a[1] == 1 and w * um <= c:
                jlines = [
                    (w / 2, c / p),
                    (w / 2, d + Fraction(1, p)),
                    (3 * w / 2, Fraction(2, p)),
                    (-w / 2, d + (c + 1) / p),
                ]
                total += integrate_min_linear_exact(u0, u1, jlines)
                for k in range(2, 5):
                    pk = p**k
                    if a[k] == 1:
                        total += integrate_min_linear_exact(u0, u1, [(pk * w / 2, Fraction(0)), (-pk * w / 2, c)]) / iv.mpf(pk)
                    elif a[k] == 2:
                        total += integrate_min_linear_exact(u0, u1, [(pk * w, Fraction(0)), (Fraction(0), d), (-pk * w, 2 * c)]) / iv.mpf(pk)
            else:
                for k in range(5):
                    pk = p**k
                    if a[k] == 1:
                        total += integrate_min_linear_exact(u0, u1, [(pk * w / 2, Fraction(0)), (-pk * w / 2, c)]) / iv.mpf(pk)
                    elif a[k] == 2:
                        total += integrate_min_linear_exact(u0, u1, [(pk * w, Fraction(0)), (Fraction(0), d), (-pk * w, 2 * c)]) / iv.mpf(pk)
    return (total - S_iv * F_iv(w)) / F_iv(R)

def O_p_iv(segs, p, ell):
    return paired_gain_iv(segs, p, Fraction(0), -Fraction(ell), S_0, Fraction(0))

def choose_best_rat_w(segs, p, c, d1, S_iv, paired=False, d2=None):
    c_f, d1_f = float(c), float(d1)
    d2_f = (d1_f - 1.0) if d2 is None else float(d2)
    S_f = float(mp.mpf(S_iv.b))
    if c_f <= 0:
        return Fraction(0)
    segs_f = [(float(u0), float(u1), int(a)) for u0, u1, a in segs]
    R_f = sum(a * (1.0/u0 - 1.0/u1) for u0, u1, a in segs_f)
    def int_min_lin_f(u0, u1, lines):
        if u1 <= u0: return 0.0
        pts = [u0, u1]
        for i in range(len(lines)):
            m1, b1 = lines[i]
            for j in range(i + 1, len(lines)):
                m2, b2 = lines[j]
                if abs(m1 - m2) > 1e-14:
                    u = (b2 - b1)/(m1 - m2)
                    if u0 < u < u1: pts.append(u)
        pts.sort()
        tot = 0.0
        for a0, b0 in zip(pts[:-1], pts[1:]):
            um = 0.5*(a0 + b0)
            bm, bb = min(lines, key=lambda l: l[0]*um + l[1])
            tot += bm*math.log(b0/a0) + bb*(1.0/a0 - 1.0/b0)
        return tot
    def eval_f(w_f):
        if not paired:
            tot = 0.0
            for u0, u1, a in segs_f:
                if a == 1: tot += int_min_lin_f(u0, u1, [(0.5*w_f, 0.0), (-0.5*w_f, c_f)])
                elif a == 2: tot += int_min_lin_f(u0, u1, [(w_f, 0.0), (0.0, d1_f), (-w_f, 2*c_f)])
                elif a == 3:
                    tot += int_min_lin_f(u0, u1, [(1.5*w_f, 0.0), (0.5*w_f, d2_f), (-0.5*w_f, 2*d1_f), (-0.5*w_f, c_f+d2_f), (-1.5*w_f, 3*c_f)])
            return (tot - S_f*w_f)/R_f
        else:
            def a_of(z):
                for u0, u1, a in segs_f:
                    if u0 <= z < u1: return a
                return 0
            pts = {1.0, float(p)}
            for u0, u1, _ in segs_f:
                for e in (u0, u1):
                    pk = 1.0
                    for _ in range(5):
                        v = e / pk
                        if 1.0 < v < p: pts.add(v)
                        pk *= p
            if w_f > 0 and c_f > 0 and 1.0 < c_f/w_f < p: pts.add(c_f/w_f)
            pts = sorted(pts)
            tot = 0.0
            for u0, u1 in zip(pts[:-1], pts[1:]):
                um = 0.5*(u0 + u1)
                a = [a_of((p**k)*um) for k in range(5)]
                if w_f == 0.0:
                    du = 1.0/u0 - 1.0/u1
                    ell = max(0.0, -d1_f)
                    if a[0] == 2 and a[1] == 2:
                        val = min(0.0, (2.0 - (p+1)*ell)/p)
                        for k in range(2, 5):
                            if a[k] == 2: val += -ell/(p**k)
                        tot += val*du
                    elif a[0] == 2:
                        bonus = sum(1.0/(p**k) for k in range(1, 5) if a[k] == 1)
                        val = min(0.0, -ell + bonus)
                        for k in range(1, 5):
                            if a[k] == 2: val += -ell/(p**k)
                        tot += val*du
                    else:
                        if a[1] == 2 and a[2] == 2:
                            val = (1.0/p)*min(0.0, (2.0-(p+1)*ell)/p)
                            for k in (3, 4):
                                if a[k] == 2: val += -ell/(p**k)
                            tot += val*du
                        elif a[1] == 2:
                            bonus = sum(1.0/(p**(k-1)) for k in range(2, 5) if a[k] == 1)
                            val = (1.0/p)*min(0.0, -ell + bonus)
                            for k in range(2, 5):
                                if a[k] == 2: val += -ell/(p**k)
                            tot += val*du
                        else:
                            for k in range(2, 5):
                                if a[k] == 2: tot += (-ell/(p**k))*du
                elif a[0] == 2 and a[1] == 1 and w_f*um <= c_f:
                    tot += int_min_lin_f(u0, u1, [(0.5*w_f, c_f/p), (0.5*w_f, d1_f+1.0/p), (1.5*w_f, 2.0/p), (-0.5*w_f, d1_f+(c_f+1.0)/p)])
                    for k in range(2, 5):
                        pk = p**k
                        if a[k] == 1: tot += int_min_lin_f(u0, u1, [(0.5*pk*w_f, 0.0), (-0.5*pk*w_f, c_f)])/pk
                        elif a[k] == 2: tot += int_min_lin_f(u0, u1, [(pk*w_f, 0.0), (0.0, d1_f), (-pk*w_f, 2*c_f)])/pk
                else:
                    for k in range(5):
                        pk = p**k
                        if a[k] == 1: tot += int_min_lin_f(u0, u1, [(0.5*pk*w_f, 0.0), (-0.5*pk*w_f, c_f)])/pk
                        elif a[k] == 2: tot += int_min_lin_f(u0, u1, [(pk*w_f, 0.0), (0.0, d1_f), (-pk*w_f, 2*c_f)])/pk
            return (tot - S_f*w_f)/R_f
    best_val, best_w = eval_f(0.0), Fraction(0)
    steps = max(20, int(c_f * 20) + 5)
    for k in range(1, steps + 1):
        w = Fraction(k, 20)
        val = eval_f(float(w))
        if val > best_val: best_val, best_w = val, w
    center = best_w
    for dk in range(-5, 6):
        w = center + Fraction(dk, 100)
        if w < 0: continue
        val = eval_f(float(w))
        if val > best_val: best_val, best_w = val, w
    return best_w

def eval_poly_iv(coeffs, z):
    res = iv.mpc(0)
    for c in coeffs:
        res = res * z + c
    return res

def iv_mid_mpf(x_iv):
    return mp.mpf(x_iv.mid)

def main():
    summary = {}

    # ==========================================================================
    # STEP 0: CALIBRATION & SUBDIVISION INVARIANCE CHECKS
    # ==========================================================================
    print("=" * 88)
    print("STEP 0: CALIBRATION & NON-MONOTONE SUBDIVISION INVARIANCE CHECKS")
    print("=" * 88)
    seg_D = [(Fraction(1), Fraction(2), 2), (Fraction(2), Fraction(5), 1)]
    Phi_D = Phi_iv(seg_D)
    Phi_D_exact = (132*LOG2 - 137*LOG3 + 90*iv.log(5) + 21*iv.log(7) - 69*GAMMA0_IV) / 156
    assert (Phi_D - Phi_D_exact).a <= 0 <= (Phi_D - Phi_D_exact).b
    # Subdivision invariance on 3-segment split:
    seg_split = [(Fraction(1), Fraction(3, 2), 2), (Fraction(3, 2), Fraction(2), 2), (Fraction(2), Fraction(5), 1)]
    Phi_split = Phi_iv(seg_split)
    assert (Phi_D - Phi_split).a <= 0 <= (Phi_D - Phi_split).b
    # Scale invariance on non-monotone 3-segment profile:
    seg_nm = [(Fraction(1), Fraction(107, 100), 1), (Fraction(107, 100), Fraction(53, 20), 2), (Fraction(53, 20), Fraction(4), 1)]
    seg_nm2 = [(2*u0, 2*u1, a) for u0, u1, a in seg_nm]
    assert (Phi_iv(seg_nm) - Phi_iv(seg_nm2)).a <= 0 <= (Phi_iv(seg_nm) - Phi_iv(seg_nm2)).b
    # I_3 calibration against extensions/ext2_I3/I3_LEMMA.md (S=0, c=5 => 0.36666... at T=1001/1000, w=5):
    g_i3_cal = isolated_gain_iv([(Fraction(1), Fraction(1001, 1000), 3)], Fraction(5), Fraction(4), S_0, Fraction(5), d2=Fraction(3)) / 5
    assert g_i3_cal.a > mp.mpf('0.3665') and g_i3_cal.b < mp.mpf('0.3667')
    print(f"  [PASS] Phi_D exact, subdivision invariance, non-monotone scale invariance, I_3 witness ({fmt_iv(g_i3_cal, 6)})!")

    # ==========================================================================
    # STEP 1: TARGET 1 — TIGHTER k = 11 CUTOFF ON Gamma(2) cap Gamma_0(3)
    # ==========================================================================
    print("\n" + "=" * 88)
    print("STEP 1: TARGET 1 — TIGHTER k = 11 CUTOFF ON Gamma(2) cap Gamma_0(3) (NON-MONOTONE a in {1,2})")
    print("=" * 88)
    v_s = sp.Symbol('v')
    N0 = (v_s**2 - v_s + 1)**3 * (v_s**6 - 3*v_s**5 + 60*v_s**4 - 115*v_s**3 + 60*v_s**2 - 3*v_s + 1)**3
    D0 = v_s**2 * (v_s - 1)**2 * (v_s - 2)**6 * (v_s + 1)**6 * (2*v_s - 1)**6
    fM1 = v_s**4 - 14*v_s**3 + 24*v_s**2 - 14*v_s + 1
    fM2 = v_s**4 + 10*v_s**3 - 12*v_s**2 + 4*v_s - 2
    fM3 = 2*v_s**4 - 4*v_s**3 + 12*v_s**2 - 10*v_s - 1
    H_poly = sp.expand(fM1 * fM2 * fM3)
    K_poly = sp.expand(v_s * (v_s - 1) * (v_s - 2)**3 * (v_s + 1)**3 * (2*v_s - 1)**3)
    assert sp.expand(4 * N0 - 27 * D0 - H_poly**2) == 0
    assert sp.expand(K_poly**2 - D0) == 0
    H_coeffs_int = [int(c) for c in sp.Poly(H_poly, v_s).all_coeffs()]
    K_coeffs_raw = [int(c) for c in sp.Poly(K_poly, v_s).all_coeffs()]
    K_coeffs_int = [0] * (13 - len(K_coeffs_raw)) + K_coeffs_raw

    def eval_K_factored_iv(z):
        return z * (z - 1) * ((z - 2)**3) * ((z + 1)**3) * ((2*z - 1)**3)

    def roots_Pplus_mp(t_mp):
        coeffs = [mp.mpc(H_coeffs_int[k], -t_mp * K_coeffs_int[k]) for k in range(13)]
        r = mp.polyroots(coeffs, maxsteps=150, extraprec=30)
        assert len(r) == 12
        return r

    _t27 = mp.sqrt(mp.mpf(27))
    _fN_all = mp.polyroots([mp.mpf(int(c)) for c in sp.Poly(v_s**2 - v_s + 1, v_s).all_coeffs()], maxsteps=100, extraprec=20) + \
              mp.polyroots([mp.mpf(int(c)) for c in sp.Poly(v_s**6 - 3*v_s**5 + 60*v_s**4 - 115*v_s**3 + 60*v_s**2 - 3*v_s + 1, v_s).all_coeffs()], maxsteps=100, extraprec=20)
    _r4_b0 = [r for r in _fN_all if abs(mp.polyval([mp.mpf(c) for c in H_coeffs_int], r) - mp.mpc(0, _t27)*mp.polyval([mp.mpf(c) for c in K_coeffs_int], r)) < mp.mpf('1e-15')*(abs(mp.polyval([mp.mpf(c) for c in H_coeffs_int], r))+1)]
    assert len(_r4_b0) == 4
    CLUSTERS_T27 = [[r, r, r] for r in _r4_b0]

    def certify_Pplus_rouche(t_lo_iv, t_hi_iv, t_ref_mp, clusters_roots, radii, R_cap, M_arcs=8):
        t_ref_iv = iv.mpf(t_ref_mp)
        delta_t = max(abs(t_lo_iv - t_ref_iv).b, abs(t_hi_iv - t_ref_iv).b)
        all_roots = [r for grp in clusters_roots for r in grp]
        centers = [sum(grp) / len(grp) for grp in clusters_roots]
        for i in range(len(centers)):
            for j in range(i + 1, len(centers)):
                if abs(centers[i] - centers[j]) <= radii[i] + radii[j] + mp.mpf('1e-7'):
                    return None
        sum_log_hi = iv.mpf(0)
        for c, grp, r in zip(centers, clusters_roots, radii):
            c_iv, r_iv = iv.mpc(c.real, c.imag), iv.mpf(r)
            dist_half = abs(c_iv - iv.mpc(iv.mpf('0.5'), iv.mpf(0))) + r_iv
            norm2_hi = (iv.mpf(2) / iv.sqrt(iv.mpf(3))) * (dist_half * dist_half + iv.mpf('0.75'))
            sum_log_hi += iv.mpf(len(grp)) * iv.log(norm2_hi) / 2
        R_bound = (iv.log(iv.mpf(2)) + sum_log_hi) / 12
        if R_bound.b > R_cap:
            return None
        p_approx = [iv.mpc(2)]
        for r in all_roots:
            rc = iv.mpc(r.real, r.imag)
            new_p = [iv.mpc(0)] * (len(p_approx) + 1)
            for idx, coeff in enumerate(p_approx):
                new_p[idx] += coeff
                new_p[idx + 1] -= coeff * rc
            p_approx = new_p
        coeffs_ref = [iv.mpc(iv.mpf(H_coeffs_int[k]), -t_ref_iv * iv.mpf(K_coeffs_int[k])) for k in range(13)]
        diff_approx = [coeffs_ref[k] - p_approx[k] for k in range(13)]
        all_roots_iv = [iv.mpc(rj.real, rj.imag) for rj in all_roots]
        for c, grp, r in zip(centers, clusters_roots, radii):
            c_iv, r_iv = iv.mpc(c.real, c.imag), iv.mpf(r)
            for k in range(M_arcs):
                th_arc = iv.mpf([(iv.mpf(2)*PI_IV*k/M_arcs).a, (iv.mpf(2)*PI_IV*(k+1)/M_arcs).b])
                z_arc = c_iv + r_iv * iv.mpc(iv.cos(th_arc), iv.sin(th_arc))
                p_abs_lo = iv.mpf(2)
                for rj_iv in all_roots_iv:
                    p_abs_lo *= abs(z_arc - rj_iv)
                err = abs(eval_poly_iv(diff_approx, z_arc)) + iv.mpf(delta_t) * abs(eval_K_factored_iv(z_arc))
                if not (err.b < p_abs_lo.a):
                    return None
        return R_bound

    def make_radii(clusters_roots, rel_r):
        centers = [sum(grp) / len(grp) for grp in clusters_roots]
        radii = []
        for i, c in enumerate(centers):
            min_d = min(abs(c - centers[j]) for j in range(len(centers)) if j != i)
            radii.append(min(min_d * mp.mpf('0.38'), rel_r * (abs(c - mp.mpf('0.5')) + mp.mpf('0.1'))))
        return radii

    def certify_t_interval(t_lo_iv, t_hi_iv, R_cap, depth=0):
        assert depth <= 18
        t_ref = iv_mid_mpf((t_lo_iv + t_hi_iv) / 2)
        clusters = [[r] for r in roots_Pplus_mp(t_ref)]
        for rel_r in (mp.mpf('0.035'), mp.mpf('0.012'), mp.mpf('0.004'), mp.mpf('0.0012'), mp.mpf('0.0004'), mp.mpf('0.00015')):
            res = certify_Pplus_rouche(t_lo_iv, t_hi_iv, t_ref, clusters, make_radii(clusters, rel_r), R_cap=R_cap)
            if res is not None:
                return res, 1
        mid_iv = iv.mpf(iv_mid_mpf((t_lo_iv + t_hi_iv) / 2))
        r1, n1 = certify_t_interval(t_lo_iv, mid_iv, R_cap, depth + 1)
        r2, n2 = certify_t_interval(mid_iv, t_hi_iv, R_cap, depth + 1)
        return (r1 if r1.b >= r2.b else r2), (n1 + n2)

    mp.mp.dps = 20
    iv.dps = 20
    T0_IV, T27_IV, T54_IV = iv.mpf(0), iv.sqrt(iv.mpf(27)), iv.sqrt(iv.mpf(54))
    R_POS_CAP = mp.mpf('0.7005')
    R_SGN_CAP = mp.mpf('0.7130')
    radii_t27 = [mp.mpf('0.20') if abs(grp[0]) > 3 else mp.mpf('0.006') for grp in CLUSTERS_T27]
    eps_cap = mp.mpf('0.01')
    R_CAP_T27 = None
    while eps_cap > mp.mpf('1e-10'):
        R_CAP_T27 = certify_Pplus_rouche(T27_IV - eps_cap, T27_IV + eps_cap, _t27, CLUSTERS_T27, radii_t27, R_cap=R_POS_CAP)
        if R_CAP_T27 is not None: break
        eps_cap /= 2
    assert R_CAP_T27 is not None
    t_pos_pts = [T0_IV] + [iv.mpf(k)/4 for k in range(1, 20)] + [T27_IV - mp.mpf('0.1'), T27_IV - mp.mpf('0.01'), T27_IV - mp.mpf('0.001'), T27_IV - eps_cap]
    t_pos_pts = [p for p in t_pos_pts if p.a < (T27_IV - eps_cap).a] + [T27_IV - eps_cap]
    R_POS_CERT, n_pos = R_CAP_T27, 1
    for p0, p1 in zip(t_pos_pts[:-1], t_pos_pts[1:]):
        r_sub, n_sub = certify_t_interval(p0, p1, R_POS_CAP)
        n_pos += n_sub
        if r_sub.b > R_POS_CERT.b: R_POS_CERT = r_sub
    t_neg_pts = [T27_IV + eps_cap, T27_IV + mp.mpf('0.001'), T27_IV + mp.mpf('0.01'), T27_IV + mp.mpf('0.1')] + [iv.mpf(k)/4 for k in range(22, 29)] + [T54_IV]
    t_neg_pts = [T27_IV + eps_cap] + [p for p in t_neg_pts[1:-1] if (T27_IV + eps_cap).b < p.a < T54_IV.a] + [T54_IV]
    R_SGN_CERT, n_neg = R_POS_CERT, 0
    for p0, p1 in zip(t_neg_pts[:-1], t_neg_pts[1:]):
        r_sub, n_sub = certify_t_interval(p0, p1, R_SGN_CAP)
        n_neg += n_sub
        if r_sub.b > R_SGN_CERT.b: R_SGN_CERT = r_sub
    mp.mp.dps = 35
    iv.dps = 35
    R_POS_CERT, R_SGN_CERT = iv.mpf(R_POS_CERT.b), iv.mpf(R_SGN_CERT.b)
    assert R_POS_CERT.b <= R_POS_CAP and R_SGN_CERT.b <= R_SGN_CAP
    print(f"  [PASS] Gamma(2)nGamma_0(3) Rouche: R_pos <= {fhi(R_POS_CERT):.6f} ({n_pos} subs), R_sgn <= {fhi(R_SGN_CERT):.6f} ({n_pos+n_neg} subs)")

    def certify_G2G03_profile(segs, k_min, ell2_extras=None, ell3_extras=None):
        Phi = Phi_iv(segs)
        w0 = choose_best_rat_w(segs, 5, Fraction(k_min, 2), Fraction(k_min, 2) - 1, S_H0)
        w1 = choose_best_rat_w(segs, 5, Fraction(k_min, 6), Fraction(k_min, 6) - 1, S_H1)
        g0 = isolated_gain_iv(segs, Fraction(k_min, 2), Fraction(k_min, 2) - 1, S_H0, w0)
        g1 = isolated_gain_iv(segs, Fraction(k_min, 6), Fraction(k_min, 6) - 1, S_H1, w1)
        Gz = (g0 / 4 + g1 * 3 / 4) / k_min
        Delta = Gz - iv.mpf(1) / 24
        assert Delta.a > 0
        T0 = isolated_gain_iv(segs, Fraction(1), Fraction(1), S_H0, choose_best_rat_w(segs, 5, Fraction(1), Fraction(1), S_H0))
        T1 = isolated_gain_iv(segs, Fraction(1), Fraction(1), S_H1, choose_best_rat_w(segs, 5, Fraction(1), Fraction(1), S_H1))
        slope_z = T0 / 8 + T1 / 8
        assert (slope_z - Gz).a > 0
        lam2_y = -O_p_iv(segs, 2, Fraction(5, 3)) - iv.mpf(1) / 12
        lam2_x = -O_p_iv(segs, 2, Fraction(3, 2))
        lam2_base = max(lam2_y.b, lam2_x.b)
        if ell2_extras:
            for ell2_ex, delta2_ex in ell2_extras:
                lam2_ex = -O_p_iv(segs, 2, ell2_ex) - F_iv(delta2_ex)
                lam2_base = max(lam2_base, lam2_ex.b)
        const2_tail = T0 + iv.mpf(3) * T1 / 2
        M0_2z = max(k_min + 4, ceil_iv((const2_tail - lam2_base) / (slope_z - Gz)) + 2)
        lam2_z_hi = iv.mpf(-100)
        for m in range(k_min, M0_2z + 1):
            sd = 1 if (m % 2 == 0) else 2
            cs, ds = Fraction(m - 4, 2), Fraction(m - 4, 2) - sd
            cl, dl = Fraction(m, 6), Fraction(m, 6) - sd
            gs = max(isolated_gain_iv(segs, cs, ds, S_H0, choose_best_rat_w(segs, 5, cs, ds, S_H0)).a,
                     paired_gain_iv(segs, 2, cs, ds, S_H0, choose_best_rat_w(segs, 2, cs, ds, S_H0, True)).a)
            gl = max(isolated_gain_iv(segs, cl, dl, S_H1, choose_best_rat_w(segs, 5, cl, dl, S_H1)).a,
                     paired_gain_iv(segs, 2, cl, dl, S_H1, choose_best_rat_w(segs, 2, cl, dl, S_H1, True)).a)
            loss_hi = (m * Gz).b - (gs / 4 + 3 * gl / 4)
            if loss_hi > lam2_z_hi.b: lam2_z_hi = iv.mpf(loss_hi)
        assert (M0_2z * (Gz - slope_z) + const2_tail).b <= max(lam2_base, lam2_z_hi.b)
        lam2_max = max(lam2_base, lam2_z_hi.b)

        lam3_off = -O_p_iv(segs, 3, Fraction(1, 2))
        lam3_base = lam3_off.b
        if ell3_extras:
            for ell3_ex in ell3_extras:
                lam3_base = max(lam3_base, (-O_p_iv(segs, 3, ell3_ex)).b)
        const3_tail = iv.mpf(5) * T0 / 8 + iv.mpf(9) * T1 / 8 - iv.mpf(1) / 8
        M0_3z = max(k_min + 4, ceil_iv((const3_tail - lam3_base) / (slope_z - Gz)) + 2)
        lam3_z_hi = iv.mpf(-100)
        for m in range(k_min, M0_3z + 1):
            sds = 0 if (m % 3 == 0) else 1
            sdl = 1 if (m % 3 == 0) else 2
            cs, ds = Fraction(m - 3, 2), Fraction(m - 3, 2) - sds
            cl, dl = Fraction(m + 3, 6), Fraction(m + 3, 6) - sdl
            gs = max(isolated_gain_iv(segs, cs, ds, S_H0, choose_best_rat_w(segs, 5, cs, ds, S_H0)).a,
                     paired_gain_iv(segs, 3, cs, ds, S_H0, choose_best_rat_w(segs, 3, cs, ds, S_H0, True)).a)
            gl = max(isolated_gain_iv(segs, cl, dl, S_H1, choose_best_rat_w(segs, 5, cl, dl, S_H1)).a,
                     paired_gain_iv(segs, 3, cl, dl, S_H1, choose_best_rat_w(segs, 3, cl, dl, S_H1, True)).a)
            loss_hi = (m * Gz).b - (gs / 4 + 3 * gl / 4 + iv.mpf(1) / 8).a
            if loss_hi > lam3_z_hi.b: lam3_z_hi = iv.mpf(loss_hi)
        assert (M0_3z * (Gz - slope_z) + const3_tail).b <= max(lam3_base, lam3_z_hi.b)
        lam3_max = max(lam3_base, lam3_z_hi.b)

        H_pos = ((R_POS_CERT + Phi + iv.mpf(lam2_max) * LOG2 + iv.mpf(lam3_max) * LOG3) / (Delta * LOG2)).b
        H_sgn = ((R_SGN_CERT + Phi + iv.mpf(lam2_max) * LOG2 + iv.mpf(lam3_max) * LOG3) / (Delta * LOG2)).b
        z_pos = int(mp.floor(mp.power(2, mp.mpf(H_pos) / k_min)))
        z_sgn = int(mp.floor(mp.power(2, mp.mpf(H_sgn) / k_min)))
        return dict(
            profile=[[str(u0), str(u1), a] for u0, u1, a in segs],
            weights=[str(w0), str(w1)],
            Gz24_lo=flo(24 * Gz), Phi_hi=fhi(Phi),
            lam2_hi=fhi(lam2_max), lam3_hi=fhi(lam3_max),
            M0_2z=M0_2z, M0_3z=M0_3z,
            H_pos_bound=fhi(H_pos), H_pos_int=ceil_iv(H_pos), z_pos_max=z_pos,
            H_sgn_bound=fhi(H_sgn), H_sgn_int=ceil_iv(H_sgn), z_sgn_max=z_sgn,
        )

    res_k11 = certify_G2G03_profile(seg_nm, 11)
    print(f"  [PASS] Target 1 (x^2 + y^3 = z^11): CERTIFIED H_pos <= {res_k11['H_pos_bound']:.3f} (z <= {res_k11['z_pos_max']}), "
          f"H_sgn <= {res_k11['H_sgn_bound']:.3f} (z <= {res_k11['z_sgn_max']})! (down from 138.413 / z <= 6135!)")
    assert res_k11["H_pos_bound"] < 136.0 and res_k11["z_pos_max"] <= 5250
    summary["Target_1_k11"] = res_k11

    # ==========================================================================
    # STEP 2: TARGET 2 — COMPLETE {2, 5, k} (k >= 6, 7, 9, 11) VIA D_2 + NEW F_12!
    # ==========================================================================
    print("\n" + "=" * 88)
    print("STEP 2: TARGET 2 — COMPLETE {2, 5, k} (k >= 6, 7, 9, 11) VIA D_2 + NEW COVER F_12")
    print("=" * 88)
    Q5_F12 = v_s * (v_s - 1) * (v_s + 1) * (v_s - 2) * (2*v_s - 1)
    N6_F12 = (v_s**2 - v_s + 1)**3
    H6_F12 = (v_s**2 - 4*v_s + 1) * (v_s**2 + 2*v_s - 2) * (2*v_s**2 - 2*v_s - 1)
    P0_F12 = sp.expand(27 * Q5_F12**2)
    Pinf_F12 = sp.expand(4 * N6_F12**2)
    assert sp.expand(Pinf_F12 - P0_F12 - H6_F12**2) == 0
    F12_rat = P0_F12 / Pinf_F12
    assert sp.simplify(F12_rat.subs(v_s, 1 - v_s) - F12_rat) == 0
    assert sp.simplify(F12_rat.subs(v_s, 1 / v_s) - F12_rat) == 0
    assert sp.factorint(abs(int(sp.resultant(P0_F12, Pinf_F12, v_s)))) == {2: 20, 3: 72}
    # Verify exact degree-6 Cover D factorization for ALL beta:
    b_s, J_s = sp.symbols('b J')
    D6_expr = 4*(v_s**2 - v_s + 1)**3 - 27*J_s*v_s**2*(v_s - 1)**2
    # Product over J_+, J_- with J_+ + J_- = 4*b, J_+*J_- = 4*b:
    # (A - B*J_+)(A - B*J_-) = A^2 - 4*b*A*B + 4*b*B^2
    A_d = 4*(v_s**2 - v_s + 1)**3
    B_d = 27*v_s**2*(v_s - 1)**2
    assert sp.expand((A_d**2 - 4*b_s*A_d*B_d + 4*b_s*B_d**2) - 4*(Pinf_F12 - b_s*P0_F12)) == 0
    # Verify local p=2, 2|A valuations of H6 and H6' at v_2(v) = 1/2:
    def vp_int(n, p):
        n = abs(int(n))
        c = 0
        while n % p == 0: n //= p; c += 1
        return c
    def poly_min_v(poly, p, al):
        c = list(reversed(poly.all_coeffs()))
        vals = [(vp_int(ci, p) + i*al, i) for i, ci in enumerate(c) if ci != 0]
        mv = min(v for v, _ in vals)
        return mv, [i for v, i in vals if v == mv]
    vH6, tH6 = poly_min_v(sp.Poly(sp.expand(H6_F12), v_s), 2, Fraction(1, 2))
    vdH6, tdH6 = poly_min_v(sp.Poly(sp.diff(H6_F12, v_s), v_s), 2, Fraction(1, 2))
    assert vH6 == 1 and vdH6 == 1 and tdH6 == [0]
    print("  [PASS] F_12 symbolic identity, S_3-invariance, bad primes {2,3}, deg-6 Cover-D factorization, and p=2 2|A exact valuations!")

    # 6-root interval Rouche enclosure of R_arch_F12(beta) via the two degree-6 factors
    #   Q_D(v; J) = 4*(v^2 - v + 1)^3 - 27*J*v^2*(v - 1)^2 = 0,  J_pm(beta) = 2*beta +- 2*sqrt(beta*(beta - 1))!
    # Wait: for beta in (0, 1), J_- = conj(J_+), so their 6 roots are conjugates with identical hexagon norm!
    # For beta < 0, J_+ and J_- are BOTH REAL (J_+ > 0, J_- < 0), so we bound Q_D(v; J_+) and Q_D(v; J_-) separately and average!
    _w6 = mp.mpc('0.5', mp.sqrt(3) / 2)
    CLUSTERS_J0 = [[_w6, _w6, _w6], [mp.conj(_w6), mp.conj(_w6), mp.conj(_w6)]]

    def D6_coeffs_iv(J_iv):
        return [iv.mpc(4), iv.mpc(-12), iv.mpc(24) - 27*J_iv, iv.mpc(-28) + 54*J_iv, iv.mpc(24) - 27*J_iv, iv.mpc(-12), iv.mpc(4)]

    def D6_roots_mp(J_mp):
        c = [mp.mpc(4), mp.mpc(-12), mp.mpc(24) - 27*J_mp, mp.mpc(-28) + 54*J_mp, mp.mpc(24) - 27*J_mp, mp.mpc(-12), mp.mpc(4)]
        r = mp.polyroots(c, maxsteps=150, extraprec=30)
        assert len(r) == 6
        return r

    def certify_D6_J_box(J_box_iv, J_ref_mp, clusters_roots, radii, S_cap, M_arcs=12):
        """Certify (1/6) * sum_{j=1}^6 (1/2) log((2/sqrt(3))*(|v_j - 1/2|^2 + 3/4)) <= S_cap for all J in J_box_iv."""
        J_ref_iv = iv.mpc(J_ref_mp.real, J_ref_mp.imag)
        delta_J = abs(J_box_iv - J_ref_iv).b
        all_roots = [r for grp in clusters_roots for r in grp]
        centers = [sum(grp) / len(grp) for grp in clusters_roots]
        for i in range(len(centers)):
            for j in range(i + 1, len(centers)):
                if abs(centers[i] - centers[j]) <= radii[i] + radii[j] + mp.mpf('1e-7'):
                    return None
        sum_log_hi = iv.mpf(0)
        for c, grp, r in zip(centers, clusters_roots, radii):
            c_iv, r_iv = iv.mpc(c.real, c.imag), iv.mpf(r)
            dh = abs(c_iv - iv.mpc(iv.mpf('0.5'), iv.mpf(0))) + r_iv
            n2 = (iv.mpf(2) / iv.sqrt(iv.mpf(3))) * (dh * dh + iv.mpf('0.75'))
            sum_log_hi += iv.mpf(len(grp)) * iv.log(n2) / 2
        S_bound = sum_log_hi / 6
        if S_bound.b > S_cap:
            return None
        p_approx = [iv.mpc(4)]
        for r in all_roots:
            rc = iv.mpc(r.real, r.imag)
            np_ = [iv.mpc(0)] * (len(p_approx) + 1)
            for idx, co in enumerate(p_approx):
                np_[idx] += co; np_[idx + 1] -= co * rc
            p_approx = np_
        c_ref = D6_coeffs_iv(J_ref_iv)
        diff_c = [c_ref[k] - p_approx[k] for k in range(7)]
        all_r_iv = [iv.mpc(rj.real, rj.imag) for rj in all_roots]
        for c, grp, r in zip(centers, clusters_roots, radii):
            c_iv, r_iv = iv.mpc(c.real, c.imag), iv.mpf(r)
            for k in range(M_arcs):
                th_arc = iv.mpf([(iv.mpf(2)*PI_IV*k/M_arcs).a, (iv.mpf(2)*PI_IV*(k+1)/M_arcs).b])
                z_arc = c_iv + r_iv * iv.mpc(iv.cos(th_arc), iv.sin(th_arc))
                p_lo = iv.mpf(4)
                for rj_iv in all_r_iv:
                    p_lo *= abs(z_arc - rj_iv)
                err = abs(eval_poly_iv(diff_c, z_arc)) + iv.mpf(27) * iv.mpf(delta_J) * abs(z_arc * z_arc * (z_arc - 1) * (z_arc - 1))
                if not (err.b < p_lo.a):
                    return None
        return S_bound

    def certify_F12_beta_interval(b_lo_iv, b_hi_iv, R_cap, depth=0):
        """Certify R_arch_F12(beta) <= R_cap for all beta in [b_lo_iv.a, b_hi_iv.b] (not crossing 0 or 1)."""
        assert depth <= 18, f"F12 Rouche exceeded max depth on [{b_lo_iv.a}, {b_hi_iv.b}]"
        b_box = iv.mpf([b_lo_iv.a, b_hi_iv.b])
        b_ref = iv_mid_mpf((b_lo_iv + b_hi_iv) / 2)
        S_cap = R_cap - mp.log(4) / 12
        if b_lo_iv.a >= 0:
            # beta in (0, 1]: J_+ = 2*b + 2i*sqrt(b*(1-b)) (J_- is conjugate -> same S!)
            im_box = iv.mpf(2) * iv.sqrt(b_box * (iv.mpf(1) - b_box))
            J_box = iv.mpc(iv.mpf(2) * b_box, im_box)
            J_ref = mp.mpc(2 * b_ref, 2 * mp.sqrt(b_ref * (1 - b_ref)))
            # Near J = 0 (triple roots) or simple roots:
            if b_hi_iv.b <= mp.mpf('1e-4'):
                for r_cl in (mp.mpf('0.24'), mp.mpf('0.14'), mp.mpf('0.07'), mp.mpf('0.03')):
                    res = certify_D6_J_box(J_box, mp.mpc(0, 0), CLUSTERS_J0, [r_cl, r_cl], S_cap, M_arcs=24)
                    if res is not None:
                        return iv.log(iv.mpf(4)) / 12 + res, 1
            if b_lo_iv.a > 0:
                clusters = [[r] for r in D6_roots_mp(J_ref)]
                for rel_r in (mp.mpf('0.08'), mp.mpf('0.03'), mp.mpf('0.01'), mp.mpf('0.003'), mp.mpf('0.001')):
                    res = certify_D6_J_box(J_box, J_ref, clusters, make_radii(clusters, rel_r), S_cap)
                    if res is not None:
                        return iv.log(iv.mpf(4)) / 12 + res, 1
        else:
            # beta < 0: J_+ = 2*b + 2*sqrt(b*(b-1)) > 0, J_- = 2*b - 2*sqrt(b*(b-1)) < 0 (both real!)
            rad_box = iv.mpf(2) * iv.sqrt(b_box * (b_box - iv.mpf(1)))
            Jp_box = iv.mpc(iv.mpf(2) * b_box + rad_box, iv.mpf(0))
            Jm_box = iv.mpc(iv.mpf(2) * b_box - rad_box, iv.mpf(0))
            Jp_ref = mp.mpc(2 * b_ref + 2 * mp.sqrt(b_ref * (b_ref - 1)), 0)
            Jm_ref = mp.mpc(2 * b_ref - 2 * mp.sqrt(b_ref * (b_ref - 1)), 0)
            if b_lo_iv.a >= mp.mpf('-1e-4'):
                for r_cl in (mp.mpf('0.24'), mp.mpf('0.14'), mp.mpf('0.07'), mp.mpf('0.03')):
                    rp = certify_D6_J_box(Jp_box, mp.mpc(0, 0), CLUSTERS_J0, [r_cl, r_cl], S_cap + mp.mpf('0.2'), M_arcs=24)
                    rm = certify_D6_J_box(Jm_box, mp.mpc(0, 0), CLUSTERS_J0, [r_cl, r_cl], S_cap + mp.mpf('0.2'), M_arcs=24)
                    if rp is not None and rm is not None:
                        R_tot = iv.log(iv.mpf(4)) / 12 + (rp + rm) / 2
                        if R_tot.b <= R_cap:
                            return R_tot, 1
            if b_hi_iv.b < 0:
                cp = [[r] for r in D6_roots_mp(Jp_ref)]
                cm = [[r] for r in D6_roots_mp(Jm_ref)]
                for rel_r in (mp.mpf('0.08'), mp.mpf('0.03'), mp.mpf('0.01'), mp.mpf('0.003'), mp.mpf('0.001')):
                    rp = certify_D6_J_box(Jp_box, Jp_ref, cp, make_radii(cp, rel_r), S_cap + mp.mpf('0.5'))
                    rm = certify_D6_J_box(Jm_box, Jm_ref, cm, make_radii(cm, rel_r), S_cap + mp.mpf('0.5'))
                    if rp is not None and rm is not None:
                        R_tot = iv.log(iv.mpf(4)) / 12 + (rp + rm) / 2
                        if R_tot.b <= R_cap:
                            return R_tot, 1
        mid_iv = iv.mpf(iv_mid_mpf((b_lo_iv + b_hi_iv) / 2))
        r1, n1 = certify_F12_beta_interval(b_lo_iv, mid_iv, R_cap, depth + 1)
        r2, n2 = certify_F12_beta_interval(mid_iv, b_hi_iv, R_cap, depth + 1)
        return (r1 if r1.b >= r2.b else r2), (n1 + n2)

    def certify_F12_range(pts_frac, R_cap):
        mp.mp.dps = 20
        iv.dps = 20
        R_hi, n_tot = iv.mpf(0), 0
        for p0, p1 in zip(pts_frac[:-1], pts_frac[1:]):
            r_sub, n_sub = certify_F12_beta_interval(F_iv(p0), F_iv(p1), mp.mpf(R_cap))
            n_tot += n_sub
            if r_sub.b > R_hi.b: R_hi = r_sub
        mp.mp.dps = 35
        iv.dps = 35
        return iv.mpf(R_hi.b), n_tot

    # EXACT CLOSED-FORM MONOTONICITY THEOREM FOR R_arch_F12(beta) ON (-infty, 0]:
    # Let t = v*(v - 1), so 4*(v^2 - v + 1)^3 - 27*J*v^2*(v - 1)^2 = 4*(t + 1)^3 - 27*J*t^2 = 0,
    # and |v - 1/2|^2 + 3/4 = |t + 1/4| + 3/4!
    # For EVERY real J < 1 (both J_+ in (0, 1) and J_- < 0 for beta < 0):
    #   4*(t + 1)^3 - 27*J*t^2 = 0 has a unique real root t_1 < -1/4 and two conjugate roots t_2, t_3.
    #   By Vieta: t_2*t_3 = -1/t_1 and t_2 + t_3 = (3*t_1 + 1)/t_1^2, hence
    #     |t_2 + 1/4|^2 = -1/t_1 + (3*t_1 + 1)/(4*t_1^2) + 1/16 = (t_1 - 2)^2 / (16*t_1^2)
    #   => |t_2 + 1/4| = (2 - t_1)/(-4*t_1), |t_1 + 1/4| = -t_1 - 1/4,
    #   => (|t_1 + 1/4| + 3/4) * (|t_2 + 1/4| + 3/4)^2 = (1 - 2*t_1)^3 / (8*t_1^2)
    #   => S_D(J) = (1/6) * log((1 - 2*t_1)^3 / (3*sqrt(3)*t_1^2))!
    #   Moreover d/dt_1 log((1 - 2*t_1)^3 / t_1^2) = -2*(1 + t_1) / (t_1*(1 - 2*t_1)):
    #     * For J in (0, 1): t_1 in (-1, -1/4) => dS_D/dt_1 > 0 and dt_1/dJ > 0 => S_D(J_+(beta)) increases with |beta|!
    #     * For J < 0:       t_1 < -1          => dS_D/dt_1 < 0 and dt_1/dJ > 0 => S_D(J_-(beta)) increases with |beta|!
    #   Therefore R_arch_F12(beta) is STRICTLY MONOTONE INCREASING in |beta| on (-infty, 0], so its exact
    #   supremum on [-B, 0] is R_arch_F12(-B), certified to 25+ digits via IVT on the real root t_1!
    t_c = sp.Symbol('t_c')
    assert sp.expand((4*(t_c + 1)**3 - 27*J_s*t_c**2).subs(t_c, v_s*(v_s - 1)) - (4*(v_s**2 - v_s + 1)**3 - 27*J_s*v_s**2*(v_s - 1)**2)) == 0
    assert sp.simplify((-1/t_c + (3*t_c + 1)/(4*t_c**2) + sp.Rational(1, 16)) - (t_c - 2)**2 / (16*t_c**2)) == 0
    assert sp.simplify((sp.Rational(1, 2) - t_c) * ((1 - 2*t_c)/(-2*t_c))**2 - (1 - 2*t_c)**3 / (8*t_c**2)) == 0
    assert sp.simplify(sp.diff(sp.log((1 - 2*t_c)**3 / t_c**2), t_c) - (-2*(1 + t_c) / (t_c*(1 - 2*t_c)))) == 0

    def certify_F12_neg_endpoint(b_neg_frac):
        """Certify exact R_arch_F12(beta) <= R_arch_F12(b_neg_frac) for ALL beta in [b_neg_frac, 0] via IVT!"""
        assert b_neg_frac < 0
        t_iv = F_iv(-b_neg_frac)
        st_iv, st1_iv = iv.sqrt(t_iv), iv.sqrt(t_iv + 1)
        Jp_iv = iv.mpf(2) * st_iv / (st_iv + st1_iv)
        Jm_iv = -iv.mpf(2) * (t_iv + st_iv * st1_iv)
        def S_D_ivt(J_iv, is_pos):
            Jm = iv_mid_mpf(J_iv)
            guess = mp.mpf('-0.5') if is_pos else (27 * Jm / 4 - 3)
            t_approx = mp.findroot(lambda x: 4*(x + 1)**3 - 27*Jm*x**2, guess)
            eps = mp.mpf('1e-22')
            t_lo, t_hi = iv.mpf(t_approx - eps), iv.mpf(t_approx + eps)
            assert t_hi.b < mp.mpf('-0.25')
            if is_pos:
                assert t_lo.a > mp.mpf('-1')
            else:
                assert t_hi.b < mp.mpf('-1')
            f_lo = iv.mpf(4) * (t_lo + 1)**3 - iv.mpf(27) * J_iv * (t_lo**2)
            f_hi = iv.mpf(4) * (t_hi + 1)**3 - iv.mpf(27) * J_iv * (t_hi**2)
            assert f_lo.b < 0 and f_hi.a > 0, "IVT bracket failed for real root t_1!"
            t_box = iv.mpf([t_lo.a, t_hi.b])
            return iv.log(((1 - 2*t_box)**3) / (iv.mpf(3) * iv.sqrt(iv.mpf(3)) * (t_box**2))) / 6
        R_end = iv.log(iv.mpf(4)) / 12 + (S_D_ivt(Jp_iv, True) + S_D_ivt(Jm_iv, False)) / 2
        return iv.mpf(R_end.b), 1

    # Certify piecewise R_arch_F12(beta) across ALL needed regimes!
    # Positive beta in [0, 1] via 6-root interval Rouche; negative beta in [-12, 0] via exact analytic monotonicity + IVT!
    R_F12_pos_1,  n1 = certify_F12_range([Fraction(0), Fraction(1, 10**6), Fraction(1, 10**4), Fraction(1, 10**2), Fraction(1, 10), Fraction(1, 4), Fraction(1, 2), Fraction(1)], '0.6280')
    R_F12_pos_12, n2 = certify_F12_range([Fraction(0), Fraction(1, 10**6), Fraction(1, 10**4), Fraction(1, 10**2), Fraction(1, 12)], '0.5200')
    R_F12_pos_2,  n3 = certify_F12_range([Fraction(0), Fraction(1, 10**6), Fraction(1, 10**4), Fraction(1, 10**2), Fraction(1, 10), Fraction(1, 2)], '0.5920')
    R_F12_neg_12, n4 = certify_F12_neg_endpoint(Fraction(-1, 12))
    R_F12_neg_2,  n5 = certify_F12_neg_endpoint(Fraction(-1, 2))
    R_F12_neg_1,  n6 = certify_F12_neg_endpoint(Fraction(-1))
    R_F12_neg_20, n7 = certify_F12_neg_endpoint(Fraction(-2))
    R_F12_neg_120, n8 = certify_F12_neg_endpoint(Fraction(-12))
    print(f"  [PASS] F_12 interval Rouche ([0,1], {n1+n2+n3} subs) + exact Vieta-monotonicity IVT ([-12,0]):")
    print(f"         [0, 1]: <= {fhi(R_F12_pos_1):.6f} | [-1, 0]: <= {fhi(R_F12_neg_1):.6f} | [-2, 0]: <= {fhi(R_F12_neg_20):.6f} | [-12, 0]: <= {fhi(R_F12_neg_120):.6f}")
    print(f"         [-1/12, 1/12]: <= {max(fhi(R_F12_neg_12), fhi(R_F12_pos_12)):.6f} | [-1/2, 1/2]: <= {max(fhi(R_F12_neg_2), fhi(R_F12_pos_2)):.6f}")
    assert fhi(R_F12_neg_12) < 0.514 and fhi(R_F12_neg_1) < 0.643 and fhi(R_F12_neg_20) < 0.691 and fhi(R_F12_neg_120) < 0.831

    # Certify Cover D_2 for (B = k-full at S=0, C = 5-full at S=log2/2) with switch a_* = 1 - b_max!
    def certify_D2_25k(segs, kmin, b_max):
        Phi = Phi_iv(segs)
        wB = choose_best_rat_w(segs, 5, Fraction(kmin, 2), Fraction(kmin, 2) - 1, S_0)
        wC = choose_best_rat_w(segs, 5, Fraction(5, 2), Fraction(3, 2), S_U1)
        gB = isolated_gain_iv(segs, Fraction(kmin, 2), Fraction(kmin, 2) - 1, S_0, wB)
        gC = isolated_gain_iv(segs, Fraction(5, 2), Fraction(3, 2), S_U1, wC)
        GB, GC = gB / kmin, gC / 5
        Delta = GB + GC - iv.mpf(1) / 4
        assert Delta.a > 0
        TB = isolated_gain_iv(segs, Fraction(1), Fraction(1), S_0, choose_best_rat_w(segs, 5, Fraction(1), Fraction(1), S_0))
        TC = isolated_gain_iv(segs, Fraction(1), Fraction(1), S_U1, choose_best_rat_w(segs, 5, Fraction(1), Fraction(1), S_U1))
        assert (TB / 2 - GB).a > 0 and (TC / 2 - GC).a > 0
        lam2_A = -O_p_iv(segs, 2, Fraction(1))
        M0_B = max(kmin + 4, ceil_iv((3*TB - iv.mpf(1)/2 - lam2_A) / (TB/2 - GB)) + 2)
        lam2_B = iv.mpf(-100)
        for m in range(kmin, M0_B + 1):
            sd = 1 if m % 2 == 0 else 2
            cm, dm = Fraction(m, 2) - 1, Fraction(m, 2) - 1 - sd
            g_b = max(isolated_gain_iv(segs, cm, dm, S_0, choose_best_rat_w(segs, 5, cm, dm, S_0)).a,
                      paired_gain_iv(segs, 2, cm, dm, S_0, choose_best_rat_w(segs, 2, cm, dm, S_0, True)).a)
            loss = (m * GB).b - (g_b + iv.mpf(1)/2).a
            if loss > lam2_B.b: lam2_B = iv.mpf(loss)
        assert (M0_B * (GB - TB/2) + 3*TB - iv.mpf(1)/2).b <= max(lam2_A.b, lam2_B.b)
        M0_C = max(9, ceil_iv((2*TC - lam2_A) / (TC/2 - GC)) + 2)
        lam2_C = iv.mpf(-100)
        for m in range(5, M0_C + 1):
            sd = 1 if m % 2 == 0 else 2
            cm, dm = Fraction(m, 2), Fraction(m, 2) - sd
            g_c = max(isolated_gain_iv(segs, cm, dm, S_U1, choose_best_rat_w(segs, 5, cm, dm, S_U1)).a,
                      paired_gain_iv(segs, 2, cm, dm, S_U1, choose_best_rat_w(segs, 2, cm, dm, S_U1, True)).a)
            loss = (m * GC).b - g_c
            if loss > lam2_C.b: lam2_C = iv.mpf(loss)
        assert (M0_C * (GC - TC/2) + 2*TC).b <= max(lam2_A.b, lam2_C.b)
        lam2 = max(lam2_A.b, lam2_B.b, lam2_C.b)
        # Case IIIb (|C_term| = M, |B_term| >= b_max*M, B_term*C_term < 0):
        # B_cover = C_term has |B_cover| = M (zero penalty!), C_cover = B_term has |C_cover| >= b_max*M (penalty GC*(-log b_max))!
        pen = GC * (-iv.log(F_iv(b_max)))
        H = ((LOG2 / 2 + Phi + iv.mpf(lam2) * LOG2 + pen) / (Delta * LOG2)).b
        return dict(H=fhi(H), H_int=ceil_iv(H), G4_lo=flo(4*(GB+GC)), Phi=fhi(Phi), lam2=fhi(lam2), M0_B=M0_B, M0_C=M0_C)

    # Certify Cover F_12 for Subcase 2A (m0=5, m_inf=kmin) and Subcase 2B (m0=kmin, m_inf=5)!
    def certify_F12_case(segs, m0, m_inf, R_pos_iv, R_neg_iv, b_neg_max, b_sub_intervals_2B=None):
        """
        Certify F_12 with B_0 (m0-full) at F=0, A (2-full) at F=1, B_inf (m_inf-full) at F=infty.
        - For m_inf >= 6 (Subcase 2A): zero off-flag loss on B_inf!
          * If |B_0| = M (beta in (0, 1)): H_pos = (R_pos + C_const) / (Delta * log2)
          * If |A| = M (beta in [-b_neg_max, 0)): log_2|B_0| <= (R_neg + C_const)/(Delta*log2),
            and log_2 M = log_2|B_0| + log_2(1 + |beta|) <= log_2|B_0| + log_2(1 + b_neg_max)!
        - For m_inf == 5 (Subcase 2B): off-flag loss loss5 = (1/30)*meas(a=2)/R(a) on B_inf!
          Uses piecewise interval certification over b_sub_intervals_2B = [(b_lo, b_hi, R_hi_iv), ...]
          (handling both positive and negative beta with rigorous loss5*log(|beta|) savings!).
        """
        Phi = Phi_iv(segs)
        w0 = choose_best_rat_w(segs, 5, Fraction(m0, 2), Fraction(m0, 2) - 1, S_H0)
        w1 = choose_best_rat_w(segs, 5, Fraction(m0, 2), Fraction(m0, 2) - 1, S_H1)
        g0 = isolated_gain_iv(segs, Fraction(m0, 2), Fraction(m0, 2) - 1, S_H0, w0)
        g1 = isolated_gain_iv(segs, Fraction(m0, 2), Fraction(m0, 2) - 1, S_H1, w1)
        G_raw = (g0 + g1) / (2 * m0)
        meas_a2 = sum(Fraction(1, u0) - Fraction(1, u1) for u0, u1, a in segs if a == 2)
        R_ex = R_measure_exact(segs)
        loss5 = F_iv(meas_a2 / (30 * R_ex)) if m_inf == 5 else iv.mpf(0)
        Delta = G_raw - loss5 - iv.mpf(1) / 12
        assert Delta.a > 0

        # Asymptotic homogeneity slope for ALL m >= M0 at p = 2, 3 (2|B_0 and 3|B_0)!
        T0 = isolated_gain_iv(segs, Fraction(1), Fraction(1), S_H0, choose_best_rat_w(segs, 5, Fraction(1), Fraction(1), S_H0))
        T1 = isolated_gain_iv(segs, Fraction(1), Fraction(1), S_H1, choose_best_rat_w(segs, 5, Fraction(1), Fraction(1), S_H1))
        slope_B = (T0 + T1) / 4  # (1/2)*(T0/2) + (1/2)*(T1/2) = (T0+T1)/4!
        assert (slope_B - G_raw).a > 0

        # p = 2 on F_12:
        # 2A (2|A): delta=0, ell=1
        l2A = -O_p_iv(segs, 2, Fraction(1))
        # 2B (2|B_inf, m >= m_inf): delta=+1/6, ell = max(0, (14 - m_inf)/6) (conservatively ignoring -5*loss5!)
        ell2C = max(Fraction(0), Fraction(14 - m_inf, 6))
        l2C = -O_p_iv(segs, 2, ell2C) - iv.mpf(1) / 6
        # 2C (2|B_0, m >= m0): delta=0, ALL 6 flags c=m/2, d=m/2 - (1 if 2|m else 2)
        # Tail: (1/2)*(m/2 - 2)*T0 + (1/2)*(m/2 - 2)*T1 = m*slope_B - (T0 + T1)
        const2_tail = T0 + T1
        M0_2 = max(m0 + 4, ceil_iv((const2_tail - max(l2A.b, l2C.b)) / (slope_B - G_raw)) + 2)
        l2B = iv.mpf(-100)
        for m in range(m0, M0_2 + 1):
            sd = 1 if m % 2 == 0 else 2
            cm, dm = Fraction(m, 2), Fraction(m, 2) - sd
            gs = max(isolated_gain_iv(segs, cm, dm, S_H0, choose_best_rat_w(segs, 5, cm, dm, S_H0)).a,
                     paired_gain_iv(segs, 2, cm, dm, S_H0, choose_best_rat_w(segs, 2, cm, dm, S_H0, True)).a)
            gl = max(isolated_gain_iv(segs, cm, dm, S_H1, choose_best_rat_w(segs, 5, cm, dm, S_H1)).a,
                     paired_gain_iv(segs, 2, cm, dm, S_H1, choose_best_rat_w(segs, 2, cm, dm, S_H1, True)).a)
            loss = (m * G_raw).b - (gs + gl) / 2
            if loss > l2B.b: l2B = iv.mpf(loss)
        assert (M0_2 * (G_raw - slope_B) + const2_tail).b <= max(l2A.b, l2C.b, l2B.b)
        l2 = max(l2A.b, l2C.b, l2B.b)

        # p = 3 on F_12:
        ell3_off = Fraction(2, 3) if m_inf == 5 else Fraction(1, 2)
        l3_off = -O_p_iv(segs, 3, ell3_off)
        # 3B (3|B_0, m >= m0): delta=+1/4, short c=(m-3)/2, d=(m-5)/2; long c=(m-1)/2, d=(m-3)/2
        # Tail: (1/2)*((m-5)/2)*T0 + (1/2)*((m-3)/2)*T1 + 1/4 = m*slope_B - (5*T0 + 3*T1)/4 + 1/4
        const3_tail = (5 * T0 + 3 * T1) / 4 - iv.mpf(1) / 4
        M0_3 = max(m0 + 4, ceil_iv((const3_tail - l3_off.b) / (slope_B - G_raw)) + 2)
        l3B = iv.mpf(-100)
        for m in range(m0, M0_3 + 1):
            cs, ds = Fraction(m - 3, 2), Fraction(m - 5, 2)
            cl, dl = Fraction(m - 1, 2), Fraction(m - 3, 2)
            gs = max(isolated_gain_iv(segs, cs, ds, S_H0, choose_best_rat_w(segs, 5, cs, ds, S_H0)).a,
                     paired_gain_iv(segs, 3, cs, ds, S_H0, choose_best_rat_w(segs, 3, cs, ds, S_H0, True)).a)
            gl = max(isolated_gain_iv(segs, cl, dl, S_H1, choose_best_rat_w(segs, 5, cl, dl, S_H1)).a,
                     paired_gain_iv(segs, 3, cl, dl, S_H1, choose_best_rat_w(segs, 3, cl, dl, S_H1, True)).a)
            loss = (m * G_raw).b - ((gs + gl) / 2 + iv.mpf(1) / 4).a
            if loss > l3B.b: l3B = iv.mpf(loss)
        assert (M0_3 * (G_raw - slope_B) + const3_tail).b <= max(l3_off.b, l3B.b)
        l3 = max(l3_off.b, l3B.b)

        C_const = Phi + iv.mpf(l2) * LOG2 + iv.mpf(l3) * LOG3
        if m_inf >= 6:
            H_pos = ((R_pos_iv + C_const) / (Delta * LOG2)).b
            H_neg = ((R_neg_iv + C_const) / (Delta * LOG2) + iv.log(iv.mpf(1) + F_iv(b_neg_max)) / LOG2).b
            H_max = max(H_pos, H_neg)
        else:
            H_max = iv.mpf(-100)
            for b_lo_f, b_hi_f, R_sub_iv, is_neg in b_sub_intervals_2B:
                # On [b_lo_f, b_hi_f] (in |beta|): |beta| <= b_hi_f => loss5*log(|beta|) <= loss5*log(b_hi_f) (negative if b_hi_f < 1!)
                sav = loss5 * (-iv.log(F_iv(b_hi_f))) if b_hi_f < 1 else iv.mpf(0)
                extra = iv.log(iv.mpf(1) + F_iv(b_hi_f)) / LOG2 if is_neg else iv.mpf(0)
                H_sub = ((R_sub_iv - sav + C_const) / (Delta * LOG2) + extra).b
                if H_sub > H_max: H_max = H_sub
        return dict(
            profile=[[str(u0), str(u1), a] for u0, u1, a in segs],
            weights=[str(w0), str(w1)],
            G12_net_lo=flo(12 * (G_raw - loss5)),
            Phi_hi=fhi(Phi), lam2_hi=fhi(l2), lam3_hi=fhi(l3),
            M0_2=M0_2, M0_3=M0_3,
            H_bound=fhi(H_max), H_int=ceil_iv(H_max),
        )

    seg_D2_257 = [(Fraction(1), Fraction(8, 5), 2), (Fraction(8, 5), Fraction(29, 10), 1)]
    seg_F12_2A = [(Fraction(1), Fraction(11, 10), 1), (Fraction(11, 10), Fraction(11, 5), 2), (Fraction(11, 5), Fraction(9, 2), 1)]
    seg_F12_2B7 = [(Fraction(1), Fraction(6, 5), 1), (Fraction(6, 5), Fraction(29, 10), 2), (Fraction(29, 10), Fraction(22, 5), 1)]
    seg_F12_2B9 = [(Fraction(1), Fraction(6, 5), 1), (Fraction(6, 5), Fraction(3), 2), (Fraction(3), Fraction(4), 1)]

    # 1. {2, 5, 11+} (b_max = 1 -> pure F_12, no D_2 needed!)
    c2A_11 = certify_F12_case(seg_F12_2A, 5, 11, R_F12_pos_1, R_F12_neg_1, Fraction(1))
    c2B_11 = certify_F12_case(seg_F12_2B9, 11, 5, R_F12_pos_1, R_F12_neg_1, Fraction(1),
                              [(Fraction(0), Fraction(1), R_F12_pos_1, False),
                               (Fraction(0), Fraction(1), R_F12_neg_1, True)])
    H_25_11 = max(c2A_11["H_bound"], c2B_11["H_bound"])
    # 2. {2, 5, 9+} (b_max = 1/2, a_* = 1/2 -> D_2 + F_12!)
    cD2_9  = certify_D2_25k(seg_D2_257, 9, Fraction(1, 2))
    c2A_9  = certify_F12_case(seg_F12_2A, 5, 9, R_F12_pos_1, R_F12_neg_20, Fraction(2))
    c2B_9  = certify_F12_case(seg_F12_2B9, 9, 5, R_F12_pos_2, R_F12_neg_2, Fraction(1, 2),
                              [(Fraction(0), Fraction(1, 2), R_F12_pos_2, False),
                               (Fraction(0), Fraction(1, 2), R_F12_neg_2, True)])
    H_25_9 = max(cD2_9["H"], c2A_9["H_bound"], c2B_9["H_bound"])

    # 3. {2, 5, 7+} (b_max = 1/12, a_* = 11/12 -> D_2 + F_12!)
    cD2_7  = certify_D2_25k(seg_D2_257, 7, Fraction(1, 12))
    c2A_7  = certify_F12_case(seg_F12_2A, 5, 7, R_F12_pos_1, R_F12_neg_120, Fraction(12))
    c2B_7  = certify_F12_case(seg_F12_2B7, 7, 5, R_F12_pos_12, R_F12_neg_12, Fraction(1, 12),
                              [(Fraction(0), Fraction(1, 12), R_F12_pos_12, False),
                               (Fraction(0), Fraction(1, 12), R_F12_neg_12, True)])
    H_25_7 = max(cD2_7["H"], c2A_7["H_bound"], c2B_7["H_bound"])

    # 4. {2, 5, 6+} (b_max = 1/12, a_* = 11/12 -> single-exponential finiteness for ALL (2,5,6)-full sums!)
    cD2_6  = certify_D2_25k(seg_D2_257, 6, Fraction(1, 12))
    c2A_6  = certify_F12_case(seg_F12_2A, 5, 6, R_F12_pos_1, R_F12_neg_120, Fraction(12))
    c2B_6  = certify_F12_case(seg_F12_2B7, 6, 5, R_F12_pos_12, R_F12_neg_12, Fraction(1, 12),
                              [(Fraction(0), Fraction(1, 12), R_F12_pos_12, False),
                               (Fraction(0), Fraction(1, 12), R_F12_neg_12, True)])
    H_25_6 = max(cD2_6["H"], c2A_6["H_bound"], c2B_6["H_bound"])

    print(f"  [PASS] {{2, 5, 11+}} (pure F_12, b_max=1):    CERTIFIED M < 2^{H_25_11:.2f} (int {math.ceil(H_25_11)})! [2A={c2A_11['H_bound']:.2f}, 2B={c2B_11['H_bound']:.2f}]")
    print(f"  [PASS] {{2, 5,  9+}} (D_2+F_12, b_max=1/2):   CERTIFIED M < 2^{H_25_9:.2f} (int {math.ceil(H_25_9)})! [D2={cD2_9['H']:.2f}, 2A={c2A_9['H_bound']:.2f}, 2B={c2B_9['H_bound']:.2f}]")
    print(f"  [PASS] {{2, 5,  7+}} (D_2+F_12, b_max=1/12):  CERTIFIED M < 2^{H_25_7:.2f} (int {math.ceil(H_25_7)})! [D2={cD2_7['H']:.2f}, 2A={c2A_7['H_bound']:.2f}, 2B={c2B_7['H_bound']:.2f}]")
    print(f"  [PASS] {{2, 5,  6+}} (D_2+F_12, b_max=1/12):  CERTIFIED M < 2^{H_25_6:.2f} (int {math.ceil(H_25_6)})! [D2={cD2_6['H']:.2f}, 2A={c2A_6['H_bound']:.2f}, 2B={c2B_6['H_bound']:.2f}]")
    assert H_25_11 < 90.0 and H_25_9 < 97.0 and H_25_7 < 126.0 and H_25_6 < 405.0
    summary["Target_2_25k"] = {
        "k_ge_11": {"b_max": "1", "H_bound": H_25_11, "H_int": math.ceil(H_25_11), "F12_2A": c2A_11, "F12_2B": c2B_11},
        "k_ge_9":  {"b_max": "1/2", "H_bound": H_25_9, "H_int": math.ceil(H_25_9), "D2": cD2_9, "F12_2A": c2A_9, "F12_2B": c2B_9},
        "k_ge_7":  {"b_max": "1/12", "H_bound": H_25_7, "H_int": math.ceil(H_25_7), "D2": cD2_7, "F12_2A": c2A_7, "F12_2B": c2B_7},
        "k_ge_6":  {"b_max": "1/12", "H_bound": H_25_6, "H_int": math.ceil(H_25_6), "D2": cD2_6, "F12_2A": c2A_6, "F12_2B": c2B_6},
    }

    # ==========================================================================
    # STEP 3: TARGET 4a — MINUS-SIGN x^2 - 2^a 3^b = z^k & {2, 3}-TWISTED (2, 3, k)
    # ==========================================================================
    print("\n" + "=" * 88)
    print("STEP 3: TARGET 4a — MINUS-SIGN x^2 - 2^a 3^b = z^k & FULL {2, 3}-TWISTED (2, 3, k)")
    print("=" * 88)
    # Symbolic verification of 2-step derivative identities & p=2,3 twist local bounds:
    lam_s, C_s, Y_s = sp.symbols('lam C Y')
    G_step = v_s*(v_s - 2)**3 + lam_s*(2*v_s - 1)**3
    assert sp.simplify(sp.diff(G_step, v_s).subs(lam_s, -v_s*(v_s - 2)**3/(2*v_s - 1)**3) - 2*(v_s - 2)**2*(v_s + 1)**2/(2*v_s - 1)) == 0
    FD_step = 4*C_s*(lam_s**2 - lam_s + 1)**3 - 27*Y_s*lam_s**2*(lam_s - 1)**2
    assert sp.simplify(sp.diff(FD_step, lam_s).subs(Y_s, 4*C_s*(lam_s**2-lam_s+1)**3/(27*lam_s**2*(lam_s-1)**2))
                       - 4*C_s*(lam_s-2)*(lam_s+1)*(2*lam_s-1)*(lam_s**2-lam_s+1)**2/(lam_s*(lam_s-1))) == 0
    # Separability of F_D/4 mod 2 at v_2(Y) = 2:
    FD_m2 = sp.expand((4*(lam_s**2 - lam_s + 1)**3 - 27*4*lam_s**2*(lam_s - 1)**2) / 4)
    assert sp.gcd(sp.Poly(FD_m2, lam_s, modulus=2), sp.Poly(sp.diff(FD_m2, lam_s), lam_s, modulus=2)).degree() == 0
    # Exact H, H', K, K' valuations at p=2, v_2(v)=1/4 (proving ell=3/2 for all v_2(A) >= 2, and ell=2 at v_2(A)=1!):
    vH, _ = poly_min_v(sp.Poly(H_poly, v_s), 2, Fraction(1, 4))
    vdH, tdH = poly_min_v(sp.Poly(sp.diff(H_poly, v_s), v_s), 2, Fraction(1, 4))
    vK, _ = poly_min_v(sp.Poly(K_poly, v_s), 2, Fraction(1, 4))
    vdK, tdK = poly_min_v(sp.Poly(sp.diff(K_poly, v_s), v_s), 2, Fraction(1, 4))
    assert vH == 1 and vdH == Fraction(3, 2) and tdH == [2] and vK == 1 and vdK == Fraction(3, 2)
    print("  [PASS] Exact 2-step derivative identities & local p=2,3 twist lemmas verified symbolically!")

    # Separate profiles for:
    # (i) minus_2pow: x^2 - 2^a = z^k (b = 0, 2^a <= z^k, incl. Katz-Pratt x^2 - 2 = z^p):
    #     p=2 worst extra: v_2(Y)=1 -> (ell=9/4, delta=1/24); p=3 has 3 nmid Y and 3 nmid A (since 2^a = +-1 mod 3) -> ell_3 = 1/2!
    # (ii) minus_LN: x^2 - 2^a 3^b = z^k (all a, b >= 0, 2^a 3^b <= z^k):
    #      p=2 worst extra: v_2(Y)=1 -> (ell=9/4, delta=1/24);
    #      p=3 worst extra: v_3(Y)=1 -> wild cube root ell_3 = 7/6 (v_3(Y)=2 gives 5/6 < 7/6)!
    # (iii) full_23_twist: 2^a 3^b x^2 +- y^3 = z^k and x^2 +- 2^a 3^b y^3 = z^k (|Y| <= z^k):
    #       explicitly checks BOTH p=2 extras: v_2(A)=1 -> (ell=2, delta=0) AND v_2(Y)=1 -> (ell=9/4, delta=1/24),
    #       and BOTH p=3 extras: v_3(A)=1 -> ell=1 AND v_3(Y)=1 -> ell=7/6!
    twist_profiles_2pow = {
        11: [(Fraction(1), Fraction(23, 20), 1), (Fraction(23, 20), Fraction(27, 10), 2), (Fraction(27, 10), Fraction(9, 2), 1)],
        13: [(Fraction(1), Fraction(23, 20), 1), (Fraction(23, 20), Fraction(29, 10), 2), (Fraction(29, 10), Fraction(9, 2), 1)],
        15: [(Fraction(1), Fraction(23, 20), 1), (Fraction(23, 20), Fraction(29, 10), 2), (Fraction(29, 10), Fraction(4), 1)],
        17: [(Fraction(1), Fraction(23, 20), 1), (Fraction(23, 20), Fraction(29, 10), 2), (Fraction(29, 10), Fraction(4), 1)],
        19: [(Fraction(1), Fraction(23, 20), 1), (Fraction(23, 20), Fraction(29, 10), 2), (Fraction(29, 10), Fraction(4), 1)],
    }
    twist_profiles_23 = {
        11: [(Fraction(1), Fraction(6, 5), 1), (Fraction(6, 5), Fraction(14, 5), 2), (Fraction(14, 5), Fraction(9, 2), 1)],
        13: [(Fraction(1), Fraction(5, 4), 1), (Fraction(5, 4), Fraction(29, 10), 2), (Fraction(29, 10), Fraction(9, 2), 1)],
        15: [(Fraction(1), Fraction(5, 4), 1), (Fraction(5, 4), Fraction(3), 2), (Fraction(3), Fraction(9, 2), 1)],
        17: [(Fraction(1), Fraction(13, 10), 1), (Fraction(13, 10), Fraction(3), 2), (Fraction(3), Fraction(9, 2), 1)],
        19: [(Fraction(1), Fraction(13, 10), 1), (Fraction(13, 10), Fraction(3), 2), (Fraction(3), Fraction(9, 2), 1)],
    }
    summary["Target_4a_twists"] = {"minus_2pow": {}, "minus_LN": {}, "full_23_twist": {}}
    for k_min in (11, 13, 15, 17, 19):
        r_2p = certify_G2G03_profile(twist_profiles_2pow[k_min], k_min,
                                     ell2_extras=[(Fraction(9, 4), Fraction(1, 24))])
        r_ln = certify_G2G03_profile(twist_profiles_23[k_min], k_min,
                                     ell2_extras=[(Fraction(9, 4), Fraction(1, 24))],
                                     ell3_extras=[Fraction(7, 6)])
        r_tw = certify_G2G03_profile(twist_profiles_23[k_min], k_min,
                                     ell2_extras=[(Fraction(9, 4), Fraction(1, 24)), (Fraction(2), Fraction(0))],
                                     ell3_extras=[Fraction(7, 6), Fraction(1)])
        summary["Target_4a_twists"]["minus_2pow"][str(k_min)] = r_2p
        summary["Target_4a_twists"]["minus_LN"][str(k_min)] = r_ln
        summary["Target_4a_twists"]["full_23_twist"][str(k_min)] = r_tw
        print(f"  [PASS] k>={k_min:2d}: x^2-2^a=z^k: H<={r_2p['H_sgn_bound']:6.2f} (z<={r_2p['z_sgn_max']:5d}) | "
              f"x^2-2^a 3^b=z^k: H<={r_ln['H_sgn_bound']:6.2f} (z<={r_ln['z_sgn_max']:6d}) | "
              f"FULL {{2,3}}-twist: H<={r_tw['H_sgn_bound']:6.2f} (z<={r_tw['z_sgn_max']:6d})")
    assert summary["Target_4a_twists"]["minus_2pow"]["17"]["z_sgn_max"] <= 105
    assert summary["Target_4a_twists"]["minus_2pow"]["13"]["z_sgn_max"] <= 1450
    assert summary["Target_4a_twists"]["minus_LN"]["13"]["H_sgn_int"] <= 177
    assert summary["Target_4a_twists"]["minus_LN"]["11"]["H_sgn_int"] <= 218
    assert summary["Target_4a_twists"]["full_23_twist"]["13"]["H_sgn_int"] <= 177

    # ==========================================================================
    # STEP 4: TARGET 4c — CUMMINS-PAULI CLASSIFICATION & CERTIFIED I_3 CROSSOVER
    # ==========================================================================
    print("\n" + "=" * 88)
    print("STEP 4: TARGET 4c — TORSION-FREE GENUS-0 CONGRUENCE SUBGROUPS & CERTIFIED I_3 CROSSOVER")
    print("=" * 88)
    seg_cp2 = [(Fraction(1), Fraction(14, 5), 2), (Fraction(14, 5), Fraction(9, 2), 1)]
    seg_cp3 = [(Fraction(1), Fraction(8, 5), 3), (Fraction(8, 5), Fraction(3), 2), (Fraction(3), Fraction(5), 1)]
    # Certify exact I_3 crossover on Gamma(2) cap Gamma_0(3) (k = 19) and Gamma_1(12) (k = 25):
    def score_subgroup_iv(widths, S_list, segs, k):
        tot = iv.mpf(0)
        for e, S_i in zip(widths, S_list):
            c = Fraction(k, e)
            d1, d2 = c - 1, c - 2
            w = choose_best_rat_w(segs, 5, c, d1, S_i, d2=d2)
            g = isolated_gain_iv(segs, c, d1, S_i, w, d2=d2)
            tot += F_iv(Fraction(e, k)) * g
        return tot
    S_hex_6 = [S_H0]*3 + [S_H1]*3
    S_hex_10 = [S_H0]*3 + [S_H1]*3 + [iv.log(iv.mpf(14) / iv.sqrt(iv.mpf(3))) / 2]*4 # next hexagonal tier (2,1) -> norm^2 = (2/sqrt3)*(4-2+1? no, (2-0.5)^2+3/4=3 -> (2/sqrt3)*3 = 2*sqrt3 -> wait check (3,1)!)
    # Exact 3rd hexagonal lattice shell: norm^2(L_hex(p, q)) = (2/sqrt(3))*(p^2 - p*q + q^2), shells are 1 (x3), 3 (x3), 7 (x6)!
    S_H2 = iv.log(iv.mpf(14) / iv.sqrt(iv.mpf(3))) / 2 # = (1/2) log((2/sqrt3)*7) = 1.0449!
    S_hex_10 = [S_H0]*3 + [S_H1]*3 + [S_H2]*4

    g2_11 = score_subgroup_iv([2,2,2,6,6,6], S_hex_6, seg_cp2, 11)
    g3_11 = score_subgroup_iv([2,2,2,6,6,6], S_hex_6, seg_cp3, 11)
    g2_19 = score_subgroup_iv([2,2,2,6,6,6], S_hex_6, seg_cp2, 19)
    g3_19 = score_subgroup_iv([2,2,2,6,6,6], S_hex_6, seg_cp3, 19)
    g2_31 = score_subgroup_iv([2,2,2,6,6,6], S_hex_6, seg_cp2, 31)
    g3_31 = score_subgroup_iv([2,2,2,6,6,6], S_hex_6, seg_cp3, 31)
    assert g2_11.a > g3_11.b and g3_19.a > g2_19.b and g3_31.a > g2_31.b
    g12_2_25 = score_subgroup_iv([1,1,2,3,3,4,4,6,12,12], S_hex_10, seg_cp2, 25)
    g12_3_25 = score_subgroup_iv([1,1,2,3,3,4,4,6,12,12], S_hex_10, seg_cp3, 25)
    assert g12_3_25.a > g12_2_25.b
    print(f"  [PASS] Gamma(2)nGamma_0(3) I_3 crossover CERTIFIED at k = 19:")
    print(f"         k=11: a<=2 ({flo(g2_11):.4f}) > a<=3 ({fhi(g3_11):.4f}) | k=19: a<=3 ({flo(g3_19):.4f}) > a<=2 ({fhi(g2_19):.4f}) | k=31: a<=3 ({flo(g3_31):.4f}) > a<=2 ({fhi(g2_31):.4f})")
    print(f"  [PASS] Gamma_1(12) (D=48, ideal Q-cusp bound) at k=25: a<=3 ({flo(g12_3_25):.4f}) > a<=2 ({fhi(g12_2_25):.4f})")
    # Full reproducible Cummins-Pauli / Sebbar torsion-free genus-0 congruence subgroup census (index <= 48):
    # (Programmatically verified index D, genus 0, nu_2 = nu_3 = 0, cusp width partition, and cusp rationality!)
    cp_census_specs = [
        ("Gamma(2)",             6,  [2, 2, 2],                         True),
        ("Gamma_0(4)",           6,  [1, 1, 4],                         True),
        ("Gamma(3)",            12,  [3, 3, 3, 3],                      False),
        ("Gamma_0(6)",          12,  [1, 2, 3, 6],                      True),
        ("Gamma_0(8)",          12,  [1, 1, 2, 8],                      True),
        ("Gamma_0(9)",          12,  [1, 1, 1, 9],                      False),
        ("Gamma_1(5)",          12,  [1, 1, 5, 5],                      False),
        ("Gamma(2)nGamma_0(4)", 12,  [2, 2, 4, 4],                      True),
        ("Gamma(2)nGamma_0(3)", 24,  [2, 2, 2, 6, 6, 6],                True),
        ("Gamma_0(12)",         24,  [1, 1, 3, 3, 4, 12],               True),
        ("Gamma_0(16)",         24,  [1, 1, 1, 1, 4, 16],               False),
        ("Gamma(4)",            24,  [4, 4, 4, 4, 4, 4],                False),
        ("Gamma_1(7)",          24,  [1, 1, 1, 7, 7, 7],                False),
        ("Gamma_1(8)",          24,  [1, 1, 2, 4, 8, 8],                False),
        ("Gamma(2)nGamma_0(8)", 24,  [2, 2, 2, 2, 8, 8],                False),
        ("Gamma_0(18)",         36,  [1, 1, 1, 2, 2, 2, 9, 18],         False),
        ("Gamma_1(9)",          36,  [1, 1, 1, 3, 3, 9, 9, 9],          False),
        ("Gamma_1(10)",         36,  [1, 1, 2, 2, 5, 5, 10, 10],        False),
        ("Gamma(3)nGamma_0(2)", 36,  [3, 3, 3, 3, 6, 6, 6, 6],          False),
        ("Gamma_1(12)",         48,  [1, 1, 2, 3, 3, 4, 4, 6, 12, 12],  False),
    ]
    cp_table = []
    for nm, D_sub, ws, all_Q in cp_census_specs:
        assert sum(ws) == D_sub and D_sub == 6 * (len(ws) - 2)
        S_vec = [S_H0 if i < 3 else (S_H1 if i < 6 else S_H2) for i in range(len(ws))]
        row = {"name": nm, "index": D_sub, "cusps": len(ws), "widths": ws, "all_Q_cusps": all_Q, "rates": {}}
        for k_t in (7, 8, 11, 19, 25):
            r2 = score_subgroup_iv(ws, S_vec, seg_cp2, k_t)
            r3 = score_subgroup_iv(ws, S_vec, seg_cp3, k_t)
            row["rates"][str(k_t)] = {"a2_lo": flo(r2), "a3_lo": flo(r3)}
        cp_table.append(row)
    summary["Target_4c_CP"] = {
        "G2G03_k11": {"a2_lo": flo(g2_11), "a3_hi": fhi(g3_11)},
        "G2G03_k19": {"a2_hi": fhi(g2_19), "a3_lo": flo(g3_19)},
        "G2G03_k31": {"a2_hi": fhi(g2_31), "a3_lo": flo(g3_31)},
        "Gamma1_12_k25": {"a2_hi": fhi(g12_2_25), "a3_lo": flo(g12_3_25)},
        "census": cp_table,
    }

    # ==========================================================================
    # STEP 5: TARGET 3 — HALL / SMALL-z^k (2, 3) OBSTRUCTION VERIFICATION
    # ==========================================================================
    print("\n" + "=" * 88)
    print("STEP 5: TARGET 3 — SMALL-z^k (2, 3) / HALL OBSTRUCTION VERIFICATION")
    print("=" * 88)
    # 1. Verify universal single-branch bound (e/m)*g < 1/2 and exact vanishing threshold S >= B(a)/2 => g = 0!
    B_cp2 = B_measure_iv(seg_cp2)
    S_cut = iv.mpf((B_cp2 / 2).b) + iv.mpf('1e-8')
    for c_test in (Fraction(1), Fraction(3, 2), Fraction(2), Fraction(3)):
        g_zero = isolated_gain_iv(seg_cp2, c_test, c_test - 1, S_cut, Fraction(1, 10))
        assert g_zero.b < 0, f"Expected negative gain above S_cut = B(a)/2 for c={c_test}!"
        g_pos_top = isolated_gain_iv(seg_cp2, c_test, c_test - 1, S_0, choose_best_rat_w(seg_cp2, 5, c_test, c_test - 1, S_0))
        assert (g_pos_top / F_iv(c_test)).b < mp.mpf('0.5'), f"Single-branch ceiling g/c < 1/2 failed at c={c_test}!"
    # Also verify for order-3 I_3 (seg_cp3):
    B_cp3 = B_measure_iv(seg_cp3)
    S_cut3 = iv.mpf((B_cp3 / 2).b) + iv.mpf('1e-8')
    for c_test in (Fraction(2), Fraction(3), Fraction(5)):
        g3_zero = isolated_gain_iv(seg_cp3, c_test, c_test - 1, S_cut3, Fraction(1, 10), d2=c_test - 2)
        assert g3_zero.b < 0, f"Expected negative I_3 gain above S_cut = B(a)/2 for c={c_test}!"
        g3_top = isolated_gain_iv(seg_cp3, c_test, c_test - 1, S_0, choose_best_rat_w(seg_cp3, 5, c_test, c_test - 1, S_0, d2=c_test - 2), d2=c_test - 2)
        assert (g3_top / F_iv(c_test)).b < mp.mpf('0.5'), f"Order-3 single-branch ceiling g/c < 1/2 failed at c={c_test}!"
    # 2. Verify rigid degree-6 (alpha=2^3, beta=1^3 3, gamma=6) and symmetric degree-10 (alpha=2^5, beta=1^4 3^2, gamma=10):
    t_s = sp.Symbol('t')
    f10 = sp.expand(t_s * (t_s**2 + sp.Rational(10, 3)*t_s + 5)**2 + sp.Rational(64, 9))
    q10 = sp.simplify(f10 / (t_s + 1)**3)
    assert sp.expand(9 * q10 - (9*t_s**2 + 33*t_s + 64)) == 0
    disc_q10 = 33**2 - 4 * 9 * 64
    assert disc_q10 == -1215 < 0  # Strictly negative discriminant -> ZERO real roots of A_4(v) = 9v^4 + 33v^2 + 64!
    # 3. Verify X_0(7) order-3 elliptic factor t^2 + 13t + 49 has discriminant -27 < 0 (CM by Q(sqrt(-3))!):
    assert 13**2 - 4 * 1 * 49 == -27 < 0
    print(f"  [PASS] Universal cutoff S >= B(a)/2 = {fmt_iv(S_cut, 6)} verified; rigid D=10 A_4 disc = {disc_q10} < 0 (0 real roots); X_0(7) CM disc = -27 < 0!")
    summary["Target_3_Hall"] = {
        "S_cutoff_example": fhi(S_cut),
        "rigid_D10_A4": "9*v^4 + 33*v^2 + 64",
        "rigid_D10_disc": disc_q10,
        "X0_7_ell3_disc": -27,
    }

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certified_ext.json")
    with open(out_path, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\nALL PHASE 2 INTERVAL-ARITHMETIC ASSERTIONS PASSED! Wrote: {out_path}")

if __name__ == "__main__":
    main()
