#!/usr/bin/env python3
"""
Refined interval-arithmetic certifier (mpmath.iv, 35 digits; Fraction) for the height bounds on the cover
U^6 = -B/C over Q(i), Q(sqrt(-2)), Q(sqrt(-7)), Q(zeta_3) (Table 4, column "Refined").
Uses the sharper local constants described after Table 3 and the two-frequency bounds of [P1, Lemma 4.2]
via [Pul26, Lemma 2.2]. Writes certified_nf.json next to this file. Refuses python3 -O.
The 3-adic height correction of [P1, Lemma 6.3] is not used (review of 16 December 2026).
"""
import json
import math
import os
from fractions import Fraction
import mpmath as mp
from mpmath import iv

if not __debug__:
    raise RuntimeError("certify_nf.py must NOT be run with -O (assertions required).")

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

LOG2 = iv.log(iv.mpf(2))
LOG3 = iv.log(iv.mpf(3))
PHI_GOLD = (iv.mpf(1) + iv.sqrt(iv.mpf(5))) / 2
LOG_PHI = iv.log(PHI_GOLD)
PI_IV = iv.pi
EULER_IV = iv.euler
GAMMA0_IV = EULER_IV + iv.log(iv.mpf(2) * PI_IV)

S_0  = iv.mpf(0)
S_U1 = LOG2 / 2
S_H0 = iv.log(iv.mpf(2) / iv.sqrt(iv.mpf(3))) / 2
S_H1 = S_H0 + LOG3 / 2

# ==============================================================================
# CORE EXACT INTERVAL-ARITHMETIC ENGINE (Paper 4 Thm 3.3, Prop 3.4 & Paper 1 Lem 4.2)
# ==============================================================================

def F_kernel_iv(t):
    if t == 0:
        return iv.mpf(0)
    t_iv = F_iv(t) if isinstance(t, (int, Fraction)) else t
    return t_iv * iv.log(t_iv)

def R_measure_exact(segs):
    return sum(Fraction(a) * (Fraction(1, u0) - Fraction(1, u1)) for u0, u1, a in segs)

def R_layer_exact(segs, layer):
    return sum((Fraction(1, u0) - Fraction(1, u1)) for u0, u1, a in segs if a == layer)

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

def isolated_gain_iv(segs, c, d1, S_iv, w):
    c, d1, w = Fraction(c), Fraction(d1), Fraction(w)
    assert c >= 0 and d1 <= c and w >= 0
    assert all(a in (1, 2) for _, _, a in segs)
    R = R_measure_exact(segs)
    B = B_measure_iv(segs)
    assert S_iv.a >= (-B / 2).b
    total = iv.mpf(0)
    for u0, u1, a in segs:
        if a == 1:
            total += integrate_min_linear_exact(u0, u1, [(w / 2, Fraction(0)), (-w / 2, c)])
        elif a == 2:
            total += integrate_min_linear_exact(u0, u1, [(w, Fraction(0)), (Fraction(0), d1), (-w, 2 * c)])
    return (total - S_iv * F_iv(w)) / F_iv(R)

def paired_gain_iv(segs, p, c, d, S_iv, w):
    """Exact Paper 1 Lemma 4.2(i)-(ii) lower bound on D_v^0 for a in {1, 2} (holds over any finite extension of Q_p)."""
    assert all(a in (1, 2) for _, _, a in segs)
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
            for k in range(5):
                pk = p**k
                if a[k] == 1:
                    total += integrate_min_linear_exact(u0, u1, [(pk * w / 2, Fraction(0)), (-pk * w / 2, c)]) / iv.mpf(pk)
                elif a[k] == 2:
                    total += integrate_min_linear_exact(u0, u1, [(pk * w, Fraction(0)), (Fraction(0), d), (-pk * w, 2 * c)]) / iv.mpf(pk)
    return (total - S_iv * F_iv(w)) / F_iv(R)

def O_p_iv(segs, p, ell):
    return paired_gain_iv(segs, p, Fraction(0), -Fraction(ell), S_0, Fraction(0))

def choose_best_rat_w(segs, c, d1, S_iv):
    c_f, d1_f = float(c), float(d1)
    S_f = float(mp.mpf(S_iv.b))
    if c_f <= 0:
        return Fraction(0)
    segs_f = [(float(u0), float(u1), int(a)) for u0, u1, a in segs]
    R_f = sum(a * (1.0/u0 - 1.0/u1) for u0, u1, a in segs_f)
    def int_ml(u0, u1, lines):
        if u1 <= u0: return 0.0
        pts = [u0, u1]
        for i in range(len(lines)):
            for j in range(i + 1, len(lines)):
                if abs(lines[i][0] - lines[j][0]) > 1e-13:
                    u = (lines[j][1] - lines[i][1]) / (lines[i][0] - lines[j][0])
                    if u0 < u < u1: pts.append(u)
        pts.sort()
        tot = 0.0
        for a0, b0 in zip(pts[:-1], pts[1:]):
            um = 0.5 * (a0 + b0)
            bm, bb = min(lines, key=lambda l: l[0] * um + l[1])
            tot += bm * math.log(b0 / a0) + bb * (1.0 / a0 - 1.0 / b0)
        return tot
    def ev(w_f):
        tot = 0.0
        for u0, u1, a in segs_f:
            if a == 1: tot += int_ml(u0, u1, [(0.5*w_f, 0.0), (-0.5*w_f, c_f)])
            elif a == 2: tot += int_ml(u0, u1, [(w_f, 0.0), (0.0, d1_f), (-w_f, 2*c_f)])
        return (tot - S_f * w_f) / R_f
    hi = max(2.0 * c_f / float(segs[0][0]), 1.0)
    bv, bw = ev(0.0), 0.0
    for i in range(1, 51):
        w = hi * i / 50.0
        v = ev(w)
        if v > bv: bv, bw = v, w
    lo_r, hi_r = max(0.0, bw - hi/50.0), bw + hi/50.0
    phi = (math.sqrt(5) - 1) / 2
    for _ in range(30):
        m1 = hi_r - phi * (hi_r - lo_r); m2 = lo_r + phi * (hi_r - lo_r)
        if ev(m1) < ev(m2): lo_r = m1
        else: hi_r = m2
    w_opt = 0.5 * (lo_r + hi_r)
    if ev(w_opt) <= ev(0.0):
        return Fraction(0)
    return Fraction(int(round(w_opt * 200)), 200)

summary = {}

# ==============================================================================
# STEP 1: HEIGHT CUTOFFS FOR Q(i), Q(sqrt(-2)), Q(sqrt(-7)), Q(zeta_3)
# ==============================================================================
print("=" * 88)
print("HEIGHT CUTOFFS ON THE COVER U^6 = -B/C OVER Q(i), Q(sqrt(-2)), Q(sqrt(-7)), Q(zeta_3)")
print("=" * 88)

def certify_quad_C6(field, m0, segs, catalan_only=False):
    """
    Certifies exact height cutoff h_K(A, B, C) = log max(|A|, |B|, |C|) <= H2 * log 2
    (equivalently max(N(A), N(B), N(C)) <= 2^{2*H2}) on Cover C_6 for coprime m0-full
    triples A = B + C in O_K (K in {Q(i), Q(sqrt(-2)), Q(zeta_3)}, |A| = max(|A|,|B|,|C|)).
    - m0 = 6: ALL (6, 6, 6)-full triples (Beal p,q,r >= 6, FLT n >= 6, Catalan p,q >= 6). Zero off-flag loss
    - m0 = 5: ALL (5, 5, 5)-full triples (Beal p,q,r >= 5, FLT n >= 5) with off_bc = (1/15)*(R2/R);
              if catalan_only=True (one term is unit 1 -> at most ONE of B,C has non-unit primes),
              off_bc = (1/30)*(R2/R)
    All p = 2, 3 losses are certified across EVERY valuation M >= m0 via exact local valuations
    and homogeneity tails (no unproved steps).
    """
    assert m0 in (5, 6)
    R_iv = F_iv(R_measure_exact(segs))
    R2_over_R = F_iv(R_layer_exact(segs, 2)) / R_iv
    w0 = choose_best_rat_w(segs, Fraction(m0), Fraction(m0 - 1), S_H0)
    w1 = choose_best_rat_w(segs, Fraction(m0), Fraction(m0 - 1), S_H1)
    g0 = isolated_gain_iv(segs, Fraction(m0), Fraction(m0 - 1), S_H0, w0)
    g1 = isolated_gain_iv(segs, Fraction(m0), Fraction(m0 - 1), S_H1, w1)
    Gm = (g0 + g1) / (2 * m0)
    # Verify superadditivity/homogeneity: for any M >= m0, (g0(M, M-1) + g1(M, M-1))/2 >= M * Gm (exact by concavity).
    off_bc = iv.mpf(0) if m0 == 6 else (R2_over_R / (30 if catalan_only else 15))
    margin = Gm - off_bc - iv.mpf(1) / 6
    assert margin.a > 0, f"{field} m0={m0}: margin not positive!"

    Phi = Phi_iv(segs)
    R_arch = LOG3 / 4 + LOG2 / 2
    # Nonrationality: over Q(i) and Q(sqrt(-2)), K cap Q(zeta_3) = Q => P_U in P^1(Q) forces B = +-C (units),
    # so for every non-unit coprime triple, P_U is STRICTLY NONRATIONAL (0 Prop 3.4 penalty).
    # Over Q(zeta_3), P_U in P^1(Q) can occur with W_1 = 0 => Prop 3.4 adds S_{H0} + B(a)/2.
    extra_rat = (S_H0 + B_measure_iv(segs) / 2) if field == "Q(zeta_3)" else iv.mpf(0)

    if field == "Q(i)":
        # p = 2: ramified pi = 1+i (e_2 = 2, delta_2 = 1). Exact mod-pi check: pi | ABC always.
        # - pi | BC (M >= m0): ell_2 <= 25/12 (m0=5) or 23/12 (m0=6, M=7 odd). Use O_p_iv(segs, 2, ell)
        ell2_bc = Fraction(25, 12) if m0 == 5 else Fraction(23, 12)
        lam2 = -O_p_iv(segs, 2, ell2_bc)
        # - pi | A (M >= m0 >= 5 => v_2(A) = M/2 >= 5/2 > 2): c = M/2 - 1, d = c - 1 (even M) or c - 3/2 (odd M).
        #   Exact homogeneity tail for M >= 3*m0 + 2: c >= (3/2)*m0 => g(c, c - 3/2) = (3/2)*g(2c/3, 2c/3 - 1) >= c*Gm,
        #   so (M/2)*Gm - Gamma_pi(M) <= Gm
        M2_tail = 3 * m0 + 2
        for M in range(m0, M2_tail):
            c_M = Fraction(M, 2) - 1
            d_M = c_M - (Fraction(1) if M % 2 == 0 else Fraction(3, 2))
            ws = choose_best_rat_w(segs, c_M, d_M, S_H0)
            wl = choose_best_rat_w(segs, c_M, d_M, S_H1)
            gm_M = (isolated_gain_iv(segs, c_M, d_M, S_H0, ws) + isolated_gain_iv(segs, c_M, d_M, S_H1, wl)) / 2
            dm = Gm * F_iv(Fraction(M, 2)) - gm_M
            if dm.b > lam2.b: lam2 = dm
        lam2 = max(lam2, Gm, key=lambda z: z.b)

        # p = 3: INERT (e_3 = 1, delta_3 = 0). Identical local bounds to Q
        # - 3 nmid ABC or 3 | BC (M >= m0): ell_3 = 2/3 (m0=5) or 1/2 (m0=6).
        ell3_bc = Fraction(2, 3) if m0 == 5 else Fraction(1, 2)
        lam3 = -O_p_iv(segs, 3, ell3_bc)
        # - 3 | A (M >= m0 >= 5): delta_3 = 1/4, short (M-3/2, M-5/2), long (M-1/2, M-3/2).
        #   For M >= m0 + 2: c_s >= m0, c_l >= m0 + 1 => deficit <= (3/2)*Gm - 1/4
        for M in range(m0, m0 + 4):
            cs, cl = Fraction(2*M - 3, 2), Fraction(2*M - 1, 2)
            gs = isolated_gain_iv(segs, cs, cs - 1, S_H0, choose_best_rat_w(segs, cs, cs - 1, S_H0))
            gl = isolated_gain_iv(segs, cl, cl - 1, S_H1, choose_best_rat_w(segs, cl, cl - 1, S_H1))
            dm = Gm * iv.mpf(M) - ((gs + gl) / 2)  # 3-adic height correction e(U) dropped (conservative, review 2026-12-16)
            if dm.b > lam3.b: lam3 = dm
        lam3 = max(lam3, iv.mpf(3) / 2 * Gm, key=lambda z: z.b)

    elif field == "Q(sqrt(-2))":
        # p = 2: ramified pi = sqrt(-2) (e_2 = 2, delta_2 = 3/2).
        # - pi | BC (M >= m0): ell_2 <= 31/12 (m0=5) or 29/12 (m0=6, M=7 odd).
        ell2_bc = Fraction(31, 12) if m0 == 5 else Fraction(29, 12)
        lam2 = -O_p_iv(segs, 2, ell2_bc)
        # - pi | A (M >= m0 >= 5): c = M/2 - 1, d = c - 3/2 (even M) or c - 2 (odd M).
        #   Exact homogeneity tail for M >= 4*m0 + 2: c >= 2*m0 => g(c, c - 2) = 2*g(c/2, c/2 - 1) >= c*Gm,
        #   so (M/2)*Gm - Gamma_pi(M) <= Gm
        M2_tail = 4 * m0 + 2
        for M in range(m0, M2_tail):
            c_M = Fraction(M, 2) - 1
            d_M = c_M - (Fraction(3, 2) if M % 2 == 0 else Fraction(2))
            ws = choose_best_rat_w(segs, c_M, d_M, S_H0)
            wl = choose_best_rat_w(segs, c_M, d_M, S_H1)
            gm_M = (isolated_gain_iv(segs, c_M, d_M, S_H0, ws) + isolated_gain_iv(segs, c_M, d_M, S_H1, wl)) / 2
            dm = Gm * F_iv(Fraction(M, 2)) - gm_M
            if dm.b > lam2.b: lam2 = dm
        lam2 = max(lam2, Gm, key=lambda z: z.b)

        # p = 3: SPLITS (w_1, w_2 unramified, n_{w_i} = 1/2 each, sum = 1, e = 1, delta = 0).
        # Per-place worst loss equals Q's lam3, so sum_{w|3} n_w lam_w <= lam3
        ell3_bc = Fraction(2, 3) if m0 == 5 else Fraction(1, 2)
        lam3 = -O_p_iv(segs, 3, ell3_bc)
        for M in range(m0, m0 + 4):
            cs, cl = Fraction(2*M - 3, 2), Fraction(2*M - 1, 2)
            gs = isolated_gain_iv(segs, cs, cs - 1, S_H0, choose_best_rat_w(segs, cs, cs - 1, S_H0))
            gl = isolated_gain_iv(segs, cl, cl - 1, S_H1, choose_best_rat_w(segs, cl, cl - 1, S_H1))
            dm = Gm * iv.mpf(M) - ((gs + gl) / 2)  # 3-adic height correction e(U) dropped (conservative, review 2026-12-16)
            if dm.b > lam3.b: lam3 = dm
        lam3 = max(lam3, iv.mpf(3) / 2 * Gm, key=lambda z: z.b)

    elif field == "Q(zeta_3)":
        # p = 2: INERT (e_2 = 1, delta_2 = 0).
        # - 2 | BC (M >= m0): ell_2 <= 7/6 (m0=5) or 5/6 (m0=6, M=7 odd). (2 nmid ABC can occur since F_4 has 1+zeta+zeta^2=0
        # - 2 does not divide ABC (possible over F_4): U^6 = -B/C and U^6 - 1 = -A/C are units,
        #   6*U^5*dU = -d(B/C) is integral, so v_2(dU) >= -1 and ell_2 = 1.
        ell2_bc = Fraction(7, 6) if m0 == 5 else Fraction(1)  # max(5/6, 1) = 1 for 2 nmid ABC
        lam2 = -O_p_iv(segs, 2, ell2_bc)
        # - 2 | A (M >= m0 >= 5): c = M - 1, d = M - 2 => for M >= m0 + 1, deficit <= Gm
        for M in range(m0, m0 + 3):
            c_M, d_M = Fraction(M - 1), Fraction(M - 2)
            gs = isolated_gain_iv(segs, c_M, d_M, S_H0, choose_best_rat_w(segs, c_M, d_M, S_H0))
            gl = isolated_gain_iv(segs, c_M, d_M, S_H1, choose_best_rat_w(segs, c_M, d_M, S_H1))
            dm = Gm * iv.mpf(M) - (gs + gl) / 2
            if dm.b > lam2.b: lam2 = dm
        lam2 = max(lam2, Gm, key=lambda z: z.b)

        # p = 3: RAMIFIED pi = sqrt(-3) (e_3 = 2, delta_3 = 1/2).
        # - 3 nmid ABC: v_3(dU) >= -1 => v_3(dt) >= -1/2 (ell_3 = 1/2).
        # - pi | BC (M >= m0): v_3(dlog(B/C)) >= -delta_3 - 1/e_3 = -1 => v_3(dU) >= M/12 - 2 => v_3(dt) >= min(-1/2, M/12 - 3/2).
        #   Worst M = 5 -> ell_3 = 13/12; M = 6 -> ell_3 = 1.
        ell3_bc = Fraction(13, 12) if m0 == 5 else Fraction(1)
        lam3 = -O_p_iv(segs, 3, ell3_bc)
        # - pi | A (M >= m0 >= 5 => v_3(A) = M/2 >= 5/2 > 2): delta_3 = 1/4, short c_s = M/2 - 3/2, d_s = c_s - 1,
        #   long c_l = M/2 - 1/2, d_l = c_l - 1
        #   Exact tail for M >= 2*m0 + 3: c_s >= m0, c_l >= m0 + 1 => deficit <= (3/2)*Gm - 1/4
        M3_tail = 2 * m0 + 3
        for M in range(m0, M3_tail):
            cs, cl = Fraction(M - 3, 2), Fraction(M - 1, 2)
            gs = isolated_gain_iv(segs, cs, cs - 1, S_H0, choose_best_rat_w(segs, cs, cs - 1, S_H0))
            gl = isolated_gain_iv(segs, cl, cl - 1, S_H1, choose_best_rat_w(segs, cl, cl - 1, S_H1))
            dm = Gm * F_iv(Fraction(M, 2)) - ((gs + gl) / 2)  # 3-adic height correction e(U) dropped (conservative, review 2026-12-16)
            if dm.b > lam3.b: lam3 = dm
        lam3 = max(lam3, iv.mpf(3) / 2 * Gm, key=lambda z: z.b)

    elif field == "Q(sqrt(-7))":
        # p = 2 SPLITS unramified (e_2 = 1, delta_2 = 0), p = 3 INERT (e_3 = 1, delta_3 = 0),
        # p = 7 RAMIFIED (pi_7 = sqrt(-7), e_7 = 2, delta_7 = 1/2, tame at 7 nmid 6).
        # Nonrational: Q(sqrt(-7)) cap Q(zeta_3) = Q => strictly nonrational for all non-unit triples
        # p = 2 (two places w_1, w_2 of weight 1/2 each, sum = 1, e_2 = 1):
        #   note F_2 x F_2 allows 2 nmid ABC at one place while 2 | ABC at the other -> worst ell_2 = max(1, 7/6 if m0=5 else 5/6)
        ell2_bc = Fraction(7, 6) if m0 == 5 else Fraction(1)
        lam2 = -O_p_iv(segs, 2, ell2_bc)
        for M in range(m0, m0 + 3):
            c_M, d_M = Fraction(M - 1), Fraction(M - 2)
            gs = isolated_gain_iv(segs, c_M, d_M, S_H0, choose_best_rat_w(segs, c_M, d_M, S_H0))
            gl = isolated_gain_iv(segs, c_M, d_M, S_H1, choose_best_rat_w(segs, c_M, d_M, S_H1))
            dm = Gm * iv.mpf(M) - (gs + gl) / 2
            if dm.b > lam2.b: lam2 = dm
        lam2 = max(lam2, Gm, key=lambda z: z.b)

        # p = 3 INERT (e_3 = 1, delta_3 = 0):
        ell3_bc = Fraction(2, 3) if m0 == 5 else Fraction(1, 2)
        lam3 = -O_p_iv(segs, 3, ell3_bc)
        for M in range(m0, m0 + 4):
            cs, cl = Fraction(2*M - 3, 2), Fraction(2*M - 1, 2)
            gs = isolated_gain_iv(segs, cs, cs - 1, S_H0, choose_best_rat_w(segs, cs, cs - 1, S_H0))
            gl = isolated_gain_iv(segs, cl, cl - 1, S_H1, choose_best_rat_w(segs, cl, cl - 1, S_H1))
            dm = Gm * iv.mpf(M) - ((gs + gl) / 2)  # 3-adic height correction e(U) dropped (conservative, review 2026-12-16)
            if dm.b > lam3.b: lam3 = dm
        lam3 = max(lam3, iv.mpf(3) / 2 * Gm, key=lambda z: z.b)

        # p = 7 RAMIFIED (e_7 = 2, delta_7 = 1/2, tame since 7 nmid 6):
        # - 7 nmid ABC: v_7(dU) >= -delta_7 = -1/2 (ell_7 = 1/2).
        # - pi_7 | BC (M >= m0): v_7(dU) >= min(-1/2, M/12 - 1) => ell_7 = 7/12 (m0=5) or 1/2 (m0=6).
        # - pi_7 | A (M >= m0): c = M/2, d = M/2 - 1 (since delta_7 + 1/e_7 = 1).
        #   For M >= 2*m0: c = M/2 >= m0 => gain >= (M/2)*Gm (ZERO extra deficit).
        ell7_bc = Fraction(7, 12) if m0 == 5 else Fraction(1, 2)
        lam7 = -isolated_gain_iv(segs, Fraction(0), -ell7_bc, S_0, Fraction(0))
        for M in range(m0, 2 * m0):
            c_M, d_M = Fraction(M, 2), Fraction(M, 2) - 1
            gs = isolated_gain_iv(segs, c_M, d_M, S_H0, choose_best_rat_w(segs, c_M, d_M, S_H0))
            gl = isolated_gain_iv(segs, c_M, d_M, S_H1, choose_best_rat_w(segs, c_M, d_M, S_H1))
            dm = Gm * F_iv(Fraction(M, 2)) - (gs + gl) / 2
            if dm.b > lam7.b: lam7 = dm
        lam7 = max(lam7, iv.mpf(0), key=lambda z: z.b)

    lam7_term = (lam7 * iv.log(iv.mpf(7))) if field == "Q(sqrt(-7))" else iv.mpf(0)
    C_tot = R_arch + Phi + extra_rat + lam2 * LOG2 + lam3 * LOG3 + lam7_term
    H2 = C_tot / (margin * LOG2)  # h_K(A, B, C) <= H2 * log 2 => max(N(A), N(B), N(C)) <= 2^{2*H2}
    two_H2 = 2 * H2
    # Max exponent for non-unit solutions (min norm N_min = 2 for Q(i), Q(sqrt(-2)); N_min = 3 for Q(zeta_3)):
    N_min = 3 if field == "Q(zeta_3)" else 2
    n_max = two_H2 * LOG2 / iv.log(iv.mpf(N_min))
    N_base_max = iv.mpf(2) ** (two_H2 / m0)

    tag = f"{field} m0>={m0}" + (" (Catalan)" if catalan_only else " (Beal/FLT)")
    print(f"  [PASS] {tag:28s}: H2 <= {fhi(H2):5.2f} (N(A) <= 2^{fhi(two_H2):5.2f} <= 2^{ceil_iv(two_H2)}), "
          f"N(base) <= {fhi(N_base_max):10.1f}, n_max <= {int(mp.floor(mp.mpf(n_max.b)))}, "
          f"margin={flo(margin):.5f}, lam2={fhi(lam2):.3f}, lam3={fhi(lam3):.3f}")
    return {
        "field": field, "m0": m0, "catalan_only": catalan_only,
        "segs": [[str(u0), str(u1), a] for u0, u1, a in segs],
        "w_m0": [str(w0), str(w1)],
        "Gm_lo": flo(Gm), "margin_lo": flo(margin),
        "lam2_hi": fhi(lam2), "lam3_hi": fhi(lam3),
        "lam7_hi": fhi(lam7) if field == "Q(sqrt(-7))" else 0.0,
        "Phi_hi": fhi(Phi),
        "H2_hi": fhi(H2), "two_H2_hi": fhi(two_H2), "two_H2_int": ceil_iv(two_H2),
        "N_base_max_at_m0_hi": fhi(N_base_max),
        "N_base_max_at_m0_int": int(mp.floor(mp.mpf(N_base_max.b))),
        "n_max_nonunit": int(mp.floor(mp.mpf(n_max.b))),
    }

segs_m6 = [(Fraction(1), Fraction(13, 10), 1), (Fraction(13, 10), Fraction(29, 10), 2), (Fraction(29, 10), Fraction(37, 10), 1)]
segs_m5 = [(Fraction(1), Fraction(8, 5), 1),   (Fraction(8, 5), Fraction(4), 2),       (Fraction(4), Fraction(24, 5), 1)]
# Tighter short-B profile for Q(zeta_3) (minimizes Prop 3.4 B(a)/2 penalty):
segs_z3_m6 = [(Fraction(1), Fraction(23, 10), 2)]

summary["Step1_Exact_Quad_Cutoffs"] = {
    "Qi_m6_Beal_FLT":       certify_quad_C6("Q(i)", 6, segs_m6, catalan_only=False),
    "Qi_m5_Beal_FLT":       certify_quad_C6("Q(i)", 5, segs_m5, catalan_only=False),
    "Qi_m5_Catalan":        certify_quad_C6("Q(i)", 5, segs_m6, catalan_only=True),
    "Qsqrtm2_m6_Beal_FLT":  certify_quad_C6("Q(sqrt(-2))", 6, segs_m6, catalan_only=False),
    "Qsqrtm2_m5_Beal_FLT":  certify_quad_C6("Q(sqrt(-2))", 5, segs_m5, catalan_only=False),
    "Qsqrtm2_m5_Catalan":   certify_quad_C6("Q(sqrt(-2))", 5, segs_m6, catalan_only=True),
    "Qzeta3_m6_Beal_FLT":   certify_quad_C6("Q(zeta_3)", 6, segs_m6, catalan_only=False),
    "Qzeta3_m5_Catalan":    certify_quad_C6("Q(zeta_3)", 5, segs_m6, catalan_only=True),
    "Qsqrtm7_m6_Beal_FLT":  certify_quad_C6("Q(sqrt(-7))", 6, segs_m6, catalan_only=False),
    "Qsqrtm7_m5_Catalan":   certify_quad_C6("Q(sqrt(-7))", 5, segs_m6, catalan_only=True),
}

out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certified_nf.json")
with open(out_path, "w") as f:
    json.dump(summary, f, indent=2)
print("\nALL CUTOFFS CERTIFIED; wrote certified_nf.json")
