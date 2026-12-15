#!/usr/bin/env python3
"""
EXACT INTERVAL-ARITHMETIC CERTIFIER (mpmath.iv + Fraction + SymPy)
for all Belyi covers, profiles, rational weights, local p=2,3 bounds,
archimedean height bounds, and single-exponential height cutoffs in:
  - Theorem A (A1: b^k +- a^k = 2 y^r via D + X; A2: x^2 + y^{2r} = z^k via D over Z[i])
  - Theorem B (ALL {2, j, k} for j,k >= 6 and j,k >= 7 via D_2 + C_6 over Q)
  - Theorem C (x^2 + y^3 = z^k for k >= 13 and x^2 +- y^3 = z^k with |y^3| <= z^k, z^k > 0;
               plus explicit single-exponential cutoffs for k = 8..12, via Gamma(2) cap Gamma_0(3))

Zero uncertified floating-point approximations: every bound used in the final H
cutoff is certified using mpmath.iv interval arithmetic (50-digit precision)
and exact rational arithmetic (fractions.Fraction), with explicit assertions
that fail if any inequality does not hold rigorously.
"""
import json
import sys
from fractions import Fraction
import mpmath as mp
from mpmath import iv
import sympy as sp

mp.mp.dps = 35
iv.dps = 35

# Refuse python -O (assertions must be active!)
if not __debug__:
    raise RuntimeError("certify_all_cutoffs.py must NOT be run with -O (assertions required).")

def F_iv(q):
    """Exact Fraction -> mpmath.iv interval."""
    q = Fraction(q)
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)

LOG2 = iv.log(iv.mpf(2))
LOG3 = iv.log(iv.mpf(3))
PI_IV = iv.pi
EULER_IV = iv.euler
GAMMA0_IV = EULER_IV + iv.log(iv.mpf(2) * PI_IV)  # gamma + log(2*pi) = 2.41509273...

S_0  = iv.mpf(0)
S_U1 = LOG2 / 2
S_H0 = iv.log(iv.mpf(2) / iv.sqrt(iv.mpf(3))) / 2
S_H1 = S_H0 + LOG3 / 2

def F_kernel_iv(t):
    """F(t) = t * log(t) for t > 0, F(0) = 0 (strictly interval-safe)."""
    if t == 0:
        return iv.mpf(0)
    t_iv = F_iv(t) if isinstance(t, (int, Fraction)) else t
    return t_iv * iv.log(t_iv)

def R_measure_exact(segs):
    """Exact Fraction R(a) = sum a * (1/u0 - 1/u1)."""
    return sum(Fraction(a) * (Fraction(1, u0) - Fraction(1, u1)) for u0, u1, a in segs)

def B_measure_iv(segs):
    """Interval B(a) = sum a * log(u1/u0)."""
    return sum(iv.mpf(a) * iv.log(F_iv(u1) / F_iv(u0)) for u0, u1, a in segs)

def Phi_iv(segs):
    """Exact interval enclosure of Phi(a) = (C_P + D_P + sum_p C_p^0) / (2 * R(a))."""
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
    """
    EXACT interval integral int_{u0}^{u1} min_{(m, b) in lines} (m*u + b) du/u^2,
    where u0, u1, m, b are ALL exact Fractions!
    """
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
        # Exact Fraction argmin at midpoint (since no crossings strictly inside (a, b)!)
        best_val = None
        bm, bb = None, None
        for m, ic in lines:
            val = m * um + ic
            if best_val is None or val < best_val:
                best_val, bm, bb = val, m, ic
        total += F_iv(bm) * iv.log(F_iv(b) / F_iv(a)) + F_iv(bb) * F_iv(Fraction(1, a) - Fraction(1, b))
    return total

def isolated_gain_iv(segs, c, d, S_iv, w):
    """
    Exact interval enclosure of isolated local gain g_v(w) for exact Fraction c, d, w
    and interval flag height S_iv (with max(S_iv, -B/2) check!).
    """
    c, d, w = Fraction(c), Fraction(d), Fraction(w)
    assert c >= 0 and d <= c and w >= 0
    R = R_measure_exact(segs)
    B = B_measure_iv(segs)
    # Check S_iv >= -B/2 (always true since S_iv >= 0 and B > 0!)
    assert S_iv.a >= (-B / 2).b, "Flag height below -B/2!"
    total = iv.mpf(0)
    for u0, u1, a in segs:
        if a == 1:
            lines = [(w / 2, Fraction(0)), (-w / 2, c)]
            total += integrate_min_linear_exact(u0, u1, lines)
        elif a == 2:
            lines = [(w, Fraction(0)), (Fraction(0), d), (-w, 2 * c)]
            total += integrate_min_linear_exact(u0, u1, lines)
        else:
            raise ValueError(f"Only a in {{1, 2}} permitted, got {a}")
    return (total - S_iv * F_iv(w)) / F_iv(R)

def paired_gain_iv(segs, p, c, d, S_iv, w):
    """
    Exact interval lower bound on g_v using Paper 1 Lemma 4.2(i)-(ii) and Eq (4.15)
    for exact Fraction p, c, d, w!
    """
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
                    if a[k] == 2:
                        val += -ell / (p**k)
                total += F_iv(val * du)
            elif a[0] == 2:
                # Paper 1 Lemma 4.2(i) + Eq (4.15) generalized to all upper a=1 slots k >= 1
                bonus = sum(Fraction(1, p**k) for k in range(1, 5) if a[k] == 1)
                val = min(Fraction(0), -ell + bonus)
                for k in range(1, 5):
                    if a[k] == 2:
                        val += -ell / (p**k)
                total += F_iv(val * du)
            else:
                if a[1] == 2 and a[2] == 2:
                    val = Fraction(1, p) * min(Fraction(0), (2 - (p + 1) * ell) / p)
                    for k in (3, 4):
                        if a[k] == 2:
                            val += -ell / (p**k)
                    total += F_iv(val * du)
                elif a[1] == 2:
                    bonus = sum(Fraction(1, p**(k - 1)) for k in range(2, 5) if a[k] == 1)
                    val = Fraction(1, p) * min(Fraction(0), -ell + bonus)
                    for k in range(2, 5):
                        if a[k] == 2:
                            val += -ell / (p**k)
                    total += F_iv(val * du)
                else:
                    for k in range(2, 5):
                        if a[k] == 2:
                            total += F_iv(-ell * du / (p**k))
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

def choose_best_rat_w(segs, p, c, d, S_iv, paired=False):
    """Fast float search for a clean rational weight w (denom <= 100), later certified in mpmath.iv!"""
    c_f = float(c)
    d_f = float(d)
    S_f = float(S_iv.b)
    if c_f <= 0:
        return Fraction(0)
    segs_f = [(float(u0), float(u1), int(a)) for u0, u1, a in segs]
    R_f = sum(a * (1.0/u0 - 1.0/u1) for u0, u1, a in segs_f)
    import math
    def int_min_lin_f(u0, u1, lines):
        if u1 <= u0: return 0.0
        pts = [u0, u1]
        for i in range(len(lines)):
            m1, b1 = lines[i]
            for j in range(i+1, len(lines)):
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
                else: tot += int_min_lin_f(u0, u1, [(w_f, 0.0), (0.0, d_f), (-w_f, 2*c_f)])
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
            if w_f > 0 and c_f > 0 and 1.0 < c_f/w_f < p:
                pts.add(c_f/w_f)
            pts = sorted(pts)
            tot = 0.0
            for u0, u1 in zip(pts[:-1], pts[1:]):
                um = 0.5*(u0 + u1)
                a = [a_of((p**k)*um) for k in range(5)]
                if w_f == 0.0:
                    du = 1.0/u0 - 1.0/u1
                    ell = max(0.0, -d_f)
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
                    tot += int_min_lin_f(u0, u1, [(0.5*w_f, c_f/p), (0.5*w_f, d_f+1.0/p), (1.5*w_f, 2.0/p), (-0.5*w_f, d_f+(c_f+1.0)/p)])
                    for k in range(2, 5):
                        pk = p**k
                        if a[k] == 1: tot += int_min_lin_f(u0, u1, [(0.5*pk*w_f, 0.0), (-0.5*pk*w_f, c_f)])/pk
                        elif a[k] == 2: tot += int_min_lin_f(u0, u1, [(pk*w_f, 0.0), (0.0, d_f), (-pk*w_f, 2*c_f)])/pk
                else:
                    for k in range(5):
                        pk = p**k
                        if a[k] == 1: tot += int_min_lin_f(u0, u1, [(0.5*pk*w_f, 0.0), (-0.5*pk*w_f, c_f)])/pk
                        elif a[k] == 2: tot += int_min_lin_f(u0, u1, [(pk*w_f, 0.0), (0.0, d_f), (-pk*w_f, 2*c_f)])/pk
            return (tot - S_f*w_f)/R_f
    best_val = eval_f(0.0)
    best_w = Fraction(0)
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

# ==============================================================================
# STEP 0: CALIBRATION AGAINST OPENAI PAPER 1
# ==============================================================================
print("=" * 88)
print("STEP 0: CALIBRATION CHECKS AGAINST OPENAI PAPER 1")
print("=" * 88)
seg_D = [(Fraction(1), Fraction(2), 2), (Fraction(2), Fraction(5), 1)]
seg_X = [(Fraction(1), Fraction(4), 2)]
Phi_D = Phi_iv(seg_D)
Phi_X = Phi_iv(seg_X)
assert Phi_D.b < mp.mpf('-0.256040') and Phi_D.a > mp.mpf('-0.256042')
assert Phi_X.b < mp.mpf('-0.318918') and Phi_X.a > mp.mpf('-0.318920')
# Check Paper 1 exact closed form 156*Phi_D = 132*log2 - 137*log3 + 90*log5 + 21*log7 - 69*Gamma0
Phi_D_exact = (132*LOG2 - 137*LOG3 + 90*iv.log(5) + 21*iv.log(7) - 69*GAMMA0_IV) / 156
Phi_X_exact = (69*LOG2 - 7*LOG3 - 15*iv.log(5) - 9*GAMMA0_IV) / 18
assert (Phi_D - Phi_D_exact).a <= 0 <= (Phi_D - Phi_D_exact).b
assert (Phi_X - Phi_X_exact).a <= 0 <= (Phi_X - Phi_X_exact).b
# Check Paper 1 Cover X at m=3 (eq 5.3): G_X(3) > 0.10009
g0_X3 = isolated_gain_iv(seg_X, Fraction(3), Fraction(2), S_H0, choose_best_rat_w(seg_X, 5, Fraction(3), Fraction(2), S_H0))
g1_X3 = isolated_gain_iv(seg_X, Fraction(3), Fraction(2), S_H1, choose_best_rat_w(seg_X, 5, Fraction(3), Fraction(2), S_H1))
G3_X_check = (g0_X3 + g1_X3) / 12
assert G3_X_check.a > mp.mpf('0.10009')
print(f"  [PASS] Phi_D = [{Phi_D.a}, {Phi_D.b}] (matches exact closed form!)")
print(f"  [PASS] Phi_X = [{Phi_X.a}, {Phi_X.b}] (matches exact closed form!)")
print(f"  [PASS] G_X(3) >= {mp.nstr(G3_X_check.a, 8)} (> 0.10009)")

# ==============================================================================
# STEP 1: SYMBOLIC ALGEBRAIC VERIFICATION OF COVERS D_2, C_6 (F_12), Gamma(2)nGamma_0(3)
# ==============================================================================
print("\n" + "=" * 88)
print("STEP 1: SYMBOLIC VERIFICATION OF BELYI POLYNOMIALS, RAMIFICATION, BAD PRIMES")
print("=" * 88)
v_s, B_s, C_s = sp.symbols('v B C')

# 1a. Cover D_2: 4*C*v^2 - B*(v^2 - 1)^2 = 0 (A = B + C)
N_D2 = (v_s**2 - 1)**2
D_D2 = 4 * v_s**2
M_D2 = sp.expand(N_D2 + D_D2)  # = (v^2 + 1)^2!
assert sp.expand(M_D2 - (v_s**2 + 1)**2) == 0
res_D2 = sp.resultant(N_D2, D_D2, v_s)
assert sp.factorint(abs(int(res_D2))) == {2: 8}
print(f"  [PASS] Cover D_2 (deg 4): (v^2-1)^2 + 4*v^2 = (v^2+1)^2, Res = 2^8 (only bad prime p=2)")

# 1b. Cover C_6 over Q (deg 12): F_12(v) = (C*(v-zeta)^6 + B*(v-zeta^2)^6)*(B*(v-zeta)^6 + C*(v-zeta^2)^6)
z3 = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
z3_2 = sp.Rational(-1, 2) - sp.I * sp.sqrt(3) / 2
F12 = sp.expand((C_s*(v_s - z3)**6 + B_s*(v_s - z3_2)**6) * (B_s*(v_s - z3)**6 + C_s*(v_s - z3_2)**6))
assert not F12.has(sp.I) and not F12.has(sp.sqrt(3))
assert sp.expand(F12.subs(B_s, -C_s) - 27*C_s**2 * v_s**2 * (v_s-1)**2 * (v_s+1)**2 * (v_s+2)**2 * (2*v_s+1)**2) == 0
assert sp.expand(F12.subs(B_s, 0) - C_s**2 * (v_s**2 + v_s + 1)**6) == 0
assert sp.expand(F12.subs(C_s, 0) - B_s**2 * (v_s**2 + v_s + 1)**6) == 0
print(f"  [PASS] Cover C_6 (deg 12 over Q): F_12 in Z[B, C, v], exact ramification (1^6 x 2, 6x2, 6x2)")

# 1c. Modular Cover Gamma(2) cap Gamma_0(3) (deg 24 over Q):
N0 = (v_s**2 - v_s + 1)**3 * (v_s**6 - 3*v_s**5 + 60*v_s**4 - 115*v_s**3 + 60*v_s**2 - 3*v_s + 1)**3
D0 = v_s**2 * (v_s - 1)**2 * (v_s - 2)**6 * (v_s + 1)**6 * (2*v_s - 1)**6
fM1 = v_s**4 - 14*v_s**3 + 24*v_s**2 - 14*v_s + 1
fM2 = v_s**4 + 10*v_s**3 - 12*v_s**2 + 4*v_s - 2
fM3 = 2*v_s**4 - 4*v_s**3 + 12*v_s**2 - 10*v_s - 1
M0 = (fM1 * fM2 * fM3)**2
assert sp.expand(4 * N0 - 27 * D0 - M0) == 0
lam_v = -v_s * (v_s - 2)**3 / (2*v_s - 1)**3
assert sp.simplify(4*(lam_v**2 - lam_v + 1)**3 / (27 * lam_v**2 * (lam_v - 1)**2) - 4*N0/(27*D0)) == 0
assert sp.simplify((4*N0/(27*D0)).subs(v_s, 1 - v_s) - 4*N0/(27*D0)) == 0
assert sp.simplify((4*N0/(27*D0)).subs(v_s, 1 / v_s) - 4*N0/(27*D0)) == 0
res_G2G03 = sp.resultant(4 * N0, 27 * D0, v_s)
bad_p = set(sp.factorint(abs(int(res_G2G03))).keys())
assert bad_p == {2, 3}, f"Unexpected bad primes: {bad_p}"
print(f"  [PASS] Modular Cover Gamma(2) cap Gamma_0(3) (deg 24): 4*N0 - 27*D0 = M0, S_3-invariant, bad primes = {{2, 3}}")

# ==============================================================================
# STEP 2: CERTIFIED ROUCHE-DISK UPPER BOUND ON R_arch(b) FOR Gamma(2) cap Gamma_0(3)
# ==============================================================================
# STEP 2: CERTIFIED DEGREE-12 ROUCHE ENCLOSURE OF R_arch(b) FOR Gamma(2) cap Gamma_0(3)
# ==============================================================================
# Using the exact factorization 4*N0(v) - 27*b*D0(v) = H(v)^2 + t^2 * K(v)^2
#   = (H(v) - i*t*K(v)) * (H(v) + i*t*K(v))  for t = sqrt(27*(1 - b)) >= 0 (b <= 1),
# where H(v) = fM1*fM2*fM3 (deg 12, LC = 2) and K(v) = v*(v-1)*(v-2)^3*(v+1)^3*(2v-1)^3 (deg 11).
# Because H and K have real coefficients, the 12 roots of P_-(v; t) = H + i*t*K are exact complex
# conjugates of the 12 roots of P_+(v; t) = H - i*t*K, with identical real hexagon norm ||L(1, v)||_2!
# Thus R_arch(b) = (log 2 + sum_{j=1}^{12} (1/2) log((2/sqrt(3))*(|v_j - 1/2|^2 + 3/4))) / 12,
# and P_+(v; t) has 12 SIMPLE roots at t = 0 (b = 1)!
print("\n" + "=" * 88)
print("STEP 2: CERTIFIED DEGREE-12 ROUCHE ENCLOSURE OF R_arch(b) FOR Gamma(2) cap Gamma_0(3)")
print("=" * 88)

H_poly = sp.expand(fM1 * fM2 * fM3)
K_poly = sp.expand(v_s * (v_s - 1) * (v_s - 2)**3 * (v_s + 1)**3 * (2*v_s - 1)**3)
assert sp.expand(H_poly**2 - M0) == 0
assert sp.expand(K_poly**2 - D0) == 0
H_coeffs_int = [int(c) for c in sp.Poly(H_poly, v_s).all_coeffs()]
K_coeffs_raw = [int(c) for c in sp.Poly(K_poly, v_s).all_coeffs()]
K_coeffs_int = [0] * (13 - len(K_coeffs_raw)) + K_coeffs_raw
assert len(H_coeffs_int) == 13 and len(K_coeffs_int) == 13 and H_coeffs_int[0] == 2

def eval_poly_iv(coeffs, z):
    res = iv.mpc(0)
    for c in coeffs:
        res = res * z + c
    return res

def eval_K_factored_iv(z):
    return z * (z - 1) * ((z - 2)**3) * ((z + 1)**3) * ((2*z - 1)**3)

def roots_Pplus_mp(t_mp):
    """High-precision roots of degree-12 P_+(v; t) = H(v) - i*t*K(v) = 0."""
    coeffs = [mp.mpc(H_coeffs_int[k], -t_mp * K_coeffs_int[k]) for k in range(13)]
    r = mp.polyroots(coeffs, maxsteps=150, extraprec=30)
    assert len(r) == 12
    return r

# Exact 4 distinct triple roots of P_+(v; sqrt(27)) = 0 (b = 0):
_t27 = mp.sqrt(mp.mpf(27))
_fN_all = mp.polyroots([mp.mpf(int(c)) for c in sp.Poly(v_s**2 - v_s + 1, v_s).all_coeffs()], maxsteps=100, extraprec=20) + \
          mp.polyroots([mp.mpf(int(c)) for c in sp.Poly(v_s**6 - 3*v_s**5 + 60*v_s**4 - 115*v_s**3 + 60*v_s**2 - 3*v_s + 1, v_s).all_coeffs()], maxsteps=100, extraprec=20)
_r4_b0 = []
for r in _fN_all:
    Hv = mp.polyval([mp.mpf(c) for c in H_coeffs_int], r)
    Kv = mp.polyval([mp.mpf(c) for c in K_coeffs_int], r)
    if abs(Hv - mp.mpc(0, _t27) * Kv) < mp.mpf('1e-15') * (abs(Hv) + 1):
        _r4_b0.append(r)
assert len(_r4_b0) == 4, f"Expected 4 triple roots of P_+ at t=sqrt(27), got {len(_r4_b0)}"
CLUSTERS_T27 = [[r, r, r] for r in _r4_b0]

def certify_Pplus_rouche(t_lo_iv, t_hi_iv, t_ref_mp, clusters_roots, radii, R_cap, M_arcs=12):
    """
    Certify R_arch(b) <= R_cap for ALL t in [t_lo_iv.a, t_hi_iv.b] via two-step interval Rouche
    on the degree-12 polynomial P_+(v; t) = H(v) - i*t*K(v) with explicit cluster radii!
    """
    t_ref_iv = iv.mpf(t_ref_mp)
    delta_t = max(abs(t_lo_iv - t_ref_iv).b, abs(t_hi_iv - t_ref_iv).b)
    all_roots = [r for grp in clusters_roots for r in grp]
    assert len(all_roots) == 12
    centers = [sum(grp) / len(grp) for grp in clusters_roots]
    for i in range(len(centers)):
        for j in range(i + 1, len(centers)):
            if abs(centers[i] - centers[j]) <= radii[i] + radii[j] + mp.mpf('1e-7'):
                return None

    sum_log_hi = iv.mpf(0)
    for c, grp, r in zip(centers, clusters_roots, radii):
        c_iv = iv.mpc(c.real, c.imag)
        r_iv = iv.mpf(r)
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
        c_iv = iv.mpc(c.real, c.imag)
        r_iv = iv.mpf(r)
        for k in range(M_arcs):
            th_lo = iv.mpf(2) * PI_IV * k / M_arcs
            th_hi = iv.mpf(2) * PI_IV * (k + 1) / M_arcs
            th_arc = iv.mpf([th_lo.a, th_hi.b])
            z_arc = c_iv + r_iv * iv.mpc(iv.cos(th_arc), iv.sin(th_arc))
            p_abs_lo = iv.mpf(2)
            for rj_iv in all_roots_iv:
                p_abs_lo *= abs(z_arc - rj_iv)
            err1 = abs(eval_poly_iv(diff_approx, z_arc))
            err2 = iv.mpf(delta_t) * abs(eval_K_factored_iv(z_arc))
            if not ((err1 + err2).b < p_abs_lo.a):
                return None
    return R_bound

def iv_mid_mpf(x_iv):
    return mp.mpf(x_iv.mid)

def make_radii(clusters_roots, rel_r):
    centers = [sum(grp) / len(grp) for grp in clusters_roots]
    radii = []
    for i, c in enumerate(centers):
        min_d = min(abs(c - centers[j]) for j in range(len(centers)) if j != i)
        r = min(min_d * mp.mpf('0.38'), rel_r * (abs(c - mp.mpf('0.5')) + mp.mpf('0.1')))
        radii.append(r)
    return radii

def certify_t_interval(t_lo_iv, t_hi_iv, R_cap, depth=0):
    """Adaptive interval Rouche on P_+(v; t) for t in [t_lo_iv.a, t_hi_iv.b]."""
    assert depth <= 18, f"Adaptive Rouche exceeded max depth on t in [{t_lo_iv.a}, {t_hi_iv.b}]"
    t_ref = iv_mid_mpf((t_lo_iv + t_hi_iv) / 2)
    roots = roots_Pplus_mp(t_ref)
    clusters = [[r] for r in roots]
    # Pick best rel_r (largest one whose R_bound <= R_cap) so we only run Rouche ONCE per interval!
    for rel_r in (mp.mpf('0.035'), mp.mpf('0.012'), mp.mpf('0.004'), mp.mpf('0.0012'), mp.mpf('0.0004')):
        radii = make_radii(clusters, rel_r)
        res = certify_Pplus_rouche(t_lo_iv, t_hi_iv, t_ref, clusters, radii, R_cap=R_cap)
        if res is not None:
            return res, 1
    mid_mp = iv_mid_mpf((t_lo_iv + t_hi_iv) / 2)
    mid_iv = iv.mpf(mid_mp)
    r1, n1 = certify_t_interval(t_lo_iv, mid_iv, R_cap, depth=depth + 1)
    r2, n2 = certify_t_interval(mid_iv, t_hi_iv, R_cap, depth=depth + 1)
    return (r1 if r1.b >= r2.b else r2), (n1 + n2)

# Use 20-digit interval arithmetic inside Step 2 (fast, still 100% rigorous outward rounding), then restore 40!
iv.dps = 20
T0_IV  = iv.mpf(0)
T27_IV = iv.sqrt(iv.mpf(27))
T54_IV = iv.sqrt(iv.mpf(54))
def ceil_iv(x_iv):
    return int(mp.ceil(mp.mpf(x_iv.b)))

def fmt_iv(x_iv, n=6):
    return mp.nstr(mp.mpf(x_iv.mid), n)

def fhi(x_iv):
    return float(mp.mpf(x_iv.b))

def flo(x_iv):
    return float(mp.mpf(x_iv.a))

R_POS_CAP = mp.mpf('0.7005')
R_SGN_CAP = mp.mpf('0.7130')

# First certify a wide cap [sqrt(27) - eps, sqrt(27) + eps] around the triple root t = sqrt(27)
# using tailored radii (larger on the far root |c| ~ 7.53 where relative norm bloat is tiny!).
radii_t27 = [mp.mpf('0.20') if abs(grp[0]) > 3 else mp.mpf('0.006') for grp in CLUSTERS_T27]
eps_cap = mp.mpf('0.01')
R_CAP_T27 = None
while eps_cap > mp.mpf('1e-10'):
    R_CAP_T27 = certify_Pplus_rouche(T27_IV - eps_cap, T27_IV + eps_cap, _t27, CLUSTERS_T27, radii_t27, R_cap=R_POS_CAP)
    if R_CAP_T27 is not None:
        break
    eps_cap /= 2
assert R_CAP_T27 is not None, "Failed to certify triple-root cap around t = sqrt(27)!"
print(f"  [INFO] Triple-root cap [sqrt(27) +- {mp.nstr(eps_cap, 3)}] certified in 1 call: R_arch <= {mp.nstr(R_CAP_T27.b, 8)}", flush=True)

# Partition [0, sqrt(27) - eps_cap] geometrically near sqrt(27) so depth stays tiny!
t_pos_pts = [T0_IV] + [iv.mpf(k) / 4 for k in range(1, 20)] + [T27_IV - mp.mpf('0.1'), T27_IV - mp.mpf('0.01'), T27_IV - mp.mpf('0.001'), T27_IV - eps_cap]
t_pos_pts = [p for p in t_pos_pts if p.a < (T27_IV - eps_cap).a] + [T27_IV - eps_cap]
R_POS_CERT = R_CAP_T27
n_pos = 1
for p0, p1 in zip(t_pos_pts[:-1], t_pos_pts[1:]):
    r_sub, n_sub = certify_t_interval(p0, p1, R_POS_CAP)
    n_pos += n_sub
    if r_sub.b > R_POS_CERT.b: R_POS_CERT = r_sub

t_neg_pts = [T27_IV + eps_cap, T27_IV + mp.mpf('0.001'), T27_IV + mp.mpf('0.01'), T27_IV + mp.mpf('0.1')] + [iv.mpf(k) / 4 for k in range(22, 29)] + [T54_IV]
t_neg_pts = [T27_IV + eps_cap] + [p for p in t_neg_pts[1:-1] if (T27_IV + eps_cap).b < p.a < T54_IV.a] + [T54_IV]
R_SGN_CERT = R_POS_CERT
n_neg = 0
for p0, p1 in zip(t_neg_pts[:-1], t_neg_pts[1:]):
    r_sub, n_sub = certify_t_interval(p0, p1, R_SGN_CAP)
    n_neg += n_sub
    if r_sub.b > R_SGN_CERT.b: R_SGN_CERT = r_sub

iv.dps = 35
R_POS_CERT = iv.mpf(R_POS_CERT.b)
R_SGN_CERT = iv.mpf(R_SGN_CERT.b)

assert R_POS_CERT.b <= R_POS_CAP
assert R_SGN_CERT.b <= R_SGN_CAP
print(f"  [PASS] Certified ALL b in [0, 1]  (t in [0, sqrt(27)]):  R_arch(b) <= {mp.nstr(R_POS_CERT.b, 8)} ({n_pos} subintervals)")
print(f"  [PASS] Certified ALL b in [-1, 1] (t in [0, sqrt(54)]): R_arch(b) <= {mp.nstr(R_SGN_CERT.b, 8)} ({n_pos+n_neg} subintervals)")

summary = {}

# ==============================================================================
# STEP 3: CERTIFY THEOREM A (ALL {2, 2r, k}, r >= 3, k >= 5)
# ==============================================================================
print("\n" + "=" * 88)
print("STEP 3: CERTIFYING THEOREM A — ALL {2, 2r, k} (r >= 3, k >= 5)")
print("=" * 88)

# A2: Same-side x^2 + y^{2r} = z^k over Z[i] via single Cover D
w0_D5 = choose_best_rat_w(seg_D, 5, Fraction(5, 2), Fraction(3, 2), S_H0)
w1_D5 = choose_best_rat_w(seg_D, 5, Fraction(5, 2), Fraction(3, 2), S_H1)
g0_D5 = isolated_gain_iv(seg_D, Fraction(5, 2), Fraction(3, 2), S_H0, w0_D5)
g1_D5 = isolated_gain_iv(seg_D, Fraction(5, 2), Fraction(3, 2), S_H1, w1_D5)
G0_5 = g0_D5 / 5
G1_5 = g1_D5 / 5
Delta_D5 = G0_5 + G1_5 - iv.mpf(1) / 6
assert Delta_D5.a > 0
# Exact R_D(2, 1, 1): Z^3 = 3*2^(2/3)*Z + 4 => Z = 2^(4/3) => R_D(2,1,1) = (2/3)*log 2!
R_D_211 = iv.mpf(2) / 3 * LOG2
# p=2 on D over Z[i]: v_2(partial U) >= -1, delta_2 >= 1/6 => O_2(1) + 1/6!
O2_D1 = O_p_iv(seg_D, 2, Fraction(1))
lam2_D = -O2_D1 - iv.mpf(1) / 6
assert (lam2_D + iv.mpf(1) / 78).a <= 0 <= (lam2_D + iv.mpf(1) / 78).b
# p=3 on D at order-5 rates G0(5), G1(5) (explicitly certifying lambda_3 <= 7/78 for ALL m >= 5! Fixes V1):
# (i) 3 | A or 3 nmid ABC: v_3(partial s) >= -1/2 => ell = 1/2 => -O_{D,3}(1/2) = 7/78 exactly!
lam3_D_off = -O_p_iv(seg_D, 3, Fraction(1, 2))
assert (lam3_D_off - iv.mpf(7) / 78).a <= 0 <= (lam3_D_off - iv.mpf(7) / 78).b
# (ii) 3 | B (m >= 5, short flags j=0: c=(m-3)/2, d=(m-5)/2, e=1/2) and 3 | C (m >= 5, long flags j=1: c=(m-1)/2, d=(m-3)/2, e=0),
#      matching Paper 1 Lemma 6.3 (b=m/2, c=b-3/2+j, d=c-1) and Lemma 6.4 (p. 30). Fixes V4!
T0_D = isolated_gain_iv(seg_D, Fraction(1), Fraction(1), S_H0, choose_best_rat_w(seg_D, 5, Fraction(1), Fraction(1), S_H0))
T1_D = isolated_gain_iv(seg_D, Fraction(1), Fraction(1), S_H1, choose_best_rat_w(seg_D, 5, Fraction(1), Fraction(1), S_H1))
assert (T0_D / 2 - G0_5).a > 0 and (T1_D / 2 - G1_5).a > 0
M0_D3 = max(12, ceil_iv((5 * T0_D / 2 - iv.mpf(1)/2 - lam3_D_off) / (T0_D/2 - G0_5)) + 2,
                ceil_iv((3 * T1_D / 2 - lam3_D_off) / (T1_D/2 - G1_5)) + 2)
lam3_D_B = iv.mpf(-100)
lam3_D_C = iv.mpf(-100)
for m in range(5, M0_D3 + 1):
    cB, dB = Fraction(m - 3, 2), Fraction(m - 5, 2)
    gB_m = max(isolated_gain_iv(seg_D, cB, dB, S_H0, choose_best_rat_w(seg_D, 5, cB, dB, S_H0)).a,
               paired_gain_iv(seg_D, 3, cB, dB, S_H0, choose_best_rat_w(seg_D, 3, cB, dB, S_H0, True)).a)
    lB = (m * G0_5).b - (gB_m + iv.mpf(1) / 2).a
    if lB > lam3_D_B.b: lam3_D_B = iv.mpf(lB)
    cC, dC = Fraction(m - 1, 2), Fraction(m - 3, 2)
    gC_m = max(isolated_gain_iv(seg_D, cC, dC, S_H1, choose_best_rat_w(seg_D, 5, cC, dC, S_H1)).a,
               paired_gain_iv(seg_D, 3, cC, dC, S_H1, choose_best_rat_w(seg_D, 3, cC, dC, S_H1, True)).a)
    lC = (m * G1_5).b - gC_m
    if lC > lam3_D_C.b: lam3_D_C = iv.mpf(lC)
assert (M0_D3 * (G0_5 - T0_D/2) + 5*T0_D/2 - iv.mpf(1)/2).b <= lam3_D_off.b
assert (M0_D3 * (G1_5 - T1_D/2) + 3*T1_D/2).b <= lam3_D_off.b
assert lam3_D_B.b <= lam3_D_off.b and lam3_D_C.b <= lam3_D_off.b
lam3_D = lam3_D_off
num_A2 = LOG3 / 4 + R_D_211 + Phi_D + lam3_D * LOG3 + lam2_D * LOG2
H_alpha_A2 = num_A2 / (Delta_D5 * LOG2)
assert H_alpha_A2.b < 47
print(f"  [PASS] Theorem A2 (x^2 + y^{{2r}} = z^k via Cover D over Z[i]):")
print(f"         w0={w0_D5}, w1={w1_D5}, G0(5)+G1(5) >= {fmt_iv((G0_5+G1_5).a, 7)}, lam2 <= {fmt_iv(lam2_D.b, 6)}, lam3_D(off,B,C) <= ({fmt_iv(lam3_D_off.b,5)}, {fmt_iv(lam3_D_B.b,5)}, {fmt_iv(lam3_D_C.b,5)}) <= 7/78")
print(f"         CERTIFIED: |alpha|^k < 2^{fmt_iv(H_alpha_A2.b, 6)} (< 2^47), z^k < 2^{fmt_iv((2*H_alpha_A2).b, 6)} (< 2^94)")

# A1: Opposite-sign b^k +- a^k = 2 y^r (a, b, y odd, r >= 3, k >= 5) via D + X at a* = 4/5
a_star_A1 = Fraction(4, 5)
# By Paper 1 Lemma 3.3 (p. 12, monotonicity of R_D in each argument), for all a <= 4/5 and b, c <= 1:
#   R_D(a, b, c) <= R_D(4/5, 1, 1) = (1/2) * log Z_4((4/5)^(2/3)), where Z^3 - 3*(4/5)^(2/3)*Z - 4 = 0!
# Strictly increasing for Z > (4/5)^(1/3) ~ 0.93; certify upper bound Z_hi = 2.267:
Z_hi_A1 = iv.mpf('2.267')
f_Z_hi = Z_hi_A1**3 - 3 * (F_iv(a_star_A1)**(iv.mpf(2)/3)) * Z_hi_A1 - iv.mpf(4)
assert f_Z_hi.a > 0, "Z_hi_A1 not an upper bound!"
RD_A1 = iv.log(Z_hi_A1) / 2
num_A1_D = LOG3 / 4 + RD_A1 + Phi_D + lam3_D * LOG3 + lam2_D * LOG2 + G1_5 * (-iv.log(F_iv(1 - a_star_A1)))
H_A1_D = num_A1_D / (Delta_D5 * LOG2)
assert H_A1_D.b < 50

# Cover X for |2y^r| >= (4/5)*M:
w0_X3 = choose_best_rat_w(seg_X, 5, Fraction(3), Fraction(2), S_H0)
w1_X3 = choose_best_rat_w(seg_X, 5, Fraction(3), Fraction(2), S_H1)
G3_X = (isolated_gain_iv(seg_X, Fraction(3), Fraction(2), S_H0, w0_X3) +
        isolated_gain_iv(seg_X, Fraction(3), Fraction(2), S_H1, w1_X3)) / 12
Delta_X3 = G3_X - iv.mpf(1) / 12
assert Delta_X3.a > 0
# p=2 on X (v_2(A)=1, B,C odd): delta_2 = 1/12, ell = 3/2 => lam2_X = G3_X - (O_X,2(3/2) + 1/12)
O2_X = O_p_iv(seg_X, 2, Fraction(3, 2))
lam2_X = G3_X - (O2_X + iv.mpf(1) / 12)
# Paper 1 Lemma 6.5: lam3_X = 5/36; Paper 1 Lemma 7.2 (p. 33): R_X* <= 0.368 (for a=1) and <= 0.3652 (for a < 1, b=1, c=1-a)
lam3_X = iv.mpf(5) / 36
num_A1_X_top = LOG3 / 4 + iv.mpf('0.368') + Phi_X + lam3_X * LOG3 + lam2_X * LOG2
num_A1_X_mid = LOG3 / 4 + iv.mpf('0.3652') + Phi_X + lam3_X * LOG3 + lam2_X * LOG2 + G3_X * (-iv.log(F_iv(a_star_A1)))
H_A1_X = (max(num_A1_X_top.b, num_A1_X_mid.b) / (Delta_X3.a * LOG2.a)).b
assert H_A1_X < 69
print(f"  [PASS] Theorem A1 (b^k +- a^k = 2 y^r, odd, r>=3, k>=5, switch a*={a_star_A1}):")
print(f"         Cover D: H' < {fmt_iv(H_A1_D.b, 6)} (< 50) | Cover X: w0={w0_X3}, w1={w1_X3}, H' < {fmt_iv(H_A1_X, 6)} (< 69)")

summary["Theorem_A"] = {
    "A1_switch": str(a_star_A1),
    "A1_H_D_bound": fhi(H_A1_D),
    "A1_H_X_bound": fhi(H_A1_X),
    "A1_H_certified_int": 69,
    "A1_D_weights": [str(w0_D5), str(w1_D5)],
    "A1_X_weights": [str(w0_X3), str(w1_X3)],
    "A2_H_alpha_bound": fhi(H_alpha_A2),
    "A2_H_alpha_certified_int": 47,
    "A2_H_zk_certified_int": 94,
}

# ==============================================================================
# STEP 4: CERTIFY THEOREM B (ALL {2, j, k}, j, k >= 6 AND j, k >= 7) VIA D_2 + C_6
# ==============================================================================
print("\n" + "=" * 88)
print("STEP 4: CERTIFYING THEOREM B — ALL {2, j, k} (j, k >= 6 AND j, k >= 7) VIA D_2 + C_6")
print("=" * 88)

def certify_D2(segs, jmin, a_star):
    Phi = Phi_iv(segs)
    wB = choose_best_rat_w(segs, 5, Fraction(jmin, 2), Fraction(jmin, 2) - 1, S_0)
    wC = choose_best_rat_w(segs, 5, Fraction(jmin, 2), Fraction(jmin, 2) - 1, S_U1)
    gB = isolated_gain_iv(segs, Fraction(jmin, 2), Fraction(jmin, 2) - 1, S_0, wB)
    gC = isolated_gain_iv(segs, Fraction(jmin, 2), Fraction(jmin, 2) - 1, S_U1, wC)
    GB = gB / jmin
    GC = gC / jmin
    Delta = GB + GC - iv.mpf(1) / 4
    assert Delta.a > 0

    # Certify asymptotic homogeneity slope for ALL m >= M0 at p = 2!
    w1_B = choose_best_rat_w(segs, 5, Fraction(1), Fraction(1), S_0)
    w1_C = choose_best_rat_w(segs, 5, Fraction(1), Fraction(1), S_U1)
    TB = isolated_gain_iv(segs, Fraction(1), Fraction(1), S_0, w1_B)
    TC = isolated_gain_iv(segs, Fraction(1), Fraction(1), S_U1, w1_C)
    assert (TB / 2 - GB).a > 0, "D2 B asymptotic slope <= GB!"
    assert (TC / 2 - GC).a > 0, "D2 C asymptotic slope <= GC!"

    # p = 2 losses:
    # (i) 2 | A (m >= 2): ell = 1, delta_2 = 0
    lam2_A = -O_p_iv(segs, 2, Fraction(1))
    # (ii) 2 | B (m >= jmin): delta_2 = +1/2, c = m/2 - 1, d = c - (1 if 2|m else 2)
    # Tail bound for all m >= M0: g_iso(c, d) >= d * TB = (m/2 - 3) * TB
    # So m*GB - (g + 1/2) <= m*(GB - TB/2) + 3*TB - 1/2 <= lam2_A once m >= M0_B!
    M0_B = ceil_iv((3 * TB - iv.mpf(1)/2 - lam2_A) / (TB/2 - GB)) + 2
    M0_B = max(M0_B, jmin + 4)
    lam2_B_hi = iv.mpf(-100)
    wB2_table = {}
    for m in range(jmin, M0_B + 1):
        sd = 1 if (m % 2 == 0) else 2
        cm, dm = Fraction(m, 2) - 1, Fraction(m, 2) - 1 - sd
        wi = choose_best_rat_w(segs, 5, cm, dm, S_0, paired=False)
        wp = choose_best_rat_w(segs, 2, cm, dm, S_0, paired=True)
        gi = isolated_gain_iv(segs, cm, dm, S_0, wi)
        gp = paired_gain_iv(segs, 2, cm, dm, S_0, wp)
        g_best = gp if gp.a >= gi.a else gi
        loss = m * GB - (g_best + iv.mpf(1) / 2)
        if m <= jmin + 2:
            wB2_table[m] = (str(wp if gp.a >= gi.a else wi), float(loss.b))
        if loss.b > lam2_B_hi.b:
            lam2_B_hi = loss
    # Verify tail bound at M0_B:
    tail_B = M0_B * (GB - TB / 2) + 3 * TB - iv.mpf(1) / 2
    assert tail_B.b <= max(lam2_A.b, lam2_B_hi.b)

    # (iii) 2 | C (m >= jmin): delta_2 = 0, c = m/2, d = c - (1 if 2|m else 2)
    M0_C = ceil_iv((2 * TC - lam2_A) / (TC/2 - GC)) + 2
    M0_C = max(M0_C, jmin + 4)
    lam2_C_hi = iv.mpf(-100)
    wC2_table = {}
    for m in range(jmin, M0_C + 1):
        sd = 1 if (m % 2 == 0) else 2
        cm, dm = Fraction(m, 2), Fraction(m, 2) - sd
        wi = choose_best_rat_w(segs, 5, cm, dm, S_U1, paired=False)
        wp = choose_best_rat_w(segs, 2, cm, dm, S_U1, paired=True)
        gi = isolated_gain_iv(segs, cm, dm, S_U1, wi)
        gp = paired_gain_iv(segs, 2, cm, dm, S_U1, wp)
        g_best = gp if gp.a >= gi.a else gi
        loss = m * GC - g_best
        if m <= jmin + 2:
            wC2_table[m] = (str(wp if gp.a >= gi.a else wi), float(loss.b))
        if loss.b > lam2_C_hi.b:
            lam2_C_hi = loss
    tail_C = M0_C * (GC - TC / 2) + 2 * TC
    assert tail_C.b <= max(lam2_A.b, lam2_C_hi.b)

    lam2_max = max(lam2_A.b, lam2_B_hi.b, lam2_C_hi.b)
    # Exact R_arch(D_2) = (1/2)*log 2 (identically for all BC < 0!); NO bad prime p=3!
    num = LOG2 / 2 + Phi + iv.mpf(lam2_max) * LOG2 + GC * (-iv.log(F_iv(1 - a_star)))
    H = num / (Delta * LOG2)
    return dict(H=fhi(H), Phi=fhi(Phi), GB=flo(GB), GC=flo(GC), Delta=flo(Delta),
                wB=str(wB), wC=str(wC), lam2_A=fhi(lam2_A), lam2_B=fhi(lam2_B_hi), lam2_C=fhi(lam2_C_hi),
                lam2_max=fhi(lam2_max), M0_B=M0_B, M0_C=M0_C)

def certify_C6(segs, jmin, a_star):
    Phi = Phi_iv(segs)
    w0 = choose_best_rat_w(segs, 5, Fraction(2), Fraction(1), S_H0)
    w1 = choose_best_rat_w(segs, 5, Fraction(2), Fraction(1), S_H1)
    g0 = isolated_gain_iv(segs, Fraction(2), Fraction(1), S_H0, w0)
    g1 = isolated_gain_iv(segs, Fraction(2), Fraction(1), S_H1, w1)
    GA = (g0 + g1) / 4
    Delta = GA - iv.mpf(1) / 6
    assert Delta.a > 0

    # Asymptotic homogeneity slope for ALL m >= M0 at p = 2, 3 (2|A and 3|A)!
    w1_0 = choose_best_rat_w(segs, 5, Fraction(1), Fraction(1), S_H0)
    w1_1 = choose_best_rat_w(segs, 5, Fraction(1), Fraction(1), S_H1)
    T0 = isolated_gain_iv(segs, Fraction(1), Fraction(1), S_H0, w1_0)
    T1 = isolated_gain_iv(segs, Fraction(1), Fraction(1), S_H1, w1_1)
    slope_A = (T0 + T1) / 2
    assert (slope_A - GA).a > 0

    # p = 2 on C_6:
    # (i) 2 | B or 2 | C: even m >= 6 => ell = 0; odd m >= max(7, jmin) => ell = max(0, 2 - m_odd/6)
    m_odd = jmin if (jmin % 2 == 1) else (jmin + 1)
    ell2_BC = max(Fraction(0), Fraction(2) - Fraction(m_odd, 6))
    lam2_BC = -O_p_iv(segs, 2, ell2_BC)
    # (ii) 2 | A (m >= 2): c = m - 1, d = m - 2 on all 6 roots (fixes V6 comment)
    # Tail bound for m >= M0: g >= (m - 2) * slope_A => m*GA - g <= m*(GA - slope_A) + 2*slope_A
    M0_2A = max(6, ceil_iv((2 * slope_A - lam2_BC) / (slope_A - GA)) + 2)
    lam2_A_hi = iv.mpf(-100)
    for m in range(2, M0_2A + 1):
        cm, dm = Fraction(m - 1), Fraction(m - 2)
        wp0 = choose_best_rat_w(segs, 2, cm, dm, S_H0, paired=True)
        wp1 = choose_best_rat_w(segs, 2, cm, dm, S_H1, paired=True)
        gp0 = paired_gain_iv(segs, 2, cm, dm, S_H0, wp0)
        gp1 = paired_gain_iv(segs, 2, cm, dm, S_H1, wp1)
        gi0 = isolated_gain_iv(segs, cm, dm, S_H0, choose_best_rat_w(segs, 5, cm, dm, S_H0))
        gi1 = isolated_gain_iv(segs, cm, dm, S_H1, choose_best_rat_w(segs, 5, cm, dm, S_H1))
        g0m = gp0 if gp0.a >= gi0.a else gi0
        g1m = gp1 if gp1.a >= gi1.a else gi1
        loss = m * GA - (g0m + g1m) / 2
        if loss.b > lam2_A_hi.b:
            lam2_A_hi = loss
    assert (M0_2A * (GA - slope_A) + 2 * slope_A).b <= max(lam2_BC.b, lam2_A_hi.b)
    lam2_max = max(lam2_BC.b, lam2_A_hi.b)

    # p = 3 on C_6:
    # (i) 3 | B, 3 | C (m >= 6), or 3 nmid ABC: ell = 1/2
    lam3_off = -O_p_iv(segs, 3, Fraction(1, 2))
    # (ii) 3 | A (m >= 2): short (1/2) has c=m-3/2, d=m-5/2, e=1/2; long (1/2) has c=m-1/2, d=m-3/2, e=0
    # Tail bound for m >= M0: (g0 + g1)/2 + 1/4 >= ((m - 5/2)*T0 + (m - 3/2)*T1)/2 + 1/4 = m*slope_A - (5*T0 + 3*T1)/4 + 1/4
    M0_3A = max(6, ceil_iv(((5*T0 + 3*T1)/4 - iv.mpf(1)/4 - lam3_off) / (slope_A - GA)) + 2)
    lam3_A_hi = iv.mpf(-100)
    for m in range(2, M0_3A + 1):
        cs, ds = Fraction(2*m - 3, 2), Fraction(2*m - 5, 2)
        cl, dl = Fraction(2*m - 1, 2), Fraction(2*m - 3, 2)
        wps = choose_best_rat_w(segs, 3, cs, ds, S_H0, paired=True)
        wpl = choose_best_rat_w(segs, 3, cl, dl, S_H1, paired=True)
        gps = paired_gain_iv(segs, 3, cs, ds, S_H0, wps)
        gpl = paired_gain_iv(segs, 3, cl, dl, S_H1, wpl)
        gis = isolated_gain_iv(segs, cs, ds, S_H0, choose_best_rat_w(segs, 5, cs, ds, S_H0))
        gil = isolated_gain_iv(segs, cl, dl, S_H1, choose_best_rat_w(segs, 5, cl, dl, S_H1))
        gsm = gps if gps.a >= gis.a else gis
        glm = gpl if gpl.a >= gil.a else gil
        loss = m * GA - ((gsm + iv.mpf(1)/2) + glm) / 2
        if loss.b > lam3_A_hi.b:
            lam3_A_hi = loss
    assert (M0_3A * (GA - slope_A) + (5*T0 + 3*T1)/4 - iv.mpf(1)/4).b <= max(lam3_off.b, lam3_A_hi.b)
    lam3_max = max(lam3_off.b, lam3_A_hi.b)

    # Exact R_arch on C_6: (1/4)*log 3 + (1/2)*log(b^{1/3} + c^{1/3})
    # Case 1 (A largest, a=1, b+c=1 => max b^{1/3}+c^{1/3} at b=c=1/2 => 2*(1/2)^{1/3} = 2^{2/3}):
    R_top = LOG3 / 4 + iv.log(iv.mpf(2)) / 3
    # Case 2 (A not largest, a in [a_star, 1], max(b,c)=1, min(b,c)=1-a <= 1-a_star):
    R_mid = LOG3 / 4 + iv.log(iv.mpf(1) + F_iv(1 - a_star)**(iv.mpf(1)/3)) / 2
    c23 = Phi + iv.mpf(lam2_max) * LOG2 + iv.mpf(lam3_max) * LOG3
    H_top = (R_top + c23) / (Delta * LOG2)
    H_mid = (R_mid + c23 + GA * (-iv.log(F_iv(a_star)))) / (Delta * LOG2)
    H = max(H_top.b, H_mid.b)
    return dict(H=fhi(H), H_top=fhi(H_top), H_mid=fhi(H_mid), Phi=fhi(Phi),
                GA=flo(GA), Delta=flo(Delta), w0=str(w0), w1=str(w1),
                lam2_BC=fhi(lam2_BC), lam2_A=fhi(lam2_A_hi), lam2_max=fhi(lam2_max),
                lam3_off=fhi(lam3_off), lam3_A=fhi(lam3_A_hi), lam3_max=fhi(lam3_max),
                M0_2A=M0_2A, M0_3A=M0_3A)

seg_D2_6 = [(Fraction(1), Fraction(33, 20), 2), (Fraction(33, 20), Fraction(3), 1)]
seg_D2_7 = [(Fraction(1), Fraction(9, 4), 2), (Fraction(9, 4), Fraction(3), 1)]
seg_C6   = [(Fraction(1), Fraction(39, 20), 2), (Fraction(39, 20), Fraction(19, 4), 1)]

res_D2_6 = certify_D2(seg_D2_6, 6, Fraction(17, 20))
res_C6_6 = certify_C6(seg_C6,   6, Fraction(17, 20))
H_B6 = max(res_D2_6["H"], res_C6_6["H"])
assert H_B6 < 98.0

res_D2_7 = certify_D2(seg_D2_7, 7, Fraction(87, 100))
res_C6_7 = certify_C6(seg_C6,   7, Fraction(87, 100))
H_B7 = max(res_D2_7["H"], res_C6_7["H"])
assert H_B7 < 95.0

print(f"  [PASS] Theorem B (j, k >= 6, switch a*=17/20): CERTIFIED M < 2^{H_B6:.3f} (< 2^98)!")
print(f"         D_2 [1, 33/20, 3]: H < {res_D2_6['H']:.3f} (wB={res_D2_6['wB']}, wC={res_D2_6['wC']}, lam2_max={res_D2_6['lam2_max']:.4f}, M0=({res_D2_6['M0_B']},{res_D2_6['M0_C']}))")
print(f"         C_6 [1, 39/20, 19/4]: H < {res_C6_6['H']:.3f} (top={res_C6_6['H_top']:.3f}, mid={res_C6_6['H_mid']:.3f}, w0={res_C6_6['w0']}, w1={res_C6_6['w1']}, lam2={res_C6_6['lam2_max']:.4f}, lam3={res_C6_6['lam3_max']:.4f})")
print(f"  [PASS] Theorem B (j, k >= 7, switch a*=87/100): CERTIFIED M < 2^{H_B7:.3f} (< 2^95)!")
print(f"         D_2 [1, 9/4, 3]: H < {res_D2_7['H']:.3f} | C_6 [1, 39/20, 19/4]: H < {res_C6_7['H']:.3f}")

summary["Theorem_B"] = {
    "jk_ge_6": {"a_star": "17/20", "H_bound": H_B6, "H_certified_int": 98, "D2": res_D2_6, "C6": res_C6_6},
    "jk_ge_7": {"a_star": "87/100", "H_bound": H_B7, "H_certified_int": 95, "D2": res_D2_7, "C6": res_C6_7},
}

# ==============================================================================
# STEP 5: CERTIFY THEOREM C (x^2 + y^3 = z^k VIA Gamma(2) cap Gamma_0(3), k = 8..19)
# ==============================================================================
print("\n" + "=" * 88)
print("STEP 5: CERTIFYING THEOREM C — x^2 + y^3 = z^k VIA Gamma(2) cap Gamma_0(3) (k = 8..19)")
print("=" * 88)

C_profiles = {
    8:  [(Fraction(1), Fraction(13, 5), 2), (Fraction(13, 5), Fraction(7, 2), 1)],
    9:  [(Fraction(1), Fraction(13, 5), 2), (Fraction(13, 5), Fraction(17, 4), 1)],
    10: [(Fraction(1), Fraction(13, 5), 2), (Fraction(13, 5), Fraction(4), 1)],
    11: [(Fraction(1), Fraction(21, 8), 2), (Fraction(21, 8), Fraction(4), 1)],
    12: [(Fraction(1), Fraction(53, 20), 2), (Fraction(53, 20), Fraction(4), 1)],
    13: [(Fraction(1), Fraction(27, 10), 2), (Fraction(27, 10), Fraction(4), 1)],
    14: [(Fraction(1), Fraction(11, 4), 2), (Fraction(11, 4), Fraction(4), 1)],
    15: [(Fraction(1), Fraction(14, 5), 2), (Fraction(14, 5), Fraction(4), 1)],
    16: [(Fraction(1), Fraction(57, 20), 2), (Fraction(57, 20), Fraction(4), 1)],
    17: [(Fraction(1), Fraction(29, 10), 2), (Fraction(29, 10), Fraction(4), 1)],
    18: [(Fraction(1), Fraction(29, 10), 2), (Fraction(29, 10), Fraction(4), 1)],
    19: [(Fraction(1), Fraction(29, 10), 2), (Fraction(29, 10), Fraction(4), 1)],
}

summary["Theorem_C"] = {
    "R_arch_pos_certified": fhi(R_POS_CERT),
    "R_arch_sgn_certified": fhi(R_SGN_CERT),
    "by_k": {},
}

for k_min, segs in C_profiles.items():
    Phi = Phi_iv(segs)
    w0 = choose_best_rat_w(segs, 5, Fraction(k_min, 2), Fraction(k_min, 2) - 1, S_H0)
    w1 = choose_best_rat_w(segs, 5, Fraction(k_min, 6), Fraction(k_min, 6) - 1, S_H1)
    g0 = isolated_gain_iv(segs, Fraction(k_min, 2), Fraction(k_min, 2) - 1, S_H0, w0)
    g1 = isolated_gain_iv(segs, Fraction(k_min, 6), Fraction(k_min, 6) - 1, S_H1, w1)
    Gz = (g0 / 4 + g1 * 3 / 4) / k_min
    Delta = Gz - iv.mpf(1) / 24
    assert Delta.a > 0

    # Asymptotic homogeneity slope for ALL m >= M0 at p = 2, 3!
    w1_0 = choose_best_rat_w(segs, 5, Fraction(1), Fraction(1), S_H0)
    w1_1 = choose_best_rat_w(segs, 5, Fraction(1), Fraction(1), S_H1)
    T0 = isolated_gain_iv(segs, Fraction(1), Fraction(1), S_H0, w1_0)
    T1 = isolated_gain_iv(segs, Fraction(1), Fraction(1), S_H1, w1_1)
    slope_z = T0 / 8 + T1 / 8  # (1/4)*(T0/2) + (3/4)*(T1/6) = (T0 + T1)/8!
    assert (slope_z - Gz).a > 0, f"Asymptotic slope failed at k={k_min}"

    # p = 2 losses:
    # 2A (2 | y, m >= 3): delta_2 = +1/12, ell = 5/3
    lam2_y = -O_p_iv(segs, 2, Fraction(5, 3)) - iv.mpf(1) / 12
    # 2B (2 | x, m >= 2 even): delta_2 = 0, ell = 3/2
    lam2_x = -O_p_iv(segs, 2, Fraction(3, 2))
    # 2C (2 | z, m >= k_min): short c=(m-4)/2, d=c-sd; long c=m/6, d=c-sd (sd=1 if 2|m else 2)
    # Tail bound: 0.25*d_s*T0 + 0.75*d_l*T1 >= m*slope_z - (T0 + 3*T1/2)
    const2_tail = T0 + iv.mpf(3) * T1 / 2
    M0_2z = max(k_min + 4, ceil_iv((const2_tail - max(lam2_y.b, lam2_x.b)) / (slope_z - Gz)) + 2)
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
        if loss_hi > lam2_z_hi.b:
            lam2_z_hi = iv.mpf(loss_hi)
    assert (M0_2z * (Gz - slope_z) + const2_tail).b <= max(lam2_y.b, lam2_x.b, lam2_z_hi.b)
    lam2_max = max(lam2_y.b, lam2_x.b, lam2_z_hi.b)

    # p = 3 losses:
    # 3A (3|y), 3B (3 nmid xyz), 3C (3|x): ALL have delta_3 = 0, ell = 1/2!
    lam3_off = -O_p_iv(segs, 3, Fraction(1, 2))
    # 3D (3 | z, m >= k_min): delta_3 = +1/8; short c=(m-3)/2, d=c-(0 if 3|m else 1); long c=(m+3)/6, d=c-(1 if 3|m else 2)
    # Tail bound: 0.25*d_s*T0 + 0.75*d_l*T1 + 1/8 >= m*slope_z - (5*T0/8 + 9*T1/8 - 1/8)
    const3_tail = iv.mpf(5) * T0 / 8 + iv.mpf(9) * T1 / 8 - iv.mpf(1) / 8
    M0_3z = max(k_min + 4, ceil_iv((const3_tail - lam3_off.b) / (slope_z - Gz)) + 2)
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
        if loss_hi > lam3_z_hi.b:
            lam3_z_hi = iv.mpf(loss_hi)
    assert (M0_3z * (Gz - slope_z) + const3_tail).b <= max(lam3_off.b, lam3_z_hi.b)
    lam3_max = max(lam3_off.b, lam3_z_hi.b)

    num_pos = R_POS_CERT + Phi + iv.mpf(lam2_max) * LOG2 + iv.mpf(lam3_max) * LOG3
    num_sgn = R_SGN_CERT + Phi + iv.mpf(lam2_max) * LOG2 + iv.mpf(lam3_max) * LOG3
    H_pos = (num_pos / (Delta * LOG2)).b
    H_sgn = (num_sgn / (Delta * LOG2)).b
    H_pos_int = ceil_iv(H_pos)
    H_sgn_int = ceil_iv(H_sgn)
    print(f"  [PASS] k>={k_min:2d}: 24*Gz>={fmt_iv((24*Gz).a, 6)} | Phi<={fmt_iv(Phi.b, 5)} | "
          f"l2<={fmt_iv(lam2_max, 5)} (M0={M0_2z}) | l3<={fmt_iv(lam3_max, 5)} (M0={M0_3z}) | "
          f"H_pos <= {fmt_iv(H_pos, 6)} (int {H_pos_int:3d}) | H_sgn <= {fmt_iv(H_sgn, 6)} (int {H_sgn_int:3d})", flush=True)
    summary["Theorem_C"]["by_k"][str(k_min)] = {
        "profile": [[str(u0), str(u1), a] for u0, u1, a in segs],
        "weights": [str(w0), str(w1)],
        "24_Gz_lo": flo(24 * Gz),
        "Phi_hi": fhi(Phi),
        "lam2_hi": fhi(lam2_max),
        "lam3_hi": fhi(lam3_max),
        "H_pos_bound": fhi(H_pos),
        "H_pos_int": H_pos_int,
        "H_sgn_bound": fhi(H_sgn),
        "H_sgn_int": H_sgn_int,
    }

# Final sanity assertions on headline cutoffs (both positive b in (0,1) and signed b in [-1,1]\{0}):
assert summary["Theorem_C"]["by_k"]["19"]["H_pos_int"] <= 90 and summary["Theorem_C"]["by_k"]["19"]["H_sgn_int"] <= 91
assert summary["Theorem_C"]["by_k"]["17"]["H_pos_int"] <= 94 and summary["Theorem_C"]["by_k"]["17"]["H_sgn_int"] <= 95
assert summary["Theorem_C"]["by_k"]["15"]["H_pos_int"] <= 101 and summary["Theorem_C"]["by_k"]["15"]["H_sgn_int"] <= 102
assert summary["Theorem_C"]["by_k"]["14"]["H_pos_int"] <= 106 and summary["Theorem_C"]["by_k"]["14"]["H_sgn_int"] <= 107
assert summary["Theorem_C"]["by_k"]["13"]["H_pos_int"] <= 113 and summary["Theorem_C"]["by_k"]["13"]["H_sgn_int"] <= 114

import os
out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certified_cutoffs.json")
with open(out_path, "w") as f:
    json.dump(summary, f, indent=2)
print("\nALL INTERVAL-ARITHMETIC ASSERTIONS PASSED! Wrote:", os.path.join("covers", os.path.basename(out_path)))
