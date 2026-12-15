#!/usr/bin/env python3
"""
Independent recomputation of the height cutoffs in certified_nf.json (written by certify_nf.py):
Phi(a), the gain rates, margins and the final bounds, with separately written integration code and the
exact library exactlib.py; shares no code with certify_nf.py. Refuses python3 -O.
"""
import sys
if not __debug__:
    raise SystemExit("REFUSED: verify_nf.py must not be run under python -O.")

import json
import math
from fractions import Fraction
from pathlib import Path
import mpmath as mp
from mpmath import iv

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import exactlib as el

mp.mp.dps = 35
iv.dps = 35

LOG2 = iv.log(2)
LOG3 = iv.log(3)
LOG7 = iv.log(7)
LOG_PHI = iv.log((1 + iv.sqrt(5)) / 2)
S_0  = iv.mpf(0)
S_U1 = LOG2 / 2
S_H0 = iv.log(iv.mpf(2) / iv.sqrt(3)) / 2
S_H1 = S_H0 + LOG3 / 2

def F_iv(q):
    q = Fraction(q)
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)

def segs_from_json(raw):
    return [(Fraction(u0), Fraction(u1), int(a)) for u0, u1, a in raw]

def clean_Phi_iv(segs):
    p = el.Phi(segs)
    return p.iv() if hasattr(p, "iv") else p

def clean_R(segs):
    return sum(Fraction(a) * (Fraction(1, u0) - Fraction(1, u1)) for u0, u1, a in segs)

def clean_R2(segs):
    return sum(Fraction(1, u0) - Fraction(1, u1) for u0, u1, a in segs if a == 2)

def clean_B_iv(segs):
    return sum(iv.mpf(a) * iv.log(F_iv(u1) / F_iv(u0)) for u0, u1, a in segs)

def clean_iso_gain_iv(segs, c, d1, S_iv, w):
    c, d1, w = Fraction(c), Fraction(d1), Fraction(w)
    assert c >= 0 and d1 <= c and w >= 0
    R = clean_R(segs)
    tot = iv.mpf(0)
    for u0, u1, a in segs:
        lines = [(w/2, Fraction(0)), (-w/2, c)] if a == 1 else [(w, Fraction(0)), (Fraction(0), d1), (-w, 2*c)]
        pts = {u0, u1}
        for i in range(len(lines)):
            for j in range(i+1, len(lines)):
                if lines[i][0] != lines[j][0]:
                    u = (lines[j][1] - lines[i][1]) / (lines[i][0] - lines[j][0])
                    if u0 < u < u1:
                        pts.add(u)
        pts = sorted(pts)
        for xa, xb in zip(pts[:-1], pts[1:]):
            um = (xa + xb) / 2
            bm, bb = min(lines, key=lambda l: l[0]*um + l[1])
            tot += F_iv(bm)*iv.log(F_iv(xb)/F_iv(xa)) + F_iv(bb)*F_iv(Fraction(1, xa) - Fraction(1, xb))
    return (tot - S_iv * F_iv(w)) / F_iv(R)

def clean_O_p_iv(segs, p, ell):
    ell = Fraction(ell)
    R = clean_R(segs)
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
                q = e / pk
                if 1 < q < p:
                    pts.add(q)
                pk *= p
    pts = sorted(pts)
    tot = Fraction(0)
    for u0, u1 in zip(pts[:-1], pts[1:]):
        um = (u0 + u1) / 2
        a = [a_of((p**k)*um) for k in range(5)]
        du = Fraction(1, u0) - Fraction(1, u1)
        if a[0] == 2 and a[1] == 2:
            val = min(Fraction(0), (2 - (p+1)*ell)/p) + sum(-ell/(p**k) for k in range(2, 5) if a[k] == 2)
        elif a[0] == 2:
            bonus = sum(Fraction(1, p**k) for k in range(1, 5) if a[k] == 1)
            val = min(Fraction(0), -ell + bonus) + sum(-ell/(p**k) for k in range(1, 5) if a[k] == 2)
        elif a[1] == 2 and a[2] == 2:
            val = Fraction(1, p)*min(Fraction(0), (2 - (p+1)*ell)/p) + sum(-ell/(p**k) for k in (3, 4) if a[k] == 2)
        elif a[1] == 2:
            bonus = sum(Fraction(1, p**(k-1)) for k in range(2, 5) if a[k] == 1)
            val = Fraction(1, p)*min(Fraction(0), -ell + bonus) + sum(-ell/(p**k) for k in range(2, 5) if a[k] == 2)
        else:
            val = sum(-ell/(p**k) for k in range(2, 5) if a[k] == 2)
        tot += val * du
    return F_iv(tot / R)

data = json.loads((ROOT / "certified_nf.json").read_text())

# ==============================================================================
# 1. STEP 1: ALL 10 SPECIALIZED IMAGINARY QUADRATIC CUTOFFS
# ==============================================================================
s1 = data["Step1_Exact_Quad_Cutoffs"]
assert len(s1) == 10
for key, e in s1.items():
    segs = segs_from_json(e["segs"])
    m0 = e["m0"]
    w0, w1 = Fraction(e["w_m0"][0]), Fraction(e["w_m0"][1])
    g0 = clean_iso_gain_iv(segs, m0, m0 - 1, S_H0, w0)
    g1 = clean_iso_gain_iv(segs, m0, m0 - 1, S_H1, w1)
    Gm = (g0 + g1) / (2 * m0)
    assert abs(float(mp.mpf(Gm.a)) - e["Gm_lo"]) < 1e-12
    R2_R = F_iv(clean_R2(segs) / clean_R(segs))
    off_bc = iv.mpf(0) if m0 == 6 else R2_R / (30 if e["catalan_only"] else 15)
    margin = Gm - off_bc - iv.mpf(1) / 6
    assert abs(float(mp.mpf(margin.a)) - e["margin_lo"]) < 1e-12 and margin.a > 0
    Phi = clean_Phi_iv(segs)
    assert abs(float(mp.mpf(Phi.b)) - e["Phi_hi"]) < 1e-12

    # Check exact off-flag bad-prime lower bounds are dominated by certified lam2_hi, lam3_hi, lam7_hi
    fld = e["field"]
    if fld == "Q(i)":
        l2_min = (-clean_O_p_iv(segs, 2, Fraction(25, 12) if m0 == 5 else Fraction(23, 12))).b
        l3_min = (-clean_O_p_iv(segs, 3, Fraction(2, 3) if m0 == 5 else Fraction(1, 2))).b
    elif fld == "Q(sqrt(-2))":
        l2_min = (-clean_O_p_iv(segs, 2, Fraction(31, 12) if m0 == 5 else Fraction(29, 12))).b
        l3_min = (-clean_O_p_iv(segs, 3, Fraction(2, 3) if m0 == 5 else Fraction(1, 2))).b
    elif fld == "Q(zeta_3)":
        l2_min = (-clean_O_p_iv(segs, 2, Fraction(7, 6) if m0 == 5 else Fraction(1))).b
        l3_min = (-clean_O_p_iv(segs, 3, Fraction(13, 12) if m0 == 5 else Fraction(1))).b
    elif fld == "Q(sqrt(-7))":
        l2_min = (-clean_O_p_iv(segs, 2, Fraction(7, 6) if m0 == 5 else Fraction(1))).b
        l3_min = (-clean_O_p_iv(segs, 3, Fraction(2, 3) if m0 == 5 else Fraction(1, 2))).b
        l7_min = (-clean_iso_gain_iv(segs, 0, -(Fraction(7, 12) if m0 == 5 else Fraction(1, 2)), S_0, 0)).b
        assert e["lam7_hi"] >= float(mp.mpf(l7_min)) - 1e-12
    else:
        raise ValueError(fld)
    assert e["lam2_hi"] >= float(mp.mpf(l2_min)) - 1e-12
    assert e["lam3_hi"] >= float(mp.mpf(l3_min)) - 1e-12

    extra_rat = (S_H0 + clean_B_iv(segs) / 2) if fld == "Q(zeta_3)" else iv.mpf(0)
    lam7_t = iv.mpf(e["lam7_hi"]) * LOG7 if fld == "Q(sqrt(-7))" else iv.mpf(0)
    C_tot = LOG3/4 + LOG2/2 + Phi + extra_rat + iv.mpf(e["lam2_hi"])*LOG2 + iv.mpf(e["lam3_hi"])*LOG3 + lam7_t
    H2 = C_tot / (margin * LOG2)
    assert abs(float(mp.mpf(H2.b)) - e["H2_hi"]) < 1e-10
    assert int(mp.ceil(mp.mpf((2*H2).b))) == e["two_H2_int"]
    N_min = 3 if fld == "Q(zeta_3)" else 2
    assert int(mp.floor(mp.mpf((2*H2*LOG2 / iv.log(N_min)).b))) == e["n_max_nonunit"]
    assert int(mp.floor(mp.mpf((iv.mpf(2)**(2*H2/m0)).b))) == e["N_base_max_at_m0_int"]
print("cutoffs recomputed: all 10 rows of certified_nf.json agree")

print("ALL CUTOFF CHECKS IN verify_nf.py COMPLETED")
