#!/usr/bin/env python3
"""Generic certifier for the height bounds of Proposition 4 (the proof in Section 5 of the paper).

Shares no code with certify_nf.py (it uses exactlib.py for Phi only). Every local constant at the bad places is DERIVED here from the
written local analysis (Lemma 4.2 of the paper), using only
  - the ramification index e and different exponent delta of K_w / Q_p        (Lemma 4.1 of the paper)
  - v(d log T) >= -delta - 1/e if w | T, >= -delta if T is a w-unit           (Lemma 4.1 of the paper)
  - the cover C_6: U^6 = -B/C, U^6 - 1 = -A/C, flags at the sixth roots of unity
and the cruder isolated-frequency gains of [Pul26, (2.3)] (the paper's (2.2)) (no two-frequency pairing), so the
cutoffs below are upper bounds at least as large as certify_nf.py's. The run asserts that every
exhaustive search in logs/searches.log reaches the bound computed here.

Phi(a) (field independent) is computed here with exactlib.py (shared with verify_nf.py, not with certify_nf.py)
and compared with the value in certified_nf.json. The searched bounds are read from logs/searches.log.
Refuses python -O.
"""
import json, os, sys
from fractions import Fraction as Fr
if not __debug__:
    raise SystemExit("REFUSED: local_nf.py must not run under python -O")
from mpmath import iv, mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exactlib as el
iv.dps = 35
mp.dps = 35
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = json.load(open(os.path.join(HERE, "certified_nf.json")))["Step1_Exact_Quad_Cutoffs"]

def I(q):
    q = Fr(q); return iv.mpf(q.numerator) / iv.mpf(q.denominator)
L2, L3, L7 = iv.log(iv.mpf(2)), iv.log(iv.mpf(3)), iv.log(iv.mpf(7))
LOGP = {2: L2, 3: L3, 7: L7}
SH0 = iv.log(iv.mpf(2) / iv.sqrt(iv.mpf(3))) / 2
SH1 = SH0 + L3 / 2

# ---------- isolated gains  g = (1/R)[ int_{a=1} min(wu/2, c-wu/2) dR + int_{a=2} min(wu, d, 2c-wu) dR - S w ]
def piece(u0, u1, slope, const):          # int_{u0}^{u1} (slope*u + const) du/u^2
    return I(slope) * iv.log(I(u1) / I(u0)) + I(const) * I(Fr(1, 1) / u0 - Fr(1, 1) / u1)

def int_min(u0, u1, lines):               # exact integral of a min of affine functions of u
    cuts = {u0, u1}
    for i, (m1, b1) in enumerate(lines):
        for m2, b2 in lines[i + 1:]:
            if m1 != m2:
                x = (b2 - b1) / (m1 - m2)
                if u0 < x < u1: cuts.add(x)
    cuts = sorted(cuts); tot = iv.mpf(0)
    for a, b in zip(cuts, cuts[1:]):
        mid = (a + b) / 2
        m, k = min(lines, key=lambda l: l[0] * mid + l[1])
        tot += piece(a, b, m, k)
    return tot

def Rm(segs): return sum(Fr(a) * (Fr(1) / u0 - Fr(1) / u1) for u0, u1, a in segs)
def R2(segs): return sum((Fr(1) / u0 - Fr(1) / u1) for u0, u1, a in segs if a == 2)
def Bm(segs): return sum(I(a) * iv.log(I(u1) / I(u0)) for u0, u1, a in segs)

def gain(segs, c, d, S, w):
    c, d, w = Fr(c), Fr(d), Fr(w)
    assert c >= 0 and d <= c and w >= 0
    tot = iv.mpf(0)
    for u0, u1, a in segs:
        if a == 1: tot += int_min(u0, u1, [(w / 2, Fr(0)), (-w / 2, c)])
        else:      tot += int_min(u0, u1, [(w, Fr(0)), (Fr(0), d), (-w, 2 * c)])
    return (tot - S * I(w)) / I(Rm(segs))

def best_gain(segs, c, d, S):             # any w >= 0 gives a valid lower bound; search a rational grid
    if c <= 0: return gain(segs, 0, min(d, 0), S, 0)
    best = None
    top = 4 * Fr(c)
    for k in range(0, 161):
        g = gain(segs, c, d, S, top * k / 160)
        if best is None or g.a > best.a: best = g
    return best

# ---------- local data (Lemma 4.2, Table 3).  (e, delta, residue char, residue field size)
FIELDS = {
    "Q(i)":        {2: [(2, Fr(1), 2)],              3: [(1, Fr(0), 9)]},
    "Q(sqrt(-2))": {2: [(2, Fr(3, 2), 2)],           3: [(1, Fr(0), 3)]},
    "Q(sqrt(-7))": {2: [(1, Fr(0), 2)], 3: [(1, Fr(0), 9)], 7: [(2, Fr(1, 2), 7)]},
    "Q(zeta_3)":   {2: [(1, Fr(0), 4)],              3: [(2, Fr(1, 2), 3)]},
}
V6 = {2: Fr(1), 3: Fr(1), 7: Fr(0)}       # v_p(6)

def chart(p, vdU):                        # v(ds) from v(dU) in an integral chart (proof of Lemma 4.2, "Charts")
    if p == 3: return min(Fr(-1, 2), vdU + Fr(1, 2))   # [P1, eq. (F4chart)], rho = sqrt(-3)
    return min(Fr(0), vdU)                              # p = 2, 7: rho unit, d zeta integral

def local_lambda(segs, p, e, delta, q, m0, Gm, R2R):
    """Upper bound for the loss lambda_w (units of log p) at a place w | p; e, delta, residue size q."""
    lam = iv.mpf(-10**9)
    # (i) w | B or C, M = ord_w >= m0: v(U) = M/(6e), v(dlog U) >= -delta - 1/e - v(6)
    ell = Fr(0)
    for M in range(m0, 6 * e * (m0 + 8)):
        vdU = Fr(M, 6 * e) - delta - Fr(1, e) - V6[p]
        ell = max(ell, -chart(p, vdU))
    # (ii) w does not divide ABC: possible only if the residue field has two units summing to a unit
    if q > 2:
        vdU = -delta - V6[p]
        ell = max(ell, -chart(p, vdU))
    lam = max(lam, I(ell) * R2R, key=lambda z: z.b)          # isolated zero-weight test: g >= -ell*R2/R
    # (iii) w | A, M = ord_w(A) >= m0: contact on all six roots
    def contacts(M):
        b = Fr(M, e)                                          # v(A/C)
        if p == 2:
            assert b > 2
            c = b - 1; dl = min(-delta - Fr(1, e), -delta, Fr(-1))
            return [(c, c + dl, SH0), (c, c + dl, SH1)], c
        if p == 3:
            assert b >= Fr(3, 2)                                 # [P1, Lemma 6.3 (Cube roots near a sign)]
            cs, cl = b - Fr(3, 2), b - Fr(1, 2)
            return [(cs, cs - 1, SH0), (cl, cl - 1, SH1)], cs
        c = b; dl = -delta - Fr(1, e)                           # tame p >= 5
        return [(c, c + dl, SH0), (c, c + dl, SH1)], c
    Delta = {2: max(Fr(1), delta + Fr(1, e)), 3: Fr(1)}.get(p, delta + Fr(1, e))
    M = m0
    while True:
        cl, cmin = contacts(M)
        avg = (best_gain(segs, *cl[0]) + best_gain(segs, *cl[1])) / 2
        lam = max(lam, Gm * I(Fr(M, e)) - avg, key=lambda z: z.b)
        if cmin >= Delta * m0: break                            # tail: gain >= c_type * Gm-rate by scaling
        M += 1
    tail = Gm * I(Fr(M, e) - cmin)                              # for all larger M, deficit <= Gm*(M/e - c_min)
    return max(lam, tail, key=lambda z: z.b)

SEARCHED = {}   # H_N actually searched, from logs/searches.log
logp = os.path.join(HERE, "..", "logs", "searches.log")
for line in open(logp):
    if line.startswith("mode="):
        kv = dict(t.split("=", 1) for t in line.split() if "=" in t)
        SEARCHED[(kv["mode"], kv["ring"])] = int(kv["H_N"])
RING = {"Q(i)": "qi", "Q(sqrt(-2))": "q2", "Q(sqrt(-7))": "q7", "Q(zeta_3)": "q3"}

ok = True
for key, ent in DATA.items():
    fld, m0, cat = ent["field"], ent["m0"], ent["catalan_only"]
    if fld == "Q(zeta_3)" and m0 == 5: continue           # not used by any stated theorem
    if m0 == 5 and not cat: continue                        # m0 = 5 Beal/FLT rows are not used
    segs = [(Fr(a), Fr(b), int(c)) for a, b, c in ent["segs"]]
    R2R = I(R2(segs)) / I(Rm(segs))
    g0 = best_gain(segs, m0, m0 - 1, SH0); g1 = best_gain(segs, m0, m0 - 1, SH1)
    Gm = (g0 + g1) / (2 * m0)
    off = iv.mpf(0) if m0 == 6 else R2R * I(Fr(1, 6)) / (5 if cat else Fr(5, 2))   # p >= 5 unramified, M = 5
    margin = Gm - off - iv.mpf(1) / 6
    assert margin.a > 0, key
    ph = el.Phi(segs); Phi = ph.iv() if hasattr(ph, "iv") else ph
    assert abs(float(mp.mpf(Phi.b)) - ent["Phi_hi"]) < 1e-9, (key, Phi, ent["Phi_hi"])
    C = L3 / 4 + L2 / 2 + Phi
    if fld == "Q(zeta_3)": C += SH0 + Bm(segs) / 2         # [P4, Prop. 3.4] for possible rational marks
    for p, places in FIELDS[fld].items():
        lp = max((local_lambda(segs, p, e, dl, q, m0, Gm, R2R) for e, dl, q in places), key=lambda z: z.b)
        lp = max(lp, iv.mpf(0), key=lambda z: z.b)
        C += lp * LOGP[p]
    H2 = C / (margin * L2)
    need = int(mp.ceil((2 * H2).b))
    mode = "catalan" if (cat and fld != "Q(zeta_3)") else "beal"
    got = SEARCHED.get((mode, RING[fld]))
    flag = "OK" if got is not None and got >= need else "SEARCH TOO SHORT"
    if flag != "OK": ok = False
    print(f"[local_nf] {key:22s} 2*H2 <= {float(mp.mpf((2*H2).b)):8.3f} -> need H_N >= {need:4d}; "
          f"certify_nf: {ent['two_H2_int']:4d}; searched {mode} {got}: {flag}", flush=True)
assert ok, "a search does not reach the independent bound"
print("[local_nf] ALL INDEPENDENT CUTOFFS COVERED BY THE SEARCHES")
