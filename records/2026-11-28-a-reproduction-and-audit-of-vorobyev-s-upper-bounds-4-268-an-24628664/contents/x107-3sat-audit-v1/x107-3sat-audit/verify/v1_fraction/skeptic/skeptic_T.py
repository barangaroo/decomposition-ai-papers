#!/usr/bin/env python3
"""Skeptic's independent check (written from main.tex Sec 5-6, not from the verifier's code).

Part A: the Section 6 recipe, rewritten independently (different loop structure, W computed
        from the 10 distinct multisets with multiplicities). Must reproduce V, W exactly.
Part B: a RIGOROUS two-sided bracket of Psi_128(alpha) by a different method:
        exp via integer fixed-point Taylor series with directed rounding and a proved remainder,
        log(1-z) via 400-term series with two-sided tail [z^{H+1}/(H+1), z^{H+1}/((H+1)(1-z))].
        Site part: mu_k in [Lk, Uk]; mu_k >= 0 (Sec 5.2) so mu_k^2 in [max(0,Lk)^2, Uk^2].
Part C: rigorous sign of Psi_128 at two alphas bracketing the claimed alpha*.
Run: python3 -I skeptic_check.py
"""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
from collections import Counter
import json, sys

R4 = [F(1, 20), F(17, 20), F(2, 5), F(2, 5)]

# ---------------- Part A: recipe ----------------
def floorF(q):
    return q.numerator // q.denominator

def Dn(z, s): return F(floorF(z * s), s)
def Up(z, s): return -Dn(-z, s)

def nu(j):
    tot = F(0)
    for a in R4:
        for b in R4:
            tot += (1 - a * b) ** j
    return tot / 16

def recipe(alpha):
    s, s2 = 2 ** 320, 2 ** 160
    lo, hi = [], []
    for j in range(TT+1):
        x = F(3, 2) * alpha * (nu(j) - 1)
        y = x / 2 ** 160
        assert y < 1
        l, u = max(F(0), 1 + y), 1 / (1 - y)
        for _ in range(160):
            l = Dn(l * l, s); u = Up(u * u, s)
        lo.append(Dn(l, s2)); hi.append(Up(u, s2))
    V = F(0)
    for k in range(1, TT+1):
        Lk = sum((comb(k, j) * lo[j] if j % 2 == 0 else -comb(k, j) * hi[j]) for j in range(k + 1))
        V -= max(F(0), Lk) ** 2 / k
    # W from distinct multisets, multiplicity = number of ordered label-triples
    cnt = Counter()
    for a in R4:
        for b in R4:
            for c in R4:
                cnt[a * b * c] += 1
    assert sum(cnt.values()) == 64
    def lam(z):
        t = F(0); p = F(1)
        for h in range(1, 33):
            p *= z; t -= p / h
        return t - p * z / (1 - z)
    W = -(2 * alpha / 64) * sum(m * lam(z) for z, m in cnt.items())
    return V, W, lo, hi

# ---------------- Part B: rigorous bracket with a different exp ----------------
P = 1400  # fixed-point bits

def exp_pos_bracket(Ynum_lo, Ynum_hi):
    """y in [Ynum_lo, Ynum_hi]/2^P, 0 <= y <= 7. Return integers (A,B) with A/2^P <= e^y_lo, e^y_hi <= B/2^P."""
    one = 1 << P
    # lower: truncated Taylor sum of floors at y_lo (all terms >= 0, floor rounds down)
    t = one; s = one; n = 0
    while True:
        n += 1
        t = (t * Ynum_lo) // (n << P)
        if t == 0: break
        s += t
    A = s
    # upper at y_hi: ceil terms for n <= N, then remainder <= t_{N+1}/(1 - y/(N+2)), N large
    N = 700
    t = one; s = one
    for n in range(1, N + 2):
        t = -((-(t * Ynum_hi)) // (n << P))  # ceil
        if n <= N: s += t
    # t is now an upper bound for y^{N+1}/(N+1)! * 2^P; tail sum <= t * 1/(1 - y/(N+2)) <= 2t (y <= 7)
    B = s + 2 * t + 1
    return A, B

def rig_bracket(alpha):
    one = 1 << P
    Ml, Mu = [], []
    for j in range(TT+1):
        x = F(3, 2) * alpha * (nu(j) - 1)   # x <= 0
        y = -x
        assert 0 <= y <= 7
        ylo = floorF(y * one); yhi = -floorF(-y * one)
        A, B = exp_pos_bracket(ylo, yhi)        # A <= e^y*2^P <= B (exp increasing)
        # e^x = 1/e^y in [2^P/B, 2^P/A]
        # round outward to the grid 2^-P: floor(2^2P/B)/2^P <= 2^P/B, ceil(2^2P/A)/2^P >= 2^P/A
        Ml.append(F((one * one) // B, one)); Mu.append(F(-((-(one * one)) // A), one))
    site_hi = F(0); site_lo = F(0); minL = None; maxw = F(0)
    for k in range(1, TT+1):
        Lk = F(0); Uk = F(0)
        for j in range(k + 1):
            c = comb(k, j) * (-1) ** j
            if c >= 0: Lk += c * Ml[j]; Uk += c * Mu[j]
            else:      Lk += c * Mu[j]; Uk += c * Ml[j]
        minL = Lk if minL is None or Lk < minL else minL
        maxw = max(maxw, Uk - Lk)
        assert Uk >= 0
        site_hi -= max(F(0), Lk) ** 2 / k
        site_lo -= Uk ** 2 / k
    # clause part: -2 alpha E log(1-z); log(1-z) = -S_H - tail, tail in [z^{H+1}/(H+1), z^{H+1}/((H+1)(1-z))]
    H = 400
    cnt = Counter(a * b * c for a in R4 for b in R4 for c in R4)
    Elog_lo = F(0); Elog_hi = F(0)
    for z, m in cnt.items():
        SH = sum(z ** h / h for h in range(1, H + 1))
        tlo = z ** (H + 1) / (H + 1)
        thi = tlo / (1 - z)
        Elog_hi += m * (-SH - tlo)
        Elog_lo += m * (-SH - thi)
    Elog_lo /= 64; Elog_hi /= 64
    cl_lo = -2 * alpha * Elog_hi
    cl_hi = -2 * alpha * Elog_lo
    return dict(site_lo=site_lo, site_hi=site_hi, cl_lo=cl_lo, cl_hi=cl_hi,
                psi_lo=site_lo + cl_lo, psi_hi=site_hi + cl_hi, minL=minL, maxw_mu=maxw)

def dec(q, n=30):
    from decimal import Decimal, getcontext
    getcontext().prec = n + 10
    return str(Decimal(q.numerator) / Decimal(q.denominator))

if False:
    a0 = F(1067, 250)
    out = {}
    ref = json.load(open(sys.argv[1])) if len(sys.argv) > 1 else None
    V, W, lo, hi = recipe(a0)
    out["A_V"] = dec(V, 40); out["A_W"] = dec(W, 40); out["A_VW"] = dec(V + W, 40)
    out["A_VW_le_-1e-5"] = V + W <= F(-1, 100000)
    if ref:
        Vr = F(int(ref["V_num"]), int(ref["V_den"])); Wr = F(int(ref["W_num"]), int(ref["W_den"]))
        out["A_V_equals_verifier_exactly"] = (V == Vr)
        out["A_W_equals_verifier_exactly"] = (W == Wr)
    b = rig_bracket(a0)
    for k_ in ("site_lo", "site_hi", "cl_lo", "cl_hi", "psi_lo", "psi_hi", "minL", "maxw_mu"):
        out["B_" + k_] = dec(b[k_], 40)
    out["B_psi_width"] = dec(b["psi_hi"] - b["psi_lo"], 10)
    out["B_recipe_upper_minus_rig_psi_hi"] = dec(V + W - b["psi_hi"], 15)
    # Part C: rigorous sign change around claimed alpha* = 4.267875422569
    for name, a in (("C_lo", F(4267875, 1000000)), ("C_hi", F(4267876, 1000000))):
        bb = rig_bracket(a)
        out[name + "_alpha"] = str(a)
        out[name + "_psi_lo"] = dec(bb["psi_lo"], 20); out[name + "_psi_hi"] = dec(bb["psi_hi"], 20)
    for k_, v in out.items():
        print(k_, v)
    json.dump(out, open("skeptic_result.json", "w"), indent=1)

for TT in (96, 160):
    b = rig_bracket(F(1067, 250))
    print("T", TT, "psi_lo", dec(b["psi_lo"], 15), "psi_hi", dec(b["psi_hi"], 15))
