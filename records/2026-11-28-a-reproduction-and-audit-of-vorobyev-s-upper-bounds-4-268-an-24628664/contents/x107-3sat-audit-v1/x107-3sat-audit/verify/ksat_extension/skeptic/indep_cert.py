"""Skeptic's independent two-sided enclosure of Psi^(k)_T for a finite coin law.
Written from main.tex (Sections 5-6), not from ksat_extension/certify_k.py.
Stdlib only, integer arithmetic.

Exp enclosure: the paper's recursion I_0(x) = [max(0,1+x), 1/(1-x)], I_{t+1}(x) = sq(I_t(x/2))
with outward rounding on grid 2^-P (different from the agent's Taylor method).
nu_j exact (integers over a common denominator), x_j rounded outward to the grid.
Log: lower and upper rational bounds on -log(1-z):
   S_H(z) <= -log(1-z) <= S_H(z) + z^{H+1}/((H+1)(1-z)).
Outputs: rigorous interval [Psi_lo, Psi_hi] (Psi_hi is the certificate side).
usage: python3 -I indep_cert.py k alpha T atoms(comma, a/b) [weights comma] [P] [S]
"""
import sys
from fractions import Fraction as F
from math import comb
sys.set_int_max_str_digits(0)


def law_power(atoms, weights, m):
    d = {F(1): F(1)}
    for _ in range(m):
        nd = {}
        for v, p in d.items():
            for r, q in zip(atoms, weights):
                nd[v * r] = nd.get(v * r, F(0)) + p * q
        d = nd
    return d


def fl(a, b):
    return a // b


def ce(a, b):
    return -((-a) // b)


def exp_iv(X, P, S):
    """X integer, x = X/2^P <= 0.  Return (lo, hi) integers on grid 2^-P with lo<=2^P e^x<=hi.
    Uses I_S(x): start at x/2^S (exact on grid 2^-(P+S)), then S squarings on grid 2^-P."""
    G = 1 << P
    # y = X / 2^(P+S); lower 1+y, upper 1/(1-y), both on grid 2^-P
    den = 1 << (P + S)
    lo = max(0, fl((den + X) * G, den))          # floor((1+y) 2^P)
    hi = ce(G * den, den - X)                     # ceil(2^P/(1-y)), y<=0 so den-X>0
    for _ in range(S):
        lo = fl(lo * lo, G)
        hi = ce(hi * hi, G)
    return lo, hi


def run(k, alpha, T, atoms, weights, P, S, H=200):
    assert sum(weights) == 1
    G = 1 << P
    c = F(k) * alpha / 2
    dist = law_power(atoms, weights, k - 1)
    vals = [(1 - v, p) for v, p in dist.items()]
    # common denominators
    lows, highs = [], []
    pw = [F(1)] * len(vals)
    for j in range(T + 1):
        nu = sum((p * w for (x, p), w in zip(vals, pw)), F(0))
        pw = [w * x for (x, _), w in zip(vals, pw)]
        xj = c * (nu - 1)
        assert xj <= 0
        Xlo = fl(xj.numerator * G, xj.denominator)
        Xhi = min(0, ce(xj.numerator * G, xj.denominator))
        lows.append(exp_iv(Xlo, P, S)[0])
        highs.append(exp_iv(Xhi, P, S)[1])
    Vhi = F(0)   # upper bound on -sum mu^2/t
    Vlo = F(0)   # lower bound
    negL = 0
    maxw = F(0)
    for t in range(1, T + 1):
        L = 0
        U = 0
        for j in range(t + 1):
            cf = comb(t, j)
            if j & 1:
                L -= cf * highs[j]
                U -= cf * lows[j]
            else:
                L += cf * lows[j]
                U += cf * highs[j]
        if L <= 0:
            negL += 1
        Lq = F(max(L, 0), G)
        Uq = F(U, G)
        assert Uq >= 0
        Vhi -= Lq * Lq / t
        Vlo -= Uq * Uq / t
        maxw = max(maxw, Uq - Lq)
    dk = law_power(atoms, weights, k)
    Wlo = F(0)
    Whi = F(0)
    for z, p in dk.items():
        s = F(0)
        zp = F(1)
        for h in range(1, H + 1):
            zp *= z
            s += zp / h
        Wlo += p * s
        Whi += p * (s + zp * z / ((H + 1) * (1 - z)))
    Wlo *= (k - 1) * alpha
    Whi *= (k - 1) * alpha
    return Vlo + Wlo, Vhi + Whi, Vhi, Whi, negL, maxw


if __name__ == "__main__":
    k = int(sys.argv[1]); alpha = F(sys.argv[2]); T = int(sys.argv[3])
    atoms = [F(a) for a in sys.argv[4].split(",")]
    if len(sys.argv) > 5 and sys.argv[5] != "-":
        weights = [F(w) for w in sys.argv[5].split(",")]
    else:
        weights = [F(1, len(atoms))] * len(atoms)
    P = int(sys.argv[6]) if len(sys.argv) > 6 else 2000
    S = int(sys.argv[7]) if len(sys.argv) > 7 else 800
    lo, hi, V, W, negL, maxw = run(k, alpha, T, atoms, weights, P, S)
    print("k=%d alpha=%s T=%d P=%d S=%d" % (k, alpha, T, P, S))
    print("site_upper %.16e  corr_upper %.16e" % (float(V), float(W)))
    print("Psi in [%.12e, %.12e]  width %.3e" % (float(lo), float(hi), float(hi - lo)))
    print("certified_negative", hi < 0, " num L_t<=0:", negL, " max mu width %.3e" % float(maxw))
    print("hi_dyadic_ceil_2^-100 %d/2^100" % ce(hi.numerator * 2**100, hi.denominator))
