#!/usr/bin/env python3
"""Skeptic's independent re-check of Psi_T at alpha=1067/250, by a method different from
both the paper's Lean recursion and the decimal verifier / author's Python (1/e^t Taylor).

Arithmetic: exact rationals for nu_j, x_j; then binary fixed point (integers scaled by
S = 2^BITS) with explicit floor / ceil (Python // on ints is exact floor).
exp: e^{-t}, t>0, by the ALTERNATING Taylor series evaluated directly (no inversion):
     for N >= t the terms a_n = t^n/n! are non-increasing for n >= N, so
     S_{N_odd} <= e^{-t} <= S_{N_even} for consecutive partial sums past that point.
     Terms are enclosed as integer intervals [al, ah] (al <= a_n*S <= ah).
log: log(1-z) = -sum_{h<=H} z^h/h - tail, 0 <= tail <= z^{H+1}/((H+1)(1-z)), done in exact
     Fraction arithmetic (no rounding at all).
Psi upper = -sum max(0,L_k)^2/k + (-2a) * (lower bound of E log), in exact Fractions.
"""
import sys
from fractions import Fraction as F
from math import comb

BITS = int(sys.argv[1]) if len(sys.argv) > 1 else 700
TMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 128
H = int(sys.argv[3]) if len(sys.argv) > 3 else 400
S = 1 << BITS
alpha = F(1067, 250)
c = F(3, 2) * alpha
labels = [F(1, 20), F(17, 20), F(2, 5), F(2, 5)]

def fl(q):  # floor(q*S)
    return (q.numerator * S) // q.denominator
def ce(q):
    return -((-q.numerator * S) // q.denominator)

def exp_neg(tl, th):
    """t in [tl/S, th/S], tl,th >= 0 integers (t*S scaled). Return integer enclosure
    [lo, hi] of e^{-t}*S, using lo from t=th and hi from t=tl (monotone)."""
    def alt(tint, want_lower):
        # enclose e^{-t} for t = tint/S exactly
        t_ceil_int = -((-tint) // S)  # ceil(t)
        al = ah = S  # a_0 = 1
        sl = sh = S  # partial sum S_0
        n = 0
        parts = []
        while True:
            n += 1
            # a_n = a_{n-1} * t / n ; enclosure
            al = (al * tint) // (S * n)
            ah = -((-(ah * tint)) // (S * n))
            if n % 2:
                sl, sh = sl - ah, sh - al
            else:
                sl, sh = sl + al, sh + ah
            # past N >= t terms are non-increasing; need also the next term tiny
            if n >= t_ceil_int + 2 and ah <= 1:
                # true sum S_n in [sl, sh]; e^{-t} between S_n and S_{n+1} = S_n -/+ a_{n+1},
                # |a_{n+1}| <= a_n <= ah/S
                if want_lower:
                    return sl - ah
                return sh + ah
    lo = alt(th, True)
    hi = alt(tl, False)
    return lo, hi

nu = []
for j in range(TMAX + 1):
    nu.append(sum(((1 - a * b) ** j for a in labels for b in labels), F(0)) / 16)
Ml, Mh = [], []
for j in range(TMAX + 1):
    x = c * (nu[j] - 1)  # exact, <= 0
    t = -x
    lo, hi = exp_neg(fl(t), ce(t))
    assert 0 < lo <= hi
    Ml.append(lo); Mh.append(hi)

L, U = [None], [None]
for k in range(1, TMAX + 1):
    lo = hi = 0
    for j in range(k + 1):
        b = comb(k, j)
        if j % 2 == 0:
            lo += b * Ml[j]; hi += b * Mh[j]
        else:
            lo -= b * Mh[j]; hi -= b * Ml[j]
    L.append(F(lo, S)); U.append(F(hi, S))

# log part, exact Fractions
Elo = F(0)
Ehi = F(0)
for a in labels:
    for b in labels:
        for d in labels:
            z = a * b * d
            s = F(0); p = F(1)
            for h in range(1, H + 1):
                p *= z; s += p / h
            p *= z
            Elo += -(s + p / ((H + 1) * (1 - z)))
            Ehi += -s
Elo /= 64; Ehi /= 64
Whi = -2 * alpha * Elo
Wlo = -2 * alpha * Ehi

def show(q, n=40):
    # print q to n digits (truncated toward -inf), exact integer arithmetic
    sgn = '-' if q < 0 else ''
    q = abs(q)
    i = q.numerator * 10 ** n // q.denominator
    s = str(i).rjust(n + 1, '0')
    return sgn + s[:-n] + '.' + s[-n:]

print('BITS', BITS, 'TMAX', TMAX, 'H', H)
print('max mu width', float(max(U[k] - L[k] for k in range(1, TMAX + 1))))
print('min L_k', float(min(L[k] for k in range(1, TMAX + 1))))
print('W in [', show(Wlo), ',', show(Whi), ']')
for T in (64, 128, 256, 512):
    if T > TMAX:
        continue
    slo = sum((max(F(0), L[k]) ** 2 / k for k in range(1, T + 1)), F(0))
    shi = sum((U[k] ** 2 / k for k in range(1, T + 1)), F(0))
    Phi = -slo + Whi
    Plo = -shi + Wlo
    print('T=%d site in [%s, %s]' % (T, show(-shi), show(-slo)))
    print('     Psi in [%s, %s]   Psi_hi <= -1/100000: %s' % (show(Plo), show(Phi), Phi <= F(-1, 100000)))
    if T == 128:
        Uv = F('-0.0000112025452384297593015926085842795159475027367079985881301794595385549430179127155346726051180097588813768738173404638685538355')
        print('     verifier U in my enclosure:', Plo <= Uv, ' U - my Psi_hi =', float(Uv - Phi), ' U - my Psi_lo =', float(Uv - Plo))
