#!/usr/bin/env python3
"""Skeptic: compute the paper's/Lean's rational V + W exactly (Fraction / int floor),
mirroring SatUpper/GridExponential.bounds (scale 2^320, depth 160), the outward rounding to
2^160 (NumericalMoments.bounds), L_k, V and lambda/W as in main.tex Sec 6.
This removes the decimal verifier's 'estimate' label on V + W_paper."""
from fractions import Fraction as F
from math import comb, floor, ceil

alpha = F(1067, 250)
labels = [F(1, 20), F(17, 20), F(2, 5), F(2, 5)]
T = 128

def lowg(s, x):
    return F(floor(x * s), s)
def upg(s, x):
    return -lowg(s, -x)

def bounds(s, n, x):
    if n == 0:
        return (max(F(0), 1 + x), 1 / (1 - x))
    l, u = bounds(s, n - 1, x / 2)
    return (lowg(s, l * l), upg(s, u * u))

lo, hi = [], []
for j in range(T + 1):
    nu = sum(((1 - a * b) ** j for a in labels for b in labels), F(0)) / 16
    x = F(3, 2) * alpha * (nu - 1)
    assert x < 2 ** 160
    l, u = bounds(2 ** 320, 160, x)
    lo.append(lowg(2 ** 160, l)); hi.append(upg(2 ** 160, u))
V = F(0)
for k in range(1, T + 1):
    Lk = sum((comb(k, j) * lo[j] if j % 2 == 0 else -comb(k, j) * hi[j]) for j in range(k + 1))
    V -= max(F(0), Lk) ** 2 / k
def lam(z):
    return -sum((z ** h / h for h in range(1, 33)), F(0)) - z ** 33 / (1 - z)
W = -2 * alpha / 64 * sum((lam(a * b * c) for a in labels for b in labels for c in labels), F(0))
print('V   =', float(V))
print('W   =', float(W))
print('V+W =', float(V + W))
print('V+W <= -1/100000 :', V + W <= F(-1, 100000), ' margin', float(F(-1, 100000) - (V + W)))
Vexact = F('-0.7611927541550103062847802591964738890603')  # skeptic indep_int.py, 40 digits
print('V - V_true(approx 1e-40)', float(V - Vexact))
