#!/usr/bin/env python3
"""Upper bound (directed-rounding decimal) on the paper's W = -(2a/64) sum lambda(r_i r_j r_l),
lambda(z) = -sum_{h=1}^{32} z^h/h - z^33/(1-z), i.e. the logarithm enclosure used in the
Lean statement V + W <= -1/100000 (main.tex Sec. 6.2). Also a lower bound, to show W exactly."""
import decimal
from decimal import Decimal as D, Context, ROUND_FLOOR, ROUND_CEILING, Inexact, Rounded
decimal.getcontext().traps[Inexact] = True
decimal.getcontext().traps[Rounded] = True
P = 130
DF = Context(prec=P, rounding=ROUND_FLOOR); DC = Context(prec=P, rounding=ROUND_CEILING)
R = [D("0.05"), D("0.85"), D("0.4"), D("0.4")]
def neg_lambda(z, C):          # -lambda(z) = sum z^h/h + z^33/(1-z), rounded in direction of C
    s = D(0); p = D(1)
    for h in range(1, 33):
        p = C.multiply(p, z); s = C.add(s, C.divide(p, D(h)))
    p = C.multiply(p, z)
    return C.add(s, C.divide(p, D(1) - z))
Shi = D(0); Slo = D(0)
for a in R:
    for b in R:
        for c in R:
            z = a * b * c
            Shi = DC.add(Shi, neg_lambda(z, DC)); Slo = DF.add(Slo, neg_lambda(z, DF))
Whi = DC.multiply(DC.divide(D("8.536"), D(64)), Shi)
Wlo = DF.multiply(DF.divide(D("8.536"), D(64)), Slo)
print("paper W in [", format(Wlo, ".30e"), ",", format(Whi, ".30e"), "]")
