"""ESTIMATE ONLY. Skeptic's own implementation of Psi_T (eq:psi of main.tex) for the v1 law,
written from the paper, not from referee or author code. Decimal prec 200; T=128 alternating
sum loses ~log10(C(128,64)) ~ 37 digits. Zero located by bisection (not linear interpolation)."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from math import comb
getcontext().prec = 200
law = {F(1,20):F(1,4), F(2,5):F(1,2), F(17,20):F(1,4)}
def dec(q): return D(q.numerator)/D(q.denominator)
def psi(alpha, T=128):
    a = dec(alpha)
    nu = [sum(p*p2*(1-r*r2)**j for r,p in law.items() for r2,p2 in law.items()) for j in range(T+1)]
    M = [(D(3)*a/2*(dec(v)-1)).exp() for v in nu]
    s = D(0)
    for k in range(1,T+1):
        mu = sum((-1)**j*comb(k,j)*M[j] for j in range(k+1))
        s -= mu*mu/k
    corr = sum(dec(p1*p2*p3)*(1-dec(r1*r2*r3)).ln() for r1,p1 in law.items() for r2,p2 in law.items() for r3,p3 in law.items())
    return s - 2*a*corr
print("Psi_128(4.268) =", "%.10e" % float(psi(F(1067,250))))
lo, hi = F(42670,10000), F(42690,10000)
for _ in range(25):
    mid = (lo+hi)/2
    if psi(mid) > 0: lo = mid
    else: hi = mid
print("zero of Psi_128 in [%.7f, %.7f]" % (float(lo), float(hi)))
