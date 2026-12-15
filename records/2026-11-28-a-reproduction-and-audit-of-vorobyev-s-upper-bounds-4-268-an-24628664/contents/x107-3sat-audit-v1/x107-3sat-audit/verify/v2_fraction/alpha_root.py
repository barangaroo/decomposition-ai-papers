"""Locate the alpha where Psi_v2(alpha) = 0 for this rho and this P.
Uses the rigorous enclosures of psi_v2.py at each rational alpha; bisection on decimal grid.
Output: rigorous bracket [pos, neg] with PSI_LOWER(pos) > 0 and PSI_UPPER(neg) < 0 (Psi decreasing in alpha here),
plus a secant (estimate) for the root."""
import sys
from fractions import Fraction
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from psi_v2 import check, m_exact, nu_exact, site_lower, correction_upper, correction_lower

W, Nc = 1600, 40000
P, R, rep = check()
assert rep["deriv_identity_exact"] and rep["P0_is_zero"]
D = len(P) - 1
m = m_exact(D + 2)
nu = nu_exact(D, m)
fin, tail = correction_upper(Nc)
CU = fin + tail
CL = correction_lower(Nc)
one2 = 1 << (2 * W)


def psi(alpha):
    sl, SL, SU, _ = site_lower(alpha, P, nu, W)
    su = Fraction(0)
    for h in range(1, D + 1):
        c, lo, hi = P[h], SL[h], SU[h]
        if c >= 0:
            sq = max(lo * lo, hi * hi)
        else:
            sq = 0 if lo <= 0 <= hi else min(lo * lo, hi * hi)
        su += c * Fraction(sq, one2)
    return -sl + 2 * alpha * CU, -su + 2 * alpha * CL


# Psi decreases in alpha (larger alpha = easier unsat). pos: PSI_LOWER>0 ; neg: PSI_UPPER<0
pos = Fraction(42667, 10 ** 4)
neg = Fraction(4266785, 10 ** 6)
pu, pl = psi(pos); assert pl > 0, float(pl)
pu, pl = psi(neg); assert pu < 0, float(pu)
step = Fraction(1, 10 ** 12)
while neg - pos > step:
    mid = Fraction(round((pos + neg) / 2 / step)) * step
    if mid in (pos, neg):
        break
    pu, pl = psi(mid)
    print("alpha", mid, "psi in [%.6e, %.6e]" % (float(pl), float(pu)), flush=True)
    if pu < 0:
        neg = mid
    elif pl > 0:
        pos = mid
    else:
        print("undecided at", mid, flush=True)
        break
a_u, a_l = psi(pos)
b_u, b_l = psi(neg)
print("RIGOROUS: PSI_LOWER(%s)=%.6e > 0 ; PSI_UPPER(%s)=%.6e < 0" % (pos, float(a_l), neg, float(b_u)))
fa = (a_u + a_l) / 2
fb = (b_u + b_l) / 2
root = pos - fa * (neg - pos) / (fb - fa)
print("ESTIMATE root alpha* ~ %.13f" % float(root))
print("ESTIMATE dPsi/dalpha ~ %.6e" % float((fb - fa) / (neg - pos)))
