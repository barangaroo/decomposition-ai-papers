"""Coarse scan of Psi_v2(alpha) (rigorous enclosure midpoints printed as estimates)."""
import sys, time
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
from psi_v2 import check, m_exact, nu_exact, site_lower, correction_upper

W = int(sys.argv[1])
alphas = sys.argv[2:]
P, R, rep = check()
D = 192
m = m_exact(D + 2)
nu = nu_exact(D, m)
fin, tail = correction_upper(5000)
CU = fin + tail
for a in alphas:
    t = time.time()
    al = Fraction(a)
    sl, SL, SU, mw = site_lower(al, P, nu, W)
    print(a, "psi_upper=%.9e" % float(-sl + 2 * al * CU), "Swidth_bits=%d" % (mw.bit_length() - W),
          "t=%.1f" % (time.time() - t), flush=True)
