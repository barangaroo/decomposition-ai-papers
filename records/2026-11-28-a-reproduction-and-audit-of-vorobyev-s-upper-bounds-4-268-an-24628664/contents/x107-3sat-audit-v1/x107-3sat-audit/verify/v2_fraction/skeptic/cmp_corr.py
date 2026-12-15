import sys
sys.path.insert(0, "<deposit>/verify/v2_fraction")
sys.path.insert(0, "<deposit>/verify/v2_fraction/skeptic")
from fractions import Fraction
import psi_v2, skeptic_psi
N=20000
f,t = psi_v2.correction_upper(N)
lo,hi,tt = skeptic_psi.correction(N)
print("theirs finite", float(f), "tail", float(t))
print("mine finite_hi", float(hi-tt), "tail", float(tt))
print("diff finite (mine-theirs)", float(hi-tt-f), "diff tail", float(tt-t))
print("their lower", float(psi_v2.correction_lower(N)-lo))
