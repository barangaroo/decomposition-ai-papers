import sys
sys.path.insert(0, "<deposit>/verify/v2_fraction")
sys.path.insert(0, "<deposit>/verify/v2_fraction/skeptic")
from fractions import Fraction
import psi_v2, skeptic_psi, load_poly
a = skeptic_psi.moments(194); b = psi_v2.m_exact(194)
print("moments equal", a == b)
u = psi_v2.u_exact(196)
print("Lean multiplier form equal", all(a[h] == u[h]*Fraction(35*(81*h*h+299*h+442), 221*(3*h+7)*(3*h+10)) for h in range(195)))
P1 = skeptic_psi.parse("coefficients"); P2,R2,_ = load_poly.check()
print("P parse equal", P1 == P2, "R parse equal", skeptic_psi.parse("squareCoefficients") == R2)
import math
for x in [0.1,0.5,0.9,0.99,0.999]:
    xf = Fraction(x)
    Pv = sum(c*xf**i for i,c in enumerate(P1))
    print(x, "P(x)~%.12g  -log(1-x)~%.12g" % (float(Pv), -math.log(1-x)))
