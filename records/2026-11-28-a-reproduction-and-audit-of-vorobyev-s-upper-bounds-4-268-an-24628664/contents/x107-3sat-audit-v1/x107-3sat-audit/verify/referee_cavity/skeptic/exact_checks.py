"""Exact (Fraction) checks. RIGOROUS within exact rational arithmetic.
1) v2 density normalisation and closed-form moments.
   int_0^1 r^h (1-r)^{1/3} dr = B(h+1,4/3) = h! / prod_{l=0}^{h} (l+4/3)  (exact rational).
2) SP atom at zero: p0 = exp(-(3a/2)(1-p0)^2) -- solved numerically (estimate only).
3) gap arithmetic 4.266785 - 4.26675 in units of the MMZ error bar 0.00015.
"""
from fractions import Fraction as F
from math import factorial
def B(h):  # B(h+1,4/3)
    d=F(1)
    for l in range(h+1): d*=F(3*l+4,3)
    return F(factorial(h))/d
c=F(140,1989)
def m(h): return c*(24*B(h)-34*B(h+1)+37*B(h+2))
assert m(0)==1, m(0)
def closed(h):
    raw=F(1)
    for i in range(1,h+1): raw*=F(3*i,3*i+10)
    return raw*F(81*h*h+299*h+442,442)
for h in range(0,60): assert m(h)==closed(h),h
print('normalisation exact: int rho = 1; closed-form moments verified h=0..59')
# positivity of 24-34r+37r^2 on [0,1]: discriminant 34^2-4*24*37 <0
print('discriminant', 34**2-4*24*37, '(<0 => polynomial factor positive)')
gap=F(4266785,10**6)-F(426675,10**5); eb=F(15,10**5)
print('gap',gap,float(gap),'gap/errorbar',gap/eb,float(gap/eb),'gap/sigma(=eb/2)',float(2*gap/eb))
gap2=F(1067,250)-F(426675,10**5); print('v1 gap',float(gap2),'in error bars',float(gap2/eb))
