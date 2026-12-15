# First-moment (Franco-Paull) bound r*_k = ln2 / ln(2^k/(2^k-1)), with 60-digit Decimal and a crude
# enclosure: Decimal ln at prec 60 is correctly rounded (half-even) per the decimal spec, so each ln
# has relative error < 1e-59; the ratio therefore has relative error < 3e-59. We print 12 digits.
from decimal import Decimal, getcontext
getcontext().prec = 60
for k in (3,4,5,6,7):
    q = Decimal(2**k)/Decimal(2**k-1)
    r = Decimal(2).ln()/q.ln()
    print(k, str(r)[:16])
# exact check of v2 vs MMZ interval
from fractions import Fraction as F
v2=F(853357,200000); c=F(426675,100000); e=F(15,100000)
print('v2-c =',v2-c, float(v2-c), 'inside:', c-e<=v2<=c+e, ' v1-(c+e)=', F(1067,250)-(c+e))
print('Pei k5 21.1175 vs series 21.118:', F(211175,10000)-F(21118,1000))
print('Pei k7 87.786 vs pop 87.79:', F(87786,1000)-F(8779,100))
