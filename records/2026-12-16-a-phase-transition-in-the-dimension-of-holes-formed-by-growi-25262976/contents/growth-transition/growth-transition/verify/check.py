"""Rational certificates for the saddle and five consequences.

The proposed interval is input data. Every digit printed must be forced.
No floating arithmetic. Python 3.9 or higher.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as F
from math import isqrt

ROOT="506054468989180763236198306442096006722345939877975830698631008993560924865712725413104536509848536374603698977452949491404175"


def atan_recip(k):
    assert type(k) is int and k>=2
    n=148 if k>=5 else 252
    lo=sum(F((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(n))
    return lo,lo+F(1,(2*n+1)*k**(2*n+1))


def c1_bounds():
    # S(x) = sqrt(pi/2)*x + x^2 + ...
    a,b=atan_recip(5)
    c,d=atan_recip(239)
    return sqrt_bounds((8*a-2*d,8*b-2*c))


def sqrt_bounds(bounds):
    l,h=bounds
    assert F(0)<l<=h and isinstance(l,F) and isinstance(h,F)
    unit=10**145
    a,b=isqrt(int(l*unit**2)),isqrt(int(h*unit**2))
    return F(a,unit),F(b+1,unit)


def series(z,upper):
    """Positive Taylor series. Each parity has step multiplier z^2/(i+1)."""
    assert type(z) is F and 0<z<1 and type(upper) is bool
    scale=10**151
    ans=0
    z2=z*z
    for i,v in [(1,z*c1_bounds()[int(upper)]),(2,z2)]:
        v=int(scale*v)+int(upper)
        for _ in range(100):
            ans+=v
            v=v*z2.numerator//(z2.denominator*(i+1))+int(upper)
            i+=2
        if upper:
            ans+=v/(1-z2/(i+1))
    return ans/scale if isinstance(ans,F) else F(ans,scale)


def exp_bounds(z):
    assert type(z) is F and -1<z<0
    scale=10**151
    lo=hi=a=b=scale
    for i in range(1,101):
        den=z.denominator*i
        a,b=b*z.numerator//den,a*z.numerator//den+1
        lo+=a
        hi+=b
    # Partial sums of odd and even order.
    return F(lo-a,scale),F(hi,scale)


def verify(prefix=ROOT):
    assert type(prefix) is str and prefix.isdigit() and len(prefix)>=110
    l=F(int(prefix),10**len(prefix))
    r=l+F(1,10**len(prefix))
    assert series(l,True)<1<series(r,False)
    a,b=1/(1+2*r*r),1/(1+2*l*l)
    v,w=2*a-1,2*b-1
    assert 0<v<w<1
    c,d=c1_bounds()
    return dict(x=(l,r),alpha=(a,b),v=(v,w),
                sig2=((1-w*w)*(1+2*v)/8,(1-v*v)*(1+2*w)/8),
                kappa=sqrt_bounds((4*a*a*(1-b),4*b*b*(1-a))),
                probability=(exp_bounds(-r*r)[0]/(2*d*r),exp_bounds(-l*l)[1]/(2*c*l)))


def truncate(pair,n=100):
    a,b=pair
    assert F(0)<a<b<1 and type(a) is F and type(b) is F
    assert type(n) is int and n>0
    p,q=int(a*10**n),int(b*10**n)
    assert p==q
    return '0.'+str(p).zfill(n)


if __name__=='__main__':
    for key,limits in verify().items():
        print(key,truncate(limits))
