"""Two rigorous computations below the threshold for a common speed.
One sums the even and odd Mittag-Leffler series separately, including
the first moment. The other uses the normal integral and an alternating
series for exp(-pi/4), then differentiates the analytic formula.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as Q
from check import c1_bounds
from independent import constant, gauss


def one(s2,upper):
    # s2 is a one-sided bound on pi/2. The first two terms equal one.
    assert type(s2) is Q and 1<s2<2 and type(upper) is bool
    scale=10**155
    a=b=0
    for parity in (0,1):
        x=scale
        for j in range(parity,200,2):
            a+=x
            b+=j*x
            x=x*s2.numerator//(s2.denominator*(j+2))+int(upper)
        if upper:
            # First omitted index r. For the remaining series,
            # ratios <=q for both the mass and the j-weighted mass.
            r=200+parity
            q=s2/r
            a+=x/(1-q)
            b+=r*x/(1-q)
    return Q(a,scale),Q(b,scale)


def direct():
    c,d=c1_bounds()
    # avoid denominator growth in repeated products
    scale=10**146
    a,b=one(Q(int(c*c*scale),scale),False)
    e,f=one(Q(1+int(d*d*scale),scale),True)
    return (a,e),(b/e,f/a)


def analytic():
    a,b=constant()
    # erf(sqrt(pi)/2) = integral_0^1 exp(-(pi/4) r^2) dr.
    (l,_),(u,_)=gauss(b/4)
    (_,h),(_,v)=gauss(a/4)
    s,t=(1+u)/h,(1+v)/l
    return (s,t),(a/2+1/t,b/2+1/s)


def digits(bounds,n=100):
    a,b=bounds
    assert type(a) is Q and type(b) is Q and 1<a<b<5
    assert type(n) is int and n>0
    e=10**n
    assert int(a*e)==int(b*e)
    v,w=divmod(int(a*e),e)
    return str(v)+'.'+str(w).zfill(n)


def verify():
    out={}
    for key,p,q in zip(('total','mean'),direct(),analytic()):
        assert max(p[0],q[0])<min(p[1],q[1])
        x=digits(p)
        assert x==digits(q)
        out[key]=x
    return out


if __name__=='__main__':
    for k,s in verify().items():print(k,s)
