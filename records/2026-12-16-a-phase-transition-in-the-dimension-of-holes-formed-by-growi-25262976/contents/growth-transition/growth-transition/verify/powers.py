"""Independent integer enclosures by powering an ordinary reciprocal series.

Only the displays with d divisible by the integer parameter r use this check.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as Q
from math import factorial


def coefficients(d,r):
    assert type(r) is int and r>=1 and type(d) is int and d>=2 and d%2==0
    b=d//2
    f=[factorial(i) for i in range(d+r+1)]
    A=[Q(0)]
    for i in range(1,d+1):
        j=i//2
        top=f[b]*f[d-i]*f[r+i-1]
        bottom=f[d]*f[r-1]
        if i%2==0:
            v=Q(top*4**j*f[j],bottom*f[2*j]*f[b-j])
        else:
            v=Q(top*4**(b-j)*f[b-j],bottom*f[d-i+1]*f[j])
        A.append(v)
    return A


def convolve(A,B,scale,bias):
    n=len(A)
    assert len(B)==n and bias in (0,scale-1)
    return [(sum(x*y for x,y in zip(A[:i+1],B[i::-1]))+bias)//scale for i in range(n)]


def ordered(p,r,d,ceil):
    assert type(ceil) is bool and d%r==0
    h=1+d//r
    scale=10**78
    err=(scale-1) if ceil else 0
    a=[(scale*u.numerator+int(ceil)*(u.denominator-1))//u.denominator for u in p]
    u=[scale]
    for i in range(1,d+1):
        val=sum(x*y for x,y in zip(a[1:i+1],reversed(u)))
        u.append((val+err)//scale)
    def power(e):
        if e==1:return u
        v=power(e//2)
        out=convolve(v,v,scale,err)
        if e%2:out=convolve(u,out,scale,err)
        return out
    v=power(h)
    return v[d],(sum(x*y for x,y in zip(u,reversed(v)))+err)//scale


def bound(d,r=8):
    z=coefficients(d,r)
    h=1+d//r
    lo,x=ordered(z,r,d,False)
    hi,y=ordered(z,r,d,True)
    assert 0<lo<=hi and 0<x<=y
    a=h*Q(x,hi)-h-1
    b=h*Q(y,lo)-h-1
    assert 0<a<=b<d-1 and b-a<Q(1,10**34)
    return a,b


if __name__=='__main__':
    for d in [64,256,448,456,472,512,1024]:
        a,b=bound(d)
        unit=10**16
        assert (unit*a)//1==(unit*b)//1
        print(d,'%s.%016d' % divmod(int(a*unit),unit),flush=True)
