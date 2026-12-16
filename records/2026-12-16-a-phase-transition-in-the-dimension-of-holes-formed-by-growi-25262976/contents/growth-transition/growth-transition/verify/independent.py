"""A second exact check via normal integrals. The input is a bracket for alpha."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as Q
from math import isqrt, factorial
from functools import lru_cache

TARGET='66129595108506918960663672284054480377254018246581099046033782717155204863382929303934202244458112466613954163473493801985'


@lru_cache(None)
def constant():
    def atan(d):
        x=Q(1,d)
        # odd through i=253 is a lower bound.
        s=sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(254))
        return s,s+x**509/509
    a,b=atan(2)
    c,d=atan(3)
    # atan(1/2)+atan(1/3)=pi/4 by tangent addition.
    return 4*(a+c),4*(b+d)


def gauss(t):
    # exp(-t) and the integral from 0 to 1 of exp(-t r^2) dr.
    # Scale each term outward separately. No recurrence from the first test.
    assert type(t) is Q and 0<t<1
    u=1<<512
    a,b=t.numerator,t.denominator
    out=[]
    for flag in (0,1):
        parts=[u*(-a)**i//(factorial(i)*b**i*(2*i+1 if flag else 1))
               for i in range(101)]
        low=Q(sum(parts[:-1]),u)
        high=Q(sum(parts)+101,u)
        assert 0<low<high<1
        out.append((low,high))
    return out


def root(z):
    d=10**136
    assert type(z) is Q and z>0
    w=isqrt(z.numerator*d*d//z.denominator)
    return Q(w,d), Q(w+1,d)


def side(z):
    y=(1-z)/(2*z)
    (l,h),(u,v)=gauss(y/2)
    p,q=constant()
    return root(p*y/2)[0]+y*u-h,root(q*y/2)[1]+y*v-l


def evaluate(target=TARGET):
    assert type(target) is str and len(target)>=110 and target.isdigit()
    scale=10**len(target)
    a=Q(int(target),scale)
    b=a+Q(1,scale)
    assert side(a)[0]>0>side(b)[1]
    y=(1-b)/(2*b)
    z=(1-a)/(2*a)
    assert 0<y<z<Q(1,2)
    l,h=root(y)[0],root(z)[1]
    # v and sig2 expressed through squared mode, kappa through mode.
    e,_=gauss(z/2)
    f,_=gauss(y/2)
    p,q=constant()
    g0=Q(1,2)+l*gauss(z/2)[1][0]/root(2*q)[1]
    g1=Q(1,2)+h*gauss(y/2)[1][1]/root(2*p)[0]
    return dict(x=(l,h),alpha=(a,b),
                v=((1-2*z)/(1+2*z),(1-2*y)/(1+2*y)),
                sig2=(y*(3-2*z)/(1+2*z)**3,z*(3-2*y)/(1+2*y)**3),
                kappa=(2*l*root(2*a**3)[0],2*h*root(2*b**3)[1]),
                probability=(g0*e[0],g1*f[1]))


if __name__=='__main__':
    for key,(l,r) in evaluate().items():
        assert 0<l<r<1 and (l*10**100)//1==(r*10**100)//1
        print(key,'0.%0100d' % int(l*10**100))
