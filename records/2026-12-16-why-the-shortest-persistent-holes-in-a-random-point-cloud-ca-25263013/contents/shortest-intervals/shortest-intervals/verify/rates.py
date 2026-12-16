"""Two rational enclosures of the planar rates, with no imported constants."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as Q
from math import comb,isqrt

PLACES=40
UNIT=10**PLACES


def arctan(k,n=61):
    # Series through n-1, then alternate one more term.
    term=lambda i:Q((-1)**i,(2*i+1)*k**(2*i+1))
    v=sum(map(term,range(n)))
    return sorted((v,v+term(n)))


def root(k):
    scale=10**80
    a=isqrt(k*scale**2)
    assert a*a<k*scale**2<(a+1)**2
    return Q(a,scale),Q(a+1,scale)


def formula():
    x,y=arctan(5)
    v,w=arctan(239)
    p,q=16*x-4*w,16*y-4*v
    r,s=root(3)
    a,b=2*p/3-s/2,2*q/3-r/2
    assert 0<a<b
    l=p**3/(9*b*b*(b+q/6))
    h=q**3/(9*a*a*(a+p/6))
    u,v=root(2)
    return [(l,h),(p/(2*b)-1,q/(2*a)-1),(8*u/q,8*v/p)]


def angular():
    # pi = 6 asin(1/2). Bound the positive tail by ratio 1/4.
    n=128
    p=3*sum(Q(comb(2*i,i),16**i*(2*i+1)) for i in range(n))
    q=p+Q(4,4**n)
    # Lens by 4 int_{1/2}^1 sqrt(1-x^2) dx. Substitute x=1-v/2.
    # Gives 2 int_0^1 v^(1/2) sqrt(1-v/4) dv. Negative tail from i>=1.
    coeff=Q(1)
    b=Q(4,3)
    for i in range(1,n):
        coeff*=Q(2*i-3,8*i)
        b+=4*coeff/(2*i+3)
    a=b-Q(4,4**n)
    assert 0<a<b and 0<p<q
    # Integrate [1-(1+u*t)^(-2)] on 0<t<1 by its alternating series.
    # Here u=theta_max/(2L), theta_max=pi/3. The integral is increasing in u.
    def integrate(u):
        assert 0<u<Q(1,2)
        # Outward rounding to avoid unnecessary denominator growth.
        z=10**75
        lo=hi=z
        left=right=0
        for k in range(1,202):
            lo=(lo*u).__floor__()
            hi=(hi*u).__ceil__()
            if k%2:
                left+=lo
                right+=hi
            else:
                left-=hi
                right-=lo
            if k==200:
                lower=left
        return Q(lower,z),Q(right,z)
    l=2*p*p/(3*b*b)*integrate(p/(6*b))[0]
    h=2*q*q/(3*a*a)*integrate(q/(6*a))[1]
    # sqrt(2) enclosed by consecutive Pell convergents.
    x,y=1,1
    for _ in range(95):
        x,y=x+2*y,x+y
    r,s=sorted((Q(x,y),Q(x+2*y,x+y)))
    assert r*r<2<s*s
    return [(l,h),(p/(2*b)-1,q/(2*a)-1),(8*r/q,8*s/p)]


def floor_digits(pair):
    a,b=pair
    assert 0<a<b and int(a*UNIT)==int(b*UNIT)
    n=int(a*UNIT)
    return f'{n//UNIT}.{n%UNIT:0{PLACES}d}'


def results(bounds):
    (a,b),(u,v),_=bounds
    return bounds+[(a/v,b/u)]


if __name__=='__main__':
    names=['Rips rate','Rips bar intensity','Cech rate','Rips rate per bar']
    for name,f,g in zip(names,results(formula()),results(angular())):
        assert max(f[0],g[0])<=min(f[1],g[1])
        digit=floor_digits(f)
        assert digit==floor_digits(g)
        print(name,digit)
