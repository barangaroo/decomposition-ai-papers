"""Table 2 of the paper: exact dyadic interval enclosures of beta_1^(p)(h) at 13 depths.

The coefficient is evaluated from the signed path sum (2.3) with the top harmonics of
arXiv:2501.01390v1, Section 2.1, using integer interval arithmetic (scale 2^216),
outward-rounded square roots and a truncated exponential series with explicit error.
No floating-point sign decision is made. No count of all zeros is inferred.
Usage: python3 check_intervals.py [--base | --mutate]
"""
import sys
from math import isqrt,factorial
from itertools import product
from fractions import Fraction as Q
if not __debug__:raise RuntimeError("active assertions required")
D=1<<216
def floor(q):return q.numerator//q.denominator
def wrap(q):
    if isinstance(q,I):return q
    q=Q(q)*D
    return I(floor(q),-floor(-q))
class I:
    def __init__(self,l,u):
        self.l,self.u=l,u
        assert isinstance(l,int) and isinstance(u,int) and l<=u
    def __add__(self,b):
        b=wrap(b)
        return I(self.l+b.l,self.u+b.u)
    __radd__=__add__
    def __neg__(self):return I(-self.u,-self.l)
    def __sub__(self,b):return self+-wrap(b)
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        b=wrap(b)
        ps=[a*c for a in (self.l,self.u) for c in (b.l,b.u)]
        return I(min(ps)//D,-(-max(ps)//D))
    __rmul__=__mul__
    def inv(self):
        assert self.l*self.u>0
        return I(D**2//self.u,-(-D**2//self.l))
    def __truediv__(self,b):return self*wrap(b).inv()
    def __rtruediv__(self,b): return self.inv()*b
    def __pow__(self,n):
        if n==0:return wrap(1)
        if n<0:return self.inv()**(-n)
        if n==1:return self
        v=self**(n>>1)
        return (v*v)*(self if n&1 else 1)
    def sqrt(self):
        return I(isqrt(self.l*D),isqrt(self.u*D)+1)
    def sign(self):
        assert self.l>0 or self.u<0
        return 1 if self.l>0 else -1
    def display(self):
        return self.l*10**10//D,-(-self.u*10**10//D)
def th(x):
    # exp(2x) = exp(x/32)^64. On [0,1/2] the Taylor error <= 2/66! < 1/D.
    assert x.l>=0 and x.u<=16*D and factorial(66)>2*D
    w=x/32
    y=wrap(1)
    for a in range(65,0,-1):y=1+w*y/a
    z=(y+I(0,1))**64
    return (z-1)/(z+1)
def evaluate(p,depth):
    h=wrap(depth)
    c=th(h).sqrt()
    def om(a):return (a*th(a*h)).sqrt()
    def mismatch(a):return om(a)+om(a+p)-p*c
    # With x=0 the exact first frequency vanishes; do not enclose its square root by interval.
    l,r=Q(0),Q(p)
    assert (om(wrap(p))-p*c).sign()==-1 and mismatch(wrap(r)).sign()==1
    for _ in range(132):
        t=(l+r)/2
        if mismatch(wrap(t)).sign()>0:r=t
        else:l=t
    x=I(wrap(l).l,wrap(r).u)
    W=[om(x+j) for j in range(p+1)]
    assert (W[0]+W[p]-p*c).l<=0<=(W[0]+W[p]-p*c).u
    T=[((x+j)/th((x+j)*h)).sqrt() for j in range(p+1)]
    # BCMV arXiv:2501.01390 formulas for the top harmonics.
    z=c**4
    P=[None,-2/c,-(3+z)/(2*c**7),
        -(((z+17)*z+51)*z+27)/(32*c**13),
        -(((((z+39)*z+366)*z+850)*z+657)*z+135)/(64*c**19*(z+5))]
    A=[None,-(1+z)/c**2,((9*z-14)*z-3)/(4*c**8),
        ((((-z-98)*z+252)*z-318)*z-27)/(64*c**14),
        ((((((9*z+238)*z-233)*z-1676)*z+743)*z-3042)*z-135)/(128*c**20*(z+5))]
    ans=0
    for path in product((-1,0,1),repeat=p-1):
        nodes=[(0,-1)]+[(j,s) for j,s in enumerate(path,1) if s]+[(p,1)]
        z=wrap(1)
        for (i,u),(j,v) in zip(nodes,nodes[1:]):
            z*=A[j-i]-P[j-i]*(u*T[i]+v*T[j])
            z*=(W[i]*W[j]).sqrt()/4
            if j<p:
                z*=v/(c*j-v*W[j]-W[0])
        ans+=z
    if '--mutate' in sys.argv:ans=-ans
    return ans
samples=[
    [2,"1.8493",10,-54011],
    [2,"1.8495",10,49758],
    [3,"0.8205",10,-3512950],
    [3,"0.8208",10,3841414],
    [4,"0.5665",10,-144238933],
    [4,"0.5668",10,180231154],
    [4,"1.2558",10,397161],
    [4,"1.2561",10,-286560],
    [2,"1.849404083750567105290924951589",33,-8],
    [2,"1.849404083750567105290924951590",33,44],
    [4,"1.255974173322374003745061112024",33,43],
    [4,"1.255974173322374003745061112025",33,-185],
    [4,"1.255969",14,117882251],
]
assert sorted((p,h) for p,h,_,_ in samples)==[(2,"1.8493"),(2,"1.849404083750567105290924951589"),(2,"1.849404083750567105290924951590"),(2,"1.8495"),(3,"0.8205"),(3,"0.8208"),(4,"0.5665"),(4,"0.5668"),(4,"1.2558"),(4,"1.255969"),(4,"1.255974173322374003745061112024"),(4,"1.255974173322374003745061112025"),(4,"1.2561")]

if '--base' in sys.argv:samples=samples[:2]
count=0
for p,h,power,left in samples:
    a=evaluate(p,Q(h))
    assert left*D<a.l*10**power<=a.u*10**power<(left+1)*D,(h,a.l,a.u,left)
    assert a.sign()==(-1 if left<0 else 1)
    count+=1
    print(p,h,left,left+1,'in units of 10^-'+str(power))
assert count==(2 if '--base' in sys.argv else 13)
print(count,'direct interval sign and magnitude checks passed')
