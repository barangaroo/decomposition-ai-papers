#!/usr/bin/env python3
"""Exact Laurent coefficients, integer tridents, and valuation tests.
The calculation does not replace the asymptotic or arithmetic proofs.
"""
from fractions import Fraction as Q
from itertools import product
import sys

if not __debug__:
    raise SystemExit("Assertions are required. Refusing optimized Python.")

import sympy as sp


def formal(slope):
    z,x=sp.symbols('z X')
    # Positive high and positive low leg. The complementary contraction
    # changes F to -F, G to G at the diagonal. P here is exact.
    k=1/z**2
    P=sp.sqrt(1+2*x*z**2+z**4)/z**2
    w=1/z+1
    F=(k*k+k*x)*z+k*x+1-P*w
    G=-(k*x+k)*z
    # Eliminate U and A directly from the two equations. GA-FU
    # equals G^2-(F-wG)^2/(w^2-P).
    E=G**2-(F-w*G)**2/(w**2-P)
    J=sp.series(E,z,0,0).removeO().expand()
    assert sp.expand(J.coeff(z,-3)+2*x**2)==0
    assert sp.expand(J.coeff(z,-2)-(1-x**3))==0
    assert sp.expand(2*J.coeff(z,-1)+x**4-2*x**2+4*x+1)==0
    # Two positive and two negative high-low terms in the direct part.
    direct=2/z*((k+1-sp.sqrt(1-2*x*z**2+z**4)/z**2)-
                (k+1-sp.sqrt(1+2*x*z**2+z**4)/z**2))
    direct=sp.series(direct,z,0,0).removeO().expand()
    R=sp.expand(direct-J-J.subs({z:-z,x:-x}))
    assert R.coeff(z,-3)==0
    assert sp.expand(R.coeff(z,-1)-slope*x)==0, "odd coefficient mutation"
    # Leading terms away from the diagonal. Each orientation is included.
    Y,W=sp.symbols('Y W',nonzero=True)
    def leading(X,Y,W):
        f,g=X/W-W,-X/W-W
        u=sp.cancel((f-g)/(2*W))
        otherF,otherG=Y/W+W,Y/W-W
        return sp.cancel(otherG*u+otherF*u)
    assert sp.cancel(leading(x,Y,W)-2*x*Y/W**3)==0
    assert sp.cancel(leading(x,Y,W)+leading(-Y,-x,W)
                     +leading(Y,x,-W)+leading(-x,-Y,-W))==0


def oblique():
    # X,Y are the two signed projections. The letter L is their low-vector dot product.
    X,Y,L,W=sp.symbols('X Y L W',nonzero=True)
    def data(x,C,H,W):
     f=x/W-W
     g=-(x/W+W)
     F=1/W-x*W
     U=x/W**2
     U0=(W**4+x**2)/(2*W**3)
     U1=(F-(W**2-x)*U0)/(2*W)
     A0=U1+W*U0
     return (f,F+C*f+H/W,g,C*g/2-H/W,U,U1+C*U/2+H/W**2,U,A0+C*U+H/W**2)
    def mid(A,B):
     f,F,g,G,u,U,a,AA=A
     t,T,h,H,v,V,b,BB=B
     return sp.expand((h*AA+H*a-t*U-T*u+g*BB+G*b+f*(-V)+F*(-v))/2)
    def both(x,y,w):
     C=x+y
     return mid(data(x,0,0,w),data(-y,C,C*y-1-L,w))
    S=sp.factor(both(X,Y,W)+both(Y,X,-W))
    assert sp.cancel(S-2*L*(X-Y)/W**3)==0
    assert sp.cancel(2*W*(X-Y)-S-2*(X-Y)*(W**4-L)/W**3)==0
    from coefficient_series import run
    run()


def independent(x):
    # Work over Q by recursively solving for the high-low response from
    # the two linear equations. Obtain the Laurent coefficients of P
    # directly by squaring. No symbolic expressions or saved flags used.
    def add(*args):
        out={}
        for A in args:
            for i,v in A.items():
                out[i]=out.get(i,Q(0))+v
        return {i:v for i,v in out.items() if v}
    def mul(a,b):
        return add(*({i+j:u*v} for i,u in a.items() for j,v in b.items()))
    def times(k,a):
        return {i:k*v for i,v in a.items()}
    def length(X):
        c={-2:Q(1)}
        for j in range(-1,5):
            c[j]=({-2:2*X,0:Q(1)}.get(j-2,Q(0))-mul(c,c).get(j-2,Q(0)))/2
            assert isinstance(c[j],Q)
        return c
    direct={}
    exchanges=[]
    for w in (1,-1):
        X=w*x
        P=length(X)
        nu={-1:Q(1),0:Q(w)}
        F=add({-3:1,-1:X,-2:w*X,0:w},times(-1,mul(P,nu)))
        G={-1:-w*(X+1)}
        # nu A - P U = F, A - nu U = G.
        denom=add(mul(nu,nu),times(-1,P))
        assert min(denom)==-1 and denom[-1]==2*w
        U={}
        for j in range(-1,3):
            A=add(mul(nu,U),G)
            residual=add(F,mul(P,U),times(-1,mul(nu,A)))
            U[j]=residual.get(j-1,Q(0))/denom[-1]
        A=add(mul(nu,U),G)
        assert all(i>1 for i in add(F,mul(P,U),times(-1,mul(nu,A))))
        exchanges.append(add(mul(G,A),times(-1,mul(F,U))))
        direct=add(direct,mul({-1:2*w},add({-2:1,0:1},times(-1,length(-X)))))
    residual=add(direct,*[times(-1,E) for E in exchanges])
    assert residual.get(-3,0)==0 and residual.get(-1,0)==8*x
    return residual.get(-1,0)


def tridents():
    for s in range(2,451):
        b=s*s+1
        a,d=b-s,b+s
        parent=(2*s*b,(s*s-1)*b)
        assert parent[0]**2+parent[1]**2==b**4
        assert d*d-a*a==2*parent[0] and d+a==2*b
        assert d%2==1
        # Integer Gaussian divisibility and exact parent lengths for
        # representative complex multipliers.
        for u,v in [(3,4),(-17,5),(0,-1),(307,-931)]:
            p,q=parent
            assert (p*u-q*v)**2+(q*u+p*v)**2==(u*u+v*v)*b**4
    # Any two of these generate the index-two checkerboard sublattice.
    for a,b in [((1,1),(1,-1)),((1,1),(2,0)),((1,-1),(2,0))]:
        assert abs(a[0]*b[1]-a[1]*b[0])==2
        steps=[(i*x,i*y) for i in [-1,1] for x,y in [a,b]]+[(0,0)]
        assert {(1,1),(1,-1),(-1,1),(-1,-1)}<={(u+x,v+y) for (u,v),(x,y) in product(steps,repeat=2)}


def valuations():
    # Contact orders 1..4 suffice as reducing a positive order modulo
    # four to that range preserves the residue and only reduces the cost.
    pairs=[(a,b) for a,b in product(range(5),repeat=2) if a*b==0]
    n1=n2=0
    for t in product(pairs,repeat=3):
        if len({(a+2*b)%4 for a,b in t})==1 and any(a+b>0 for a,b in t):
            assert sum(2*a+3*b for a,b in t)>=6
            n1+=1
    for (a,b),(c,d) in product(pairs,repeat=2):
        if a+b and (a+2*b-c-2*d)%4==0:
            assert a+2*b+3*c+2*d>=4
            n2+=1
    assert n1>0 and n2>0
    return n1,n2


if __name__=="__main__":
    if sys.argv[1:]==["--base"]:
        assert independent(Q(1))==8 and independent(Q(0))==0
        print("Parallel and perpendicular controls agree.")
    else:
        assert sys.argv[1:] in ([],["--mutate"])
        formal(7 if "--mutate" in sys.argv else 8)
        for j in range(-24,25):
            independent(Q(j,24))
        tridents()
        oblique()
        print("Formal slope 8 and 49 independent rational directions checked.")
        print("449 integer tridents and three parity bases checked.")
        print("Contact tuples checked",valuations())
