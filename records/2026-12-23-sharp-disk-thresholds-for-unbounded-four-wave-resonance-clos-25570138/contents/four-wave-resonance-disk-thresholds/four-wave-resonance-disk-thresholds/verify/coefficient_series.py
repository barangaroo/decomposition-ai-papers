#!/usr/bin/env python3
"""Independently substitute Laurent series in all six off-resonant contractions."""
from fractions import Fraction as Q
from math import isqrt
import sys
if not __debug__:
    raise SystemExit("Keep assertions enabled.")
# z has order one. Only the coefficients at powers -3,-2,-1 are read.
# Largest pole order of an intermediate is four (before cancellations).
# Cutoff +14 leaves spare terms after clearing the mixed denominators.
class S:
    high=14
    def __init__(self,x):
        if isinstance(x,S):
            self.c=x.c
        elif isinstance(x,dict):
            self.c={j:Q(v) for j,v in x.items() if v and j<=self.high}
        else:
            self.c={0:Q(x)} if x else {}
        assert not self.c or min(self.c)>=-8, self.c
    def at(self,j):
        return self.c.get(j,Q(0))
    def __neg__(self):
        return S({j:-v for j,v in self.c.items()})
    def __add__(self,b):
        b=S(b)
        return S({j:self.at(j)+b.at(j) for j in self.c.keys()|b.c.keys()})
    __radd__=__add__
    def __sub__(self,b):
        return self+-S(b)
    def __rsub__(self,b):
        return S(b)+-self
    def __mul__(self,b):
        out={}
        for i,a in self.c.items():
            for j,c in S(b).c.items():
                if i+j<=self.high:
                    out[i+j]=out.get(i+j,Q(0))+a*c
        return S(out)
    __rmul__=__mul__
    def inverse(self):
        j=min(self.c)
        inv={-j:1/self.at(j)}
        for n in range(1,self.high+j+1):
            inv[n-j]=-sum((self.at(j+r)*inv[n-j-r] for r in range(1,n+1)),Q(0))/self.at(j)
        return S(inv)
    def __truediv__(self,b):
        return self*S(b).inverse()
    def root(self):
        j=min(self.c)
        assert j%2==0 and self.at(j)>0
        r=Q(isqrt(self.at(j).numerator),isqrt(self.at(j).denominator))
        assert r*r==self.at(j)
        k=j//2
        out={k:r}
        for n in range(1,self.high-k+1):
            out[k+n]=(self.at(j+n)-sum((out[k+i]*out[k+n-i] for i in range(1,n)),Q(0)))/(2*r)
        return S(out)


def polarization(X,Y,L,W,small,flip):
    # Components are in the formal basis u,l,m with given dot products.
    gram=((1,X,Y),(X,1,L),(Y,L,1))
    k=S({-2:1})
    v=((k,0,0),(-k,-1,-1),(0,1,0),(0,0,1))
    def dot(p,q):
        return sum(S(p[i])*gram[i][j]*q[j] for i in range(3) for j in range(3))
    def plus(p,q):
        return tuple(S(a)+b for a,b in zip(p,q))
    def div(p,w):
        return tuple(S(a)/w for a in p)
    mu=[dot(v[i],v[i]).root() if i<2 else S(W*W) for i in range(4)]
    w=[a.root()*sign for a,sign in zip(mu,[1,-1,flip,-flip])]
    D=[dot(v[i],v[i])/mu[i] for i in range(4)]
    def pair(i,j):
        p=plus(v[i],v[j])
        P=S(small) if (i<2)==(j<2) else dot(p,p).root()
        nu=w[i]+w[j]
        F=dot(p,plus(div(v[i],w[i]),div(v[j],w[j])))-P*nu
        G=-(dot(v[i],v[j])+mu[i]*mu[j])/(w[i]*w[j])
        U=(F-nu*G)/(nu*nu-P)
        return P,F,G,U,nu*U+G
    pairs={(i,j):pair(i,j) for i in range(4) for j in range(i+1,4)}
    R=S(0)
    for (i,j),(P,F,G,U,A) in pairs.items():
        a,b=sorted({0,1,2,3}-{i,j})
        Pa=pairs[tuple(sorted([i,a]))][0]
        Pb=pairs[tuple(sorted([i,b]))][0]
        _,F2,G2,_,_=pairs[(a,b)]
        R+=w[i]*w[j]*(D[i]+D[j]-Pa-Pb)-(G2*A+F2*U)/2
    return R


def check(X,Y,L,W,small,mutate=False):
    a=polarization(X,Y,L,W,small,1)
    b=polarization(X,Y,L,W,small,-1)
    odd=(a-b)/2
    assert all(i>=-1 for i in odd.c)
    target=2*(X-Y)*(W**4-L)/W**3
    assert odd.at(-1)==target+(1 if mutate else 0), (odd.c,target)
    return a.at(-2),b.at(-2)


def run():
    # Includes orthogonal low waves, all sign choices, oblique waves, and
    # formal dot products that need not come from a planar Gram matrix.
    tests=[(Q(3,5),Q(4,5),Q(0),Q(1),Q(1)),
           (Q(-3,5),Q(4,5),Q(0),Q(3,4),Q(5,9)),
           (Q(4,5),Q(-3,5),Q(0),Q(1,3),Q(1,7)),
           (Q(1),Q(0),Q(0),Q(1),Q(1))]
    for j in range(1,8):
        tests.append((Q(j-3,5),Q(2*j-7,8),Q(j-5,5),Q(j+1,j+2),Q(3,j+4)))
    pairs=[check(*row) for row in tests]
    assert all(a==b for a,b in pairs)
    print(len(tests),"full series checks, all six contractions in both low-wave choices.")
    return pairs


if __name__=="__main__":
    if sys.argv[1:]==["--mutate"]:
        check(Q(3,5),Q(4,5),Q(0),Q(1),Q(1),True)
    else:
        assert not sys.argv[1:]
        run()
