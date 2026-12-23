"""Exact checks for Proposition 16: Gram losses, quotient inequalities and constants in Theorem 4."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as F
from itertools import combinations,product
from argparse import ArgumentParser
import sys
from math import comb,isqrt



def basis(rows):
    span={}
    for row in rows:
        v=list(map(F,row))
        for i,w in sorted(span.items()):
            c=v[i]
            if c:
                v=[x-c*y for x,y in zip(v,w)]
        if any(v):
            j=next(i for i,a in enumerate(v) if a)
            span[j]=[a/v[j] for a in v]
    return len(span)


def greedy(rows,costs):
    keep=[]
    total=0
    for i in sorted(range(len(rows)),key=costs.__getitem__):
        if basis(keep+[rows[i]])>len(keep):
            total+=costs[i]
            keep.append(rows[i])
    return total


def integrated_loss(rows,slots,z,n,mutate):
    costs=[sum(z[t] for t in a) for a in slots]
    rk=basis(rows)
    integral=0
    for h in range(1,1+max(z)):
        kept=[r for r,a in zip(rows,slots) if all(z[t]<h for t in a)]
        integral+=rk-basis(kept)
    # Changing the multiplier on pair losses to one is invalid even in dimension one.
    factor=1 if mutate else n
    assert greedy(rows,costs)<=factor*integral,"insufficient pair-loss budget"


def quotient(sl,drop,F0,F1):
    # F are all nonconstant nonnegative terms of the objective.
    al=[1-x for x in drop]
    kept=sum((v*al[j] for j,v in enumerate(F1[:3])),F(0))
    kept+=sum(v*al[i]*al[j] for v,(i,j) in zip(F1[3:],combinations(range(3),2)))
    assert sum(F0)<=sum(F1) and sum(F0)<=sl
    assert 8*sl*sum(drop)+sum(F0)-kept<=9*sl*sum(drop)


def main():
    ap=ArgumentParser()
    ap.add_argument("--base",action="store_true")
    ap.add_argument("--mutate",action="store_true")
    op=ap.parse_args()
    c=0
    for n in (1,2):
        r=1 if op.base else 2
        slots=list(product(*(range(i*r,(i+1)*r) for i in range(n))))
        for bits in product(range(2),repeat=len(slots)):
            rows=[(1,b,b*i) for i,b in enumerate(bits)]
            for z in product(range(3),repeat=n*r):
                integrated_loss(rows,slots,z,n,op.mutate)
                c+=1
    for eps in product([F(0),F(1,3),F(1,2),F(3,4),F(1)],repeat=3):
        for i,j,r in product(range(6),range(6),(1,2,7)):
            x=[0]*6
            y=[0]*6
            x[i]=1
            y[j]=r
            quotient(3,list(eps),[3*a for a in x],[3*a for a in y])
    for k in range(2,70):
        for y,z in product(range(1,9),range(1,41)):
            if not y<=z<k*y:continue
            a=isqrt(k*y//z)
            assert 1<=a<=isqrt(k)
            assert (a*z*(a+1)+(k-a)*y)**2<=4*k*y*z*(a+1)**2
            assert comb(k,a)<=comb(k,isqrt(k))
        assert F(2,3)>F(1,24)*(3+F(51,4))
        assert F(51,4)**2>=162
        assert 1-3*(1-F(8,9))==F(2,3)
    assert c>0
    print(f"{c} filtered row systems, quotient inequalities, contraction constants")


if __name__=="__main__":
    main()
