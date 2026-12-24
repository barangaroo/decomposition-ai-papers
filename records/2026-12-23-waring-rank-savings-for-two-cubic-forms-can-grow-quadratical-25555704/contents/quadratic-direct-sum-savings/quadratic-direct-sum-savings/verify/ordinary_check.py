"""Test the grouped cuts, gradient arithmetic and reuse of the same partner."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from fractions import Fraction as Q
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


def graph(h,t,w):
    # Key=(index,i,j,c). Sum the block index in the identity from the two cuts.
    seen = Counter()
    for block,i,j,c in product(range(t),range(h),range(h),range(w)):
        seen[((i,j,c),(block,i),(block,j),c)] += 1
    want = Counter()
    for x,a,b,z in product(product(range(h),range(h),range(w)),
                           product(range(t),range(h)),
                           product(range(t),range(h)),range(w)):
        if a[0]==b[0] and a[1]==x[0] and b[1]==x[1] and z==x[2]:
            want[x,a,b,z] = 1
    assert seen == want
    return len(seen)


def cut(p,b,lam,which,mutate):
    # A,B,D contain respectively 3,3,1 vertices of K7.
    vertex = "AAABBBD"
    edges = Counter("".join(sorted((vertex[i],vertex[j])))
                    for i in range(7) for j in range(i))
    assert edges == {"AA":3,"BB":3,"AB":9,"AD":3,"BD":3}
    assert Q(49,4)*lam/3 < 2*p-2
    # Four oriented edges with unit vectors (x,y)+(z,w)/sqrt(sq).
    x = edges["AB"]*lam/3
    y = Q(b)
    z = 1+edges["AD"]*lam/3
    sq = x*x+y*y
    left = {"D",which}
    legs = [
        ("A","B",x,(1,0,0,0)),
        ("D","C",y,(0,1,0,0)),
        ("D","B",z,(0,0,x,y)),
        ("D","A",z,(0,0,-x,y)),
    ]
    coords = [Q(0)]*4
    for head,tail,cost,(u,v,l,r) in legs:
        assert sq*(u*u+v*v)+l*l+r*r==sq and u*l+v*r==0
        sign = int(head in left)-int(tail in left)
        if mutate and head=="D" and tail!="C":
            sign=0
        for i,val in enumerate((u,v,l,r)):
            coords[i] += sign*cost*val
    s=1 if which=="A" else -1
    assert coords == [s*x,y,s*x*z,y*z]
    delta = Q(1,1000)
    weight = sum(leg[2] for leg in legs)
    assert weight == 5*lam+2+b
    rhs = 2*p+1+weight*delta/2-z
    assert rhs>0 and sq>rhs**2

def aggregate(a,n,t,h,w):
    # Index i=(s,p,q), so n=g*h*h. Each triple below names
    # coefficient variables or basis coordinates, with no substitutions.
    assert n%(h*h)==0
    data = Counter()
    goal = Counter()
    groups = [set() for _ in range(4)]
    for i,j in product(range(n),range(t)):
        s,r=divmod(i,h*h)
        p,q=divmod(r,h)
        U=("U",j,s,p)
        V=("V",j,s,q)
        B,C=("B",i),("C",j)
        X=[("X",i,j,l) for l in range(a)]
        Z=[("Z",j,s,p,q,l) for l in range(w)]
        for x,y,z in product(X+[U],[B,V],[C]+Z):
            data[x,y,z]+=1
        for x in X:
            goal[x,B,C]+=1
        for z in Z:
            goal[U,V,z]+=1
            for x in X+[U]:
                data[x,B,z]-=1
                groups[0].add((i,z[-1]))
            for x in X:
                data[x,V,z]-=1
                groups[1].add((x[-1],z[-1]))
        for y in (B,V):
            data[U,y,C]-=1
            groups[2].add(U)
        for x in X:
            data[x,V,C]-=1
            groups[3].add(V)
    assert data==goal
    assert [len(g) for g in groups] == [n*w,a*w,n*t//h,n*t//h]
    return len(goal)


if __name__ == "__main__":
    parser=ArgumentParser()
    parser.add_argument("--base",action="store_true")
    parser.add_argument("--mutate",action="store_true")
    args=parser.parse_args()
    if args.base:
        assert graph(1,1,1)==1 and aggregate(1,1,1,1,1)==2
        print("Scalar direct sum and single-entry graph checked.")
    else:
        for side in ("A","B"):
            cut(9,8,Q(391,100),side,args.mutate)
            cut(11,9,Q(489,100),side,args.mutate)
        assert graph(2,3,2)==24 and graph(3,2,3)==54
        for h in (2,3):
            for g in (1,2):
                n=g*h*h
                for a in (1,n):
                    assert aggregate(a,n,3,h,3)==n*3*(a+3)
        print("Four price gradients, 78 graph entries, eight exact aggregations.")
