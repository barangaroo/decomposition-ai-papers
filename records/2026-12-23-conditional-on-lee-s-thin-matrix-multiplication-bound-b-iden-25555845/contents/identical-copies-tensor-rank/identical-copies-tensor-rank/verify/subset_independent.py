"""Independent slice containment for Lemma 14 by exact elimination over Q, F2, F3 and F5."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import sys
from itertools import product
from math import comb
from fractions import Fraction as F
from argparse import ArgumentParser



def reduce_column(column,span,prime):
    col={x:F(1) for x in column}
    while col:
        i=min(col)
        if i not in span:
            return i,{x:(y/col[i] if not prime else (int(y)*pow(int(col[i]),-1,prime))%prime)
                      for x,y in col.items()}
        t=col[i]
        for x,y in span[i].items():
            a=col.get(x,0)-t*y
            if prime:a%=prime
            if a:col[x]=a
            else:col.pop(x,None)
    return None,None


def solve(k,p,h,prime,drop):
    # Contract the last physical slot. Generate all admissible three-way columns
    # in A,B,D using masks, and eliminate without prescribing coefficients.
    small=[x for x in range(1<<k) if x.bit_count()==p]
    large=[x for x in range(1<<k) if x.bit_count()==p+1]
    left=[]
    right=[]
    for mask,i,b in product(small,range(k),range(h)):
        if mask>>i&1:
            left.append([((i,a),(a,b,mask)) for a in range(h)])
    for mask,a in product(large,range(h)):
        right.append([((j,b),(a,b,mask^(1<<j)))
                     for j,b in product(range(k),range(h)) if mask>>j&1])
    assert len(left)+len(right)==h*(p*comb(k,p)+comb(k,p+1))
    if drop:right.pop()
    span={}
    for families,side in ((left,0),(right,1)):
        for v in families:
            for other in product(range(k),range(h)):
                i,vec=reduce_column([((other,x,d) if side else (x,other,d)) for x,d in v],span,prime)
                if vec:span[i]=vec
    for i,S in product(range(k),small):
        col=[((i,a),(i,b),(a,b,S)) for a,b in product(range(h),repeat=2)]
        assert reduce_column(col,span,prime)[0] is None,"missing tagged slice"
    return k*len(small)


def symmetry(mod):
    # Coded scalar vector has coordinates in its prime field.
    total=0
    for u,v,w in product(range(mod),repeat=3):
        for ijl in product(range(3),repeat=3):
            got=0
            for mask in range(1,8):
                vec=(u*(mask&1),v*((mask>>1)&1),w*((mask>>2)&1))
                i,j,l=ijl
                got+=(-1 if mask.bit_count()==2 else 1)*vec[i]*vec[j]*vec[l]
            assert (got-(u*v*w if len(set(ijl))==3 else 0))%mod==0
            total+=1
    return total


def main():
    ap=ArgumentParser()
    ap.add_argument("--drop",action="store_true")
    args=ap.parse_args()
    total=sum(solve(k,p,h,prime,args.drop)
              for prime in (0,2,3,5)
              for h in (1,2)
              for k in range(1,6) for p in range(k))
    assert total>0
    n=sum(symmetry(p) for p in (2,3,5))
    assert n>0
    print(f"placed {total} slices in the list span over Q and three prime fields, {n} symmetry coordinates")


if __name__=="__main__":
    main()
