#!/usr/bin/env python3
"""Independent recomputation of the Row-7 lower bounds (Theorem 2A-1 + 2A-2 of the project report)
and of Zuiddam's Prop. 7 table, for A_{d,n}.
U_{d,n}(x,y;k) = min over k-subsets F of level x+y of |{I in level x : I <= K for some K in F}|.
Computed via Clements-Lindstrom compression (initial segments of an order); which order is
validated against brute force on every instance small enough (<= 2^20 subsets)."""
import itertools, sys
from functools import lru_cache
from math import comb

def levels(d,n):
    L={}
    for e in itertools.product(range(d),repeat=n):
        L.setdefault(sum(e),[]).append(e)
    return L

def down(K,x,d):
    # all I <= K componentwise with |I| = x
    res=[]
    def rec(i,rem,cur):
        if i==len(K):
            if rem==0: res.append(tuple(cur))
            return
        for t in range(min(K[i],rem)+1):
            cur.append(t); rec(i+1,rem-t,cur); cur.pop()
    rec(0,x,[]); return res

def colex_key(v):  # compare from last coordinate
    return tuple(reversed(v))

def U_compressed(Lxy,x,d,k,keyf,reverse):
    order=sorted(Lxy,key=keyf,reverse=reverse)
    S=set()
    for K in order[:k]: S.update(down(K,x,d))
    return len(S)

def U_brute(Lxy,x,d,k):
    sh=[frozenset(down(K,x,d)) for K in Lxy]
    best=None
    for F in itertools.combinations(range(len(Lxy)),k):
        s=len(frozenset().union(*[sh[i] for i in F]))
        if best is None or s<best: best=s
    return best

ORDERS={'colex_asc':(colex_key,False),'colex_desc':(colex_key,True),'lex_asc':(lambda v:v,False),'lex_desc':(lambda v:v,True)}

def validate(maxsub=2**18):
    good={o:True for o in ORDERS}; checked=0
    for d in range(2,6):
        for n in range(1,6):
            L=levels(d,n); D=n*(d-1)
            for x in range(0,D+1):
                for y in range(0,D+1-x):
                    Lxy=L[x+y]; h=len(Lxy)
                    if sum(comb(h,k) for k in range(1,h+1))>maxsub: continue
                    for k in range(1,h+1):
                        tb=U_brute(Lxy,x,d,k); checked+=1
                        for o,(kf,rv) in ORDERS.items():
                            if U_compressed(Lxy,x,d,k,kf,rv)!=tb: good[o]=False
    return good,checked

def bounds(d,n,keyf,rv):
    L=levels(d,n); D=n*(d-1)
    h=[len(L[s]) for s in range(D+1)]
    dim=d**n
    def dimN(m): return sum(h[m:]) if m<=D else 0
    Ucache={}
    def U(x,y,k):
        key=(x,y,k)
        if key not in Ucache: Ucache[key]=U_compressed(L[x+y],x,d,k,keyf,rv)
        return Ucache[key]
    best=(-1,None)
    for a in range(D+1):
        for b in range(D+1-a):
            c=D-a-b
            Lmu=h[a+b]  # trivial
            for (x,y,z) in set(itertools.permutations((a,b,c))):
                for k in range(1,h[z]+1):
                    Lmu=max(Lmu,h[z]-k+U(x,y,k))
            val=dimN(a+1)+dimN(b+1)+sum(h[:a+b])+Lmu
            if val>best[0]: best=(val,(a,b,c))
    # Zuiddam Prop 7 (Blaser m1=m2=m)
    z=max(2*dim+sum(h[:2*m-1])-2*sum(h[:m]) for m in range(1,D+2))
    # Blaser asymmetric m1,m2 (no R(mu) term)
    za=max(dim-dimN(m1+m2-1)+dimN(m1)+dimN(m2) for m1 in range(1,D+2) for m2 in range(1,D+2))
    return best,z,za

if __name__=='__main__':
    good,checked=validate()
    print("CL order validation vs brute force:",good,"instances",checked)
    kf,rv=[ORDERS[o] for o in ORDERS if good[o]][0]
    ZT1={(1,2):3,(1,3):5,(1,4):7,(1,5):9,(1,6):11,(2,2):7,(2,3):18,(2,4):33,(2,5):53,(2,6):78,
         (3,2):15,(3,3):57,(3,4):142,(3,5):285,(3,6):501,(4,2):33,(4,3):182,(4,4):601,(4,5):1509,(4,6):3166,
         (5,2):68,(5,3):576,(5,4):2507,(5,5):7824,(5,6):19782,(6,2):141,(6,3):1773,(6,4):10356,(6,5):40329,(6,6):121971}
    print("Table 1: n d | Zuiddam-printed | my Prop7 | Blaser-asym | NEW (a,b,c)")
    for n in range(1,7):
        for d in range(2,7):
            if d**n>50000: continue
            best,z,za=bounds(d,n,kf,rv)
            print(f"  n={n} d={d} | {ZT1[(n,d)]} | {z} | {za} | {best[0]} {best[1]}  {'+'+str(best[0]-ZT1[(n,d)]) if best[0]>ZT1[(n,d)] else ''}",flush=True)
    print("Table 2 row k=3 (A_{2,n}): n | Zuiddam | NEW | gain | % of deficit 3*2^n - Zuiddam")
    ZT2=[3,7,15,33,68,141,297,601,1230,2544]
    for n in range(1,int(sys.argv[1]) if len(sys.argv)>1 else 13):
        best,z,za=bounds(2,n,kf,rv)
        defi=3*2**n-z
        print(f"  n={n} | {z} | {best[0]} {best[1]} | +{best[0]-z} | {100*(best[0]-z)/defi:.2f}%",flush=True)
