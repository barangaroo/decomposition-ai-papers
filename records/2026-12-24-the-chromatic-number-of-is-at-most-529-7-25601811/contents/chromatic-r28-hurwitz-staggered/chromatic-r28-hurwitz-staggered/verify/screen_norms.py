#!/usr/bin/env python3
"""Computational result 5 check: among sublattices qL of the Hurwitz order (q a Hurwitz integer, index |q|^4), the
smallest index for which the odd gap dist(q, 2V)^2 exceeds the threshold 12 sqrt7 - 19 (about 12.749)
of the staggered criterion with the Leech data of Lemma 3 is |q|^2 = 23, index 529.
For each norm N <= 23 every q up to signs and order of coordinates is tested (the 24-cell is invariant
under these), with the exact Euclidean distance to the 24-cell from an active-set computation in
rational arithmetic. Right multiplication by units preserves L and V, so dist(qu,2V) = dist(q,2V).
Run without -O (about 2 minutes)."""
import sys
if not __debug__:
    sys.exit("Verification requires assertions: run without -O")

from fractions import Fraction as F
import itertools
# facets of P: |y_i|<=1 (8), sum s_i y_i <= 2 (16)
facets=[]
for i in range(4):
    for s in (1,-1):
        a=[0]*4; a[i]=s; facets.append((a,F(1)))
for s in itertools.product((1,-1),repeat=4):
    facets.append((list(s),F(2)))
def dot(a,b): return sum(F(x)*F(y) for x,y in zip(a,b))
def solve(A,b):
    n=len(A); M=[list(map(F,A[i]))+[F(b[i])] for i in range(n)]
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return None
        M[c],M[p]=M[p],M[c]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                f=M[r][c]/M[c][c]; M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    return [M[i][n]/M[i][i] for i in range(n)]
def dist2(p):
    p=list(map(F,p))
    if all(dot(a,p)<=b for a,b in facets): return F(0)
    best=None
    for k in range(1,5):
        for S in itertools.combinations(range(len(facets)),k):
            A=[facets[i][0] for i in S]; b=[facets[i][1] for i in S]
            # projection y = p - A^T lam, A A^T lam = A p - b
            G=[[dot(A[i],A[j]) for j in range(k)] for i in range(k)]
            rhs=[dot(A[i],p)-b[i] for i in range(k)]
            lam=solve(G,rhs)
            if lam is None or any(l<0 for l in lam): continue
            y=[p[t]-sum(lam[i]*A[i][t] for i in range(k)) for t in range(4)]
            if all(dot(a,y)<=bb for a,bb in facets):
                d=sum((p[t]-y[t])**2 for t in range(4))
                if best is None or d<best: best=d
    return best
res={}
for N in range(1,24):
    cands=set()
    for v in itertools.product(range(0,5),repeat=4):
        if sum(x*x for x in v)==N: cands.add(tuple(sorted(v,reverse=True)))
    for v in itertools.product(range(0,5),repeat=4):
        w=tuple(F(2*x+1,2) for x in v)
        if sum(x*x for x in w)==N: cands.add(tuple(sorted(w,reverse=True)))
    best=max(((dist2(q),q) for q in cands),default=None)
    ok = best is not None and (best[0]+19)**2>1008
    res[N]=best
    assert ok == (N == 23), N
    print(N, 'index',N*N, 'max dist^2 over q =', best[0] if best else None, 'at', [str(x) for x in best[1]] if best else None, 'feasible' if ok else 'no')
assert res[23][0] == 13 and all(res[N][0] <= F(37, 3) for N in range(1, 23))
print("smallest index of a Hurwitz similarity sublattice satisfying the criterion: 529 (|q|^2 = 23, dist^2 = 13); |q|^2 <= 22 gives dist^2 <= 37/3 (maximum at |q|^2 = 21)")
