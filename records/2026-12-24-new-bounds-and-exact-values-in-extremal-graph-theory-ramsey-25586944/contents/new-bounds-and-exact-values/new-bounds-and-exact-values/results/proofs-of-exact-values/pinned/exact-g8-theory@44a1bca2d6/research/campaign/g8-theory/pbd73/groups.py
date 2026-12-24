"""Subgroups of GL(2,3) on S = nonzero vectors of F_3^2, and all G-sets T of size 65 allowed by the order-3 rule (see README)."""
import itertools, sys
from functools import lru_cache
Vv=[(x,y) for x in range(3) for y in range(3) if (x,y)!=(0,0)]; ix={v:i for i,v in enumerate(Vv)}
def act(M,v): return ((M[0]*v[0]+M[1]*v[1])%3,(M[2]*v[0]+M[3]*v[1])%3)
GL=[M for M in itertools.product(range(3),repeat=4) if (M[0]*M[3]-M[1]*M[2])%3]
P={tuple(ix[act(M,v)] for v in Vv):M for M in GL}; E=tuple(range(8)); EL=sorted(P)
mul=lambda p,q: tuple(p[i] for i in q)          # p after q
inv=lambda p: tuple(sorted(range(8),key=lambda i:p[i]))
def order(p):
    k=1;q=p
    while q!=E: q=mul(p,q);k+=1
    return k
def gen(gs):
    S={E};F=[E]
    while F:
        N=[]
        for x in F:
            for g in gs:
                y=mul(g,x)
                if y not in S: S.add(y);N.append(y)
        F=N
    return frozenset(S)
conj=lambda H,g: frozenset(mul(mul(g,h),inv(g)) for h in H)
def subgroups(G):
    G=list(G);A={gen([])}|{gen([a]) for a in G};new=set(A)
    while new:
        n2=set()
        for H in new:
            for a in G:
                if a not in H:
                    K=gen(list(H)+[a])
                    if K not in A: A.add(K);n2.add(K)
        new=n2
    return A
def classes(A,G):
    A=set(A);out=[]
    while A:
        H=min(A,key=lambda h:(len(h),sorted(h)));out.append(H)
        for g in G: A.discard(conj(H,g))
    return sorted(out,key=len)
def cosets(G,H):
    """permutation action of G on G/H: dict g -> tuple"""
    seen={};reps=[]
    for x in sorted(G):
        c=frozenset(mul(x,h) for h in H)
        if c not in seen: seen[c]=len(reps);reps.append(x)
    return {g:tuple(seen[frozenset(mul(mul(g,r),h) for h in H)] for r in reps) for g in G}
TR=[(i,j,k) for i,j,k in itertools.combinations(range(8),3) if all(sum(Vv[t][c] for t in (i,j,k))%3==0 for c in (0,1))]
assert len(TR)==8
FORB=[q for t in TR for q in itertools.combinations(t,2)]
def gsets(G,n=65,maxfix=25):
    """multisets of transitive G-sets (G/H) of total size n with allowed fixed-point numbers"""
    Hs=classes(subgroups(G),G); acts=[cosets(G,H) for H in Hs]; sz=[len(G)//len(H) for H in Hs]
    cl=[]                                                # elements up to conjugacy, prime order
    for g in sorted(G):
        if order(g) in (2,3) and not any(any(mul(mul(x,g),inv(x))==c for x in G) for c in cl): cl.append(g)
    fx=[[sum(a[g][i]==i for i in range(s)) for g in cl] for a,s in zip(acts,sz)]
    ok=[]
    def fin(f):
        for g,x in zip(cl,f):
            if order(g)==3 and x not in (2,11,14): return False
            if order(g)==2 and x+sum(g[i]==i for i in range(8))>maxfix: return False
        return True
    def rec(i,left,m,f):
        if i<0:
            if left==0 and fin(f): ok.append(tuple(m))
            return
        for k in range(left//sz[i],-1,-1):
            nf=[p+k*q for p,q in zip(f,fx[i])]
            if any(q>(14 if order(g)==3 else maxfix) for g,q in zip(cl,nf)): continue
            rec(i-1,left-k*sz[i],[(i,k)]+m if k else m,nf)
    rec(len(Hs)-1,65,[],[0]*len(cl)); return Hs,acts,sz,ok
if __name__=='__main__':
    for G in sorted(classes(subgroups(EL),EL),key=len,reverse=True):
        os_=sorted(order(g) for g in G); orb=[]; left=set(range(8))
        while left:
            x=min(left);o={g[x] for g in G};orb.append(len(o));left-=o
        if len(G)<6: continue
        Hs,acts,sz,ok=gsets(G); print('order',len(G),'element orders',{k:os_.count(k) for k in set(os_)},'on S',sorted(orb),'subgroup classes',len(Hs),'T-structures',len(ok),flush=True)
