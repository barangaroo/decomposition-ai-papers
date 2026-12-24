#!/usr/bin/env python3
"""LOW orbits recomputed with an invariant, not a group closure: for a set LOW, record per group the sorted pair of hit counts of its two ball lines,
then sort the groups.  The invariant is complete, since the ball group is (S2 wr S2) wr S4.  Then compare with enc.orbits() and check that degree tables of
the nine cases have 7 threes + 16 fours; that enc.build gives exactly the intended fixed pairs; and that each cardinality is exactly 2d."""
import itertools as I,os,sys
def inv(L): return tuple(sorted(tuple(sorted(sum(4+4*g+2*l<=v<6+4*g+2*l for v in L) for l in(0,1))) for g in range(4)))
cl={}
for s in range(4):
    for L in I.combinations(range(4,20),s): cl.setdefault((s,inv(L)),[]).append(L)
print(len(cl),'classes'); 
for k,v in cl.items(): print(k,len(v),v[0])
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))+'/..'); import enc
from pysat.solvers import Cadical153
rep=enc.orbits(); assert sorted((len(r),inv(r)) for r in rep)==sorted(cl); print('enc.orbits: one representative of each class')
ORD=list(I.combinations(range(23),2)); var={p:i+1 for i,p in enumerate(ORD)}
ball=[(0,1,2,3)]+[(g,4+4*g+a,5+4*g+a) for g in range(4) for a in(0,2)]
J={p for l in ball for p in I.combinations(l,2)}
fix={}
for p in ORD:
    if p[0]<4 or (p[1]<20 and p[0]//4==p[1]//4): fix[p]=p in J
for r in rep:
    top,c=enc.build(r,False); units=[x[0] for x in c if len(x)==1 and abs(x[0])<=253]
    assert {ORD[abs(u)-1]:u>0 for u in units}==fix
    # cardinalities: only the clauses that use counter variables and P variables (no T) concern degrees
    nT=253+1771; card=[x for x in c if any(abs(l)>nT for l in x)]; deg={v:3 if v<4 or v in r or (v>=20 and v-20<3-len(r)) else 4 for v in range(23)}
    assert sum(deg.values())==85 and list(deg.values()).count(3)==7
    used=0
    for v in range(4,23):
        vs=[var[tuple(sorted((u,v)))] for u in range(23) if u!=v]
        # exercise the counter of v alone: other counters touch other rows, so give only v's component
        # counters are emitted per v in order; isolate by variable connectivity through aux variables
        par={}
        def find(a):
            while par.setdefault(a,a)!=a: a=par[a]
            return a
        for x in card:
            ax=[abs(l) for l in x if abs(l)>nT]
            for b in ax[1:]: par[find(ax[0])]=find(b)
        groups={}
        for x in card:
            a=next(abs(l) for l in x if abs(l)>nT); groups.setdefault(find(a),[]).append(x)
        # pysat emits 'at least' and 'at most' with separate auxiliaries, so v may own two components
        G=[g for g in groups.values() if {abs(l) for x in g for l in x if abs(l)<=nT}<=set(vs)]; assert 1<=len(G)<=2; used+=len(G)
        with Cadical153(bootstrap_with=sum(G,[])) as q:
            for n in range(23):
                assert q.solve(assumptions=[w if i<n else -w for i,w in enumerate(vs)])==(n==2*deg[v])==q.solve(assumptions=[w if i>=22-n else -w for i,w in enumerate(vs)])
    assert used==len(groups)
    print(r,'fixed pairs ok (%d), degree counters exactly 2d ok'%len(fix),flush=True)
