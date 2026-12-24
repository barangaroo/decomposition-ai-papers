#!/usr/bin/env python3
"""Referee 2: sensitivity of the cover CNFs.  Remove one listed item at a time: the cover must become SAT.  Also enumerate all
solutions of each p-cover of (22,33) with an empty list: must be exactly the referee's p-distributions.   usage: leaveout.py DIR"""
import sys,os,random; sys.path.insert(0,sys.argv[1])
import rowtypes as R,certify2 as C
from pysat.solvers import Solver
R.ASSUMED.update({(21,32):72,(22,31):72}); PL=C.plan(22,33,76)
def sat(cl):
    if any(not c for c in cl): return False
    with Solver("cd15",bootstrap_with=cl) as s: return s.solve()
def loo(mk,L,idx,name):
    r=[sat(mk(L[:i]+L[i+1:]).cl) for i in idx]; print(name,"items",len(L),"tried",len(r),"cover SAT after removal",sum(r),"NOT DETECTED",len(r)-sum(r),flush=True)
P=[x[0] for x in PL]; loo(lambda L:C.make(("pc",22,33,76,L)),P,range(len(P)),"profile cover")
tot=0
for p,s,T,o in PL:
    ps=sorted({t[2] for t in T})
    if o: loo(lambda L:C.make(("pv",22,33,p,ps,L)),o,range(len(o)),"p-cover %s"%(p,))
    e=C.make(("pv",22,33,p,ps,[])); nv=22*len(ps); n=0
    if all(e.cl):
        with Solver("g4",bootstrap_with=e.cl) as sv:
            seen=set()
            while sv.solve():
                m=[x for x in sv.get_model() if 0<x<=nv]; seen.add(tuple(sorted(ps[(x-1)%len(ps)] for x in m))); sv.add_clause([-x for x in m]); n+=1
        assert n==len(seen)
        want={tuple(sorted(q for q,c in d.items() for _ in range(c))) for d in o}
        if seen!=want: print("  ENUMERATION DIFFERS",p,len(seen),len(want))
    tot+=n
print("solutions of all p-covers with empty lists:",tot)
p,s,T,o=PL[-1]; rng=random.Random(1)
for d in ({4:6,5:14,6:2},{4:7,5:12,6:3}):
    L=C.split(22,33,p,s,T,d); loo(lambda X:C.make(("tc",22,33,p,s,T,d,X)),L,rng.sample(range(len(L)),25),"type cover %s"%d)
