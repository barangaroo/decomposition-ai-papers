#!/usr/bin/env python3
"""Referee: SAT/UNSAT of encode_col (union over its cases) against the referee's brute force, m=4..7,
and against ref_solve for m=8,9."""
import sys
sys.dont_write_bytecode=True
sys.path.append("/home/user/decomposition.ai/research/campaign/g10-c")
import encode_col as ec, ref_small as S, ref_solve as R
from pysat.solvers import Solver
def th(m,n,E,big):
    for w,t in ec.cases(m,n,E,big):
        enc,_=ec.build(m,n,E,big,w,t)
        if any(not c for c in enc.clauses): continue
        with Solver("cadical153",bootstrap_with=enc.clauses) as s:
            if s.solve(): return True
    return False
for m in range(4,10):
    cnt={}
    for big in (0,4,5):
        if big>m: continue
        for t3 in range(0 if big else 1,4):
            fail=0
            for t2 in range(0,14):
                b=S.brute(m,[2]*t2+[3]*t3+([big] if big else [])) if m<=7 else R.solve(m,t2,t3,big,log=lambda *z:None,workers=1).get("SAT",0)>0
                a=th(m,t2+t3+(big>0),2*t2+3*t3+big,big); assert a==b,(m,t2,t3,big,a,b); cnt[b]=cnt.get(b,0)+1; fail+=not b
                if fail>=2: break
    print("m=%d"%m,"agree",cnt,"vs","brute force" if m<=7 else "ref_solve",flush=True)
