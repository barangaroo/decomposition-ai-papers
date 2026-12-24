#!/usr/bin/env python3
"""Referee 2: which assumed atoms does THEIR plan use?  (imports the thread's code on purpose)"""
import sys,os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),".."))
import rowtypes as R,certify2 as C
R.assume_table(); allv=dict(R.ASSUMED)
for m,n,E in ((22,33,76),(23,31,75),(23,33,78)):
    R.ASSUMED.clear(); R.ASSUMED.update(allv)
    a,u=C.minimal_assumptions(m,n,E); PL=C.plan(m,n,E)
    print(m,n,E,"remaining ASSUMED dict",a,"plan pdists",sum(len(x[3]) for x in PL))
    f=os.path.join(C.HERE,"assumes_%d_%d.csv"%(m,n)); L=["%d,%d,%d,ex(%d;%d),%d,%s"%(m,n,E,x,y,v,w) for (x,y),(v,w) in sorted(u.items())]
    print("  assumes file reproduced:",open(f).read().split("\n")[1:-1]==L)
    # weaken each remaining atom by +1: does the plan change?
    ref=repr(PL)
    for k in a:
        s=R.ASSUMED[k]; R.ASSUMED[k]=s+1
        try: print("  weaken",k,s+1,"pdists",sum(len(x[3]) for x in C.plan(m,n,E)))
        except AssertionError as e: print("  weaken",k,"-> Lemma 1 fails")
        R.ASSUMED[k]=s
