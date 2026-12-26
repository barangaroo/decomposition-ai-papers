#!/usr/bin/env python3
"""Referee 2, check 7: own lists (lists.py) + own encoder (ownenc.py), plain cadical verdicts, (22,33) at 76 edges.
usage: ownrun.py WORK fine N SEED SYM BALL TIMEOUT | coarse INDEX,INDEX,.. SYM BALL TIMEOUT"""
import sys,random,time
import lists as L,ownenc as O
from owntest import solve
from collections import Counter
m,n,E=22,33,76; U,_=L.readassumes(m,n); mode=sys.argv[2]; sym,ball,to=[int(x) for x in sys.argv[-3:]]; C=Counter(); jobs=[]
co=[]
for q in L.parts(E-2*n):
    q=tuple(a+2 for a in q); A=L.types(m,n,E,q,U)
    for d in sorted(L.pd(m,n,q,A)): co.append((q,A,d))
if mode=="fine":
    al=[(q,D) for q,A,d in co if q==(3,)*10 and d in(((4,6),(5,14),(6,2)),((4,7),(5,12),(6,3))) for D in sorted(L.td(m,n,q,A,d))]
    print("own fine list",len(al)); 
    for q,D in random.Random(int(sys.argv[4])).sample(al,int(sys.argv[3])): jobs.append((D,dict(prof=q,rows=[t for t,c in D for _ in range(c)])))
else:
    for i in map(int,sys.argv[3].split(",")):
        q,A,d=co[i]; a={}
        for t,p in A.items(): a.setdefault(p,set()).add(t[1:])
        jobs.append(((q,d),dict(prof=q,pd=[p for p,c in d for _ in range(c)],allowed=a)))
for name,k in jobs:
    t=time.time(); r,_=solve(O.build(m,n,sym=bool(sym),ball=bool(ball),**k)[0].text(),"own%d%s%d%d"%(m,mode,sym,ball),to); C[{20:"UNSAT",10:"SAT",None:"timeout"}.get(r,r)]+=1
    print(name,{20:"UNSAT",10:"SAT !!!",None:"timeout"}.get(r,r),"%.1f"%(time.time()-t),flush=True)
print("SUMMARY",mode,"sym",sym,"ball",ball,"timeout",to,dict(C))
