#!/usr/bin/env python3
"""ownlp.py m n e : own upper bound proof by the configuration LP, no SAT, no code and no bounds of other threads.
Bounds: ../bounds.Table with the cells certified in ../cert_g10.csv (own encoder + cake_lpr), star lemma and deletion.  Lists: Side (cfg.py).  LP over live configurations of both sides:
 sum y = m, sum deg y = e, sum y' = n, sum deg y' = e, and for every side x, column type q, row type t in q: (rows of type t on columns of type q counted from the rows) = (the same counted from the columns, which are roots of the other side).
Certificate: integer vector z with z.column <= 0 for every live configuration and z.rhs > 0; checked in python integers."""
import sys,os,json,csv
from collections import Counter,defaultdict
from functools import lru_cache
H=os.path.dirname(os.path.abspath(__file__)); m,n,e=map(int,sys.argv[1:4]); src=open(H+'/cfg.py').read(); sys.path.insert(0,H+'/..')
from bounds import Table
T=Table('g10')
for r in csv.DictReader(open(H+'/../cert_g10.csv')):
    if r['status']=='UNSAT' and (int(r['m']),int(r['n']))!=(m,n): T.setcert(int(r['m']),int(r['n']),int(r['E'])-1)
if os.path.exists(H+'/ownlp.csv'):
    for r in csv.DictReader(open(H+'/ownlp.csv')):
        k=(int(r['m']),int(r['n']))
        if k!=(m,n): T.setcert(*k,min(T.U(*k),int(r['e'])-1))
U=lambda a,b:0 if min(a,b)<=0 else T.U(a,b)
exec('import itertools\n'+src[src.index('class Side'):src.index('import types as _t')])
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
S=[Side(m,n),Side(n,m)]; L=live2(S[0].F,S[1].F); print((m,n),'e',e,'min degrees',S[0].dr,S[0].dc,'configurations',len(S[0].F),len(S[1].F),'live',len(L[0]),len(L[1]),flush=True)
def cols():
    for x in (0,1):
        for t,g in sorted(L[x]):
            c=Counter({(x,'n'):1,(x,'e'):len(t)})
            for q in g: c[x,t,q]+=1
            q=pcol((t,g))
            for u in q: c[1-x,u,q]-=1
            yield x,c
rhs={(0,'n'):m,(0,'e'):e,(1,'n'):n,(1,'e'):e}; ok=False; z={}
if not L[0] or not L[1]: ok=True; print('no live configuration')
else:
    C=list(cols()); rid={}; I=[];J=[];V=[]
    for j,(x,c) in enumerate(C):
        for k,v in c.items():
            if v: I.append(rid.setdefault(k,len(rid))); J.append(j); V.append(v)
    A=sp.csr_matrix((V,(I,J)),shape=(len(rid),len(C))); b=np.array([rhs.get(k,0) for k in rid],float); r=linprog(-b,A_ub=A.T.tocsr(),b_ub=np.zeros(len(C)),bounds=[(-1,1)]*len(rid),method='highs'); print('LP',r.status,-r.fun if r.status==0 else None)
    if r.status==0 and -r.fun>1e-7:
        for mu in (1,2,3,4,6,12,60,1000,10**5,10**7):
            y=[int(round(v*mu)) for v in r.x]; ks=list(rid); z=dict(zip(ks,y))
            for x in (0,1):
                w=max(sum(z.get(k,0)*v for k,v in c.items()) for s,c in C if s==x); z[x,'n']-=max(0,w)
            if all(sum(z.get(k,0)*v for k,v in c.items())<=0 for _,c in C) and sum(z.get(k,0)*v for k,v in rhs.items())>0: ok=True; break
print('PROVED: no graph with',e,'edges' if ok else 'edges NOT PROVED by the LP alone')if ok else print('not proved by the LP alone')
if ok:
    new=not os.path.exists(H+'/ownlp.csv')
    with open(H+'/ownlp.csv','a') as f:
        if new: f.write('m,n,e,live_rows,live_columns,total\n')
        f.write(f"{m},{n},{e},{len(L[0])},{len(L[1])},{sum(z.get(k,0)*v for k,v in rhs.items())}\n")
