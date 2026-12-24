"""Check 3: regenerate the CNF of every ledger line of runs_23_32.csv; rerun covers and quick coarse cubes."""
import sys,csv,os; from ref_u import GA; from sv import *
sys.path.insert(0,GA); import rowtypes as R,certify2 as c
R.assume_table(); A,_=c.minimal_assumptions(23,32,76); print('assumed',A,flush=True); PL={'/'.join(map(str,x[0])):x for x in c.plan(23,32,76)}
rows=list(csv.reader(open(GA+'/runs_23_32.csv')))[1:]; bad=n=0; run=[]
import henc
from collections import Counter
cnt=Counter(); q=sorted((float(r[8]),i) for i,r in enumerate(rows) if r[0]=='coarse' and r[7]=='s VERIFIED UNSAT'); quick={i for _,i in q[:20]}|{q[j][1] for j in(30,40,50,55)}
for i,r in enumerate(rows):
    f=W+'c.cnf'; k,pf,w,t=r[:4]
    if k=='profile-cover': a=('pc',23,32,76,[x[0] for x in PL.values()])
    else:
        p,s,T,o=PL[pf]; d=next((x for x in o if c.pfmt(x)==w),None)
        if k=='p-cover': a=('pv',23,32,p,sorted({x[2] for x in T}),o)
        elif k=='coarse': a=('pk',23,32,p,s,T,d)
        elif k=='type-cover': a=('tc',23,32,p,s,T,d,c.split(23,32,p,s,T,d))
        else: a=('cu',23,32,p,henc.parse(','.join(map(str,p)),t)[1])
    c.make(a).write(f); g=sha(f)==r[4]; cnt[k,g]+=1
    if not g: print('HASH DIFFERS',r[:5],flush=True)
    if k in('profile-cover','p-cover','type-cover') or i in quick:
        v,ph,nb,s=solve(f); cnt[k,'rerun',v,ph==r[5]]+=1
        if v!='s VERIFIED UNSAT': print(k,pf,w,v,flush=True)
    os.remove(f)
for z in sorted(cnt.items(),key=str): print(*z)
print('DONE')
