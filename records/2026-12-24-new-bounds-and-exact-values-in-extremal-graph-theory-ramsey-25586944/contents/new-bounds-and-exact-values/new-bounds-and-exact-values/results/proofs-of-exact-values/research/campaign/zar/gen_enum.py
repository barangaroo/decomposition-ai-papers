# side enumeration: L lines (sizes s_j), P points; e incidences.
import sys,itertools,time
from math import comb
from ortools.sat.python import cp_model
P,L,e=map(int,sys.argv[1:4])   # points, lines
C2=lambda x:x*(x-1)//2
def seqs(n,tot,cap,kmax):
    # multisets as dict size->count, sum=tot, sum C2<=cap
    out=[]
    def rec(k,n,t,c,cur):
        if n==0:
            if t==0: out.append(dict(cur))
            return
        if k<0 or t<0 or t>k*n: return
        q,r=divmod(t,n)
        if n*C2(q)+r*q>c: return
        for x in range(n,-1,-1):
            if x*k<=t and x*C2(k)<=c:
                rec(k-1,n-x,t-x*k,c-x*C2(k),cur+([(k,x)] if x else []))
    rec(kmax,n,tot,cap,[])
    return out
def types(sq,reach):
    ks=sorted(sq,reverse=True); T=[]
    def rec(i,left,cur):
        if i==len(ks): T.append(tuple(cur)); return
        k=ks[i]
        for x in range(sq[k]+1):
            if x*(k-1)>left: break
            rec(i+1,left-x*(k-1),cur+[x])
    rec(0,reach,[]); return ks,T
def feas(sq,npts,reach):
    ks,T=types(sq,reach)
    m=cp_model.CpModel(); v=[m.NewIntVar(0,npts,'') for _ in T]
    m.Add(sum(v)==npts)
    for i,k in enumerate(ks):
        m.Add(sum(t[i]*x for t,x in zip(T,v) if t[i])==k*sq[k])
        m.Add(sum(C2(t[i])*x for t,x in zip(T,v) if t[i]>1)<=C2(sq[k]))
        for j in range(i):
            m.Add(sum(t[i]*t[j]*x for t,x in zip(T,v) if t[i]*t[j])<=sq[k]*sq[ks[j]])
    s=cp_model.CpSolver(); s.parameters.num_workers=1; s.parameters.max_time_in_seconds=60
    r=s.Solve(m); return s.StatusName(r),len(T)
if __name__=='__main__':
    from multiprocessing import Pool
    S=seqs(L,e,C2(P),P); print(P,L,e,'sequences',len(S),flush=True)
    t=time.time()
    with Pool(4) as p: R=p.starmap(feas,[(s,P,P-1) for s in S])
    from collections import Counter
    print(Counter(r[0] for r in R),time.time()-t)
    for s,r in zip(S,R):
        if r[0]!='INFEASIBLE': print(r[0],s,'cap slack',C2(P)-sum(C2(k)*c for k,c in s.items()))
