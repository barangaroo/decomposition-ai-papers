"""Degree-pair filter.  See README.md.  Usage: filter_pairs.py m n e jobs"""
import sys,time,itertools
from bounds import u
from collections import Counter
from ortools.sat.python import cp_model
from multiprocessing import Pool
def seqs(m,n,e):
    out=[]
    def go(j,last,s,pre):
        if j==n:
            if s==e: out.append(tuple(pre))
            return
        for d in range(last,(e-s)//(n-j)+1):
            if s+d<e-u(m,n-j-1): continue
            pre.append(d); go(j+1,d,s+d,pre); pre.pop()
    go(0,0,0,[]); return out
def mk(m,n,e): return lambda a,b: e-u(m-a,n-b)
def pairs_ok(r,c,req):
    pr=[0]; pc=[0]
    for x in r: pr.append(pr[-1]+x)
    for x in c: pc.append(pc[-1]+x)
    return all(pr[a]+pc[b]>=req(a,b) for a in range(len(r)) for b in range(len(c)) if a+b)
def vtypes(d,others,avail,side,req,far):
    # vertex of degree d; multiset of neighbour degrees; side 0: vertex is a column (nbrs rows): req(s,1); side 1: vertex is a row
    # reach: sum(nbr-1) = #2-step; 3-step count handled elsewhere
    res=[]
    for t in itertools.combinations_with_replacement(others,d):
        cnt=Counter(t)
        if any(cnt[k]>avail[k] for k in cnt): continue
        s=d; good=True
        for i,x in enumerate(t):
            s+=x-1
            if s<(req(i+1,1) if side==0 else req(1,i+1)): good=False;break
        if good and sum(x-1 for x in t)<=far: res.append(cnt)
    return res
def test(args):
    r,c,m,n,e=args; req=mk(m,n,e)
    R=Counter(r);C=Counter(c)
    M=cp_model.CpModel()
    rt=[(d,t) for d in R for t in vtypes(d,sorted(C),C,1,req,m-1)]
    ct=[(k,t) for k in C for t in vtypes(k,sorted(R),R,0,req,n-1)]
    x=[M.NewIntVar(0,R[d],'') for d,_ in rt]; y=[M.NewIntVar(0,C[k],'') for k,_ in ct]
    for d in R: M.Add(sum(v for v,(dd,_) in zip(x,rt) if dd==d)==R[d])
    for k in C: M.Add(sum(v for v,(kk,_) in zip(y,ct) if kk==k)==C[k])
    for d in R:
        for k in C: M.Add(sum(v*t[k] for v,(dd,t) in zip(x,rt) if dd==d)==sum(v*t[d] for v,(kk,t) in zip(y,ct) if kk==k))
    S=lambda t:sum((k-1)*a for k,a in t.items())
    # distance-3 from columns / rows, summed over classes
    for k in C: M.Add(sum(v*t[k]*S(t) for v,(d,t) in zip(x,rt))<=C[k]*(m+k*(k-2)))
    for d in R: M.Add(sum(v*t[d]*S(t) for v,(k,t) in zip(y,ct))<=R[d]*(n+d*(d-2)))
    # pair caps (C4)
    for a in C:
        for b in C:
            if a<=b: M.Add(sum(v*(t[a]*t[b] if a<b else a and t[a]*(t[a]-1)//2) for v,(d,t) in zip(x,rt))<=(C[a]*C[b] if a<b else C[a]*(C[a]-1)//2))
    for a in R:
        for b in R:
            if a<=b: M.Add(sum(v*(t[a]*t[b] if a<b else t[a]*(t[a]-1)//2) for v,(k,t) in zip(y,ct))<=(R[a]*R[b] if a<b else R[a]*(R[a]-1)//2))
    s=cp_model.CpSolver(); s.parameters.num_workers=1; s.parameters.max_time_in_seconds=20
    return s.StatusName(s.Solve(M))
if __name__=='__main__':
    m,n,e=map(int,sys.argv[1:4]); req=mk(m,n,e)
    P=[(r,c,m,n,e) for c in seqs(m,n,e) for r in seqs(n,m,e) if pairs_ok(r,c,req)]
    print(len(P),'pairs',flush=True); t=time.time(); out=open(f'pairs_{m}_{n}_{e}.txt','w'); st=Counter()
    with Pool(int(sys.argv[4])) as p:
        for a,s in zip(P,p.imap(test,P,chunksize=8)):
            st[s]+=1
            if s!='INFEASIBLE': print(dict(Counter(a[0])),'|',dict(Counter(a[1])),s,file=out,flush=True)
    print(m,n,e,st,time.time()-t)
