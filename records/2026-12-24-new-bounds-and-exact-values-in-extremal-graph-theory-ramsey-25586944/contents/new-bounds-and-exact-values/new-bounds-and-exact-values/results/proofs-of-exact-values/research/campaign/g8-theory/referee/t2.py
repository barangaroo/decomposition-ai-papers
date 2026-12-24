"""B2: full decision.  For every small cell and K = lowest legal .. ex+1: 'some profile CNF is SAT' versus own ex (plain SAT).
SAT models are decoded and checked.  args: seconds lo hi [star]"""
import time
from rlib import *
def decode(M,N,p,lits,C):
    rows=[(1<<len(p))-1]; c=len(p)
    for b,t in enumerate(p):
        for d in t: rows.append(1<<b|((1<<(d-1))-1)<<c); c+=d-1
    R=M-len(rows)
    for i in range(R): rows.append(sum(1<<(len(p)+j) for j in range(C) if lits[i*C+j]>0))
    return rows
def decide(P,E,M,N,K,U,mode,first=False):
    a,b=K-U(M-1,N),K-U(M,N-1); assert a>=1 and b>=1; w,L=P.profiles(M,N,K,a,b,U,mode); sat=0
    for p in L:
        top,cl=E.build(M,N,K,a,b,p,U,mode)
        with Solver('cadical153',bootstrap_with=cl) as S:
            if S.solve():
                sat+=1; m=S.get_model(); C=N-len(p); m=m+[-1]*(M*N-len(m)); g=decode(M,N,p,m,C)
                assert len(g)==M and edges(g)==K and girth8(g,N),(M,N,K,p)
                if first: break
    return len(L),sat
if __name__=='__main__':
    sec,lo,hi=float(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); P,E=load(); t0=time.time(); n=np_=0; bad=[]; cnt={}
    UU=star() if len(sys.argv)>4 else T
    for s in range(lo,hi+1):
        for m in range(2,s//2+1):
            q=s-m
            for K in range(max(UU(m-1,q),UU(m,q-1))+1,T(m,q)+2):
                if time.time()-t0>sec: continue
                out=[]
                for side,(M,N) in (('r',(m,q)),('c',(q,m))):
                    for mode in 'dw':
                        l,sa=decide(P,E,M,N,K,UU,mode); n+=1; np_+=l; out.append((side+mode,l,sa)); want=K<=T(m,q); cnt[want]=cnt.get(want,0)+1
                        if (sa>0)!=want: bad.append((m,q,K,side,mode,l,sa)); print('FAIL',bad[-1],flush=True)
                print((m,q),K,'ex',T(m,q),out,'%.0fs'%(time.time()-t0),flush=True)
    print('decisions',n,cnt,'profiles',np_,'FAILURES',len(bad))
