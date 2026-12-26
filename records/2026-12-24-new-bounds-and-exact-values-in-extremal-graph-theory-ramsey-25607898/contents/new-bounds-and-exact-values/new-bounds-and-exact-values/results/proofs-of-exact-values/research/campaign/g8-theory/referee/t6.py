"""Split equivalence: for every profile of small cells, 'unsplit CNF SAT' == 'some row_splits CNF SAT'; plus: the degree vector of each
unsplit SAT model is in row_splits.  args: seconds lo hi [star]"""
import time
from rlib import *
if __name__=='__main__':
    sec,lo,hi=float(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); P,E=load(); t0=time.time(); UU=star() if len(sys.argv)>4 else T
    n=ns=sat=0; bad=[]; cells=0; late=False
    def solve(cl):
        with Solver('cadical153',bootstrap_with=cl) as S: return S.get_model() if S.solve() else None
    for s in range(lo,hi+1):
        for m in range(2,s//2+1):
            q=s-m
            for K in range(max(UU(m-1,q),UU(m,q-1))+1,T(m,q)+2):
                if time.time()-t0>sec:
                    if not late: print('time limit at',(m,q,K)); late=True
                    continue
                cells+=1
                for M,N in ((m,q),(q,m)):
                    a,b=K-UU(M-1,N),K-UU(M,N-1)
                    for mode in 'dw':
                        for p in P.profiles(M,N,K,a,b,UU,mode)[1]:
                            mo=solve(E.build(M,N,K,a,b,p,UU,mode)[1]); sp=P.row_splits(M,N,K,a,b,UU,mode,p); assert len(set(sp))==len(sp)
                            res=[solve(E.build(M,N,K,a,b,p,UU,mode,r)[1]) is not None for r in sp]; n+=1; ns+=len(sp); sat+=mo is not None
                            if any(res)!=(mo is not None): bad.append((M,N,K,mode,p)); print('FAIL split',bad[-1],flush=True)
                            if mo is not None:
                                C=N-len(p); R=M-1-sum(map(len,p)); mo=mo+[-1]*(R*C); d=tuple(sum(mo[i*C+j]>0 for j in range(C)) for i in range(R))
                                if d not in sp: bad.append((M,N,K,mode,p,d)); print('FAIL model degrees',bad[-1],flush=True)
    print('cells x K',cells,'profiles',n,'(SAT %d)'%sat,'split CNFs',ns,'FAILURES',len(bad),'%.0fs'%(time.time()-t0))
