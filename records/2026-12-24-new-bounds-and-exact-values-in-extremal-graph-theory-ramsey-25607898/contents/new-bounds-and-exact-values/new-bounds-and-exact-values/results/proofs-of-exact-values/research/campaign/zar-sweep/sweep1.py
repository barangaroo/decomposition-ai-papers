"""Level 1: column sequences pruned by certified sub-bounds, refuted by LP over row types.  Exploration + certificate generator.
UB is the running ledger; a cell only uses cells with smaller m+n."""
import sys,json,time,os
from math import comb,isqrt
from multiprocessing import Pool
import numpy as np, highspy
S='/tmp/claude-0/s/905588967860/scratchpad/'
C2=lambda x:x*(x-1)//2
def roman(P,L):
    # max sum d, L columns, sum C(d,2)<=C(P,2)
    c=C2(P); q=0
    while L*C2(q+1)<=c and q+1<=P: q+=1
    if q>=P: return P*L
    return L*q+min(L,(c-L*C2(q))//q)
class Led(dict):
    def __call__(s,a,b):
        if a<=0 or b<=0: return 0
        if a>b: a,b=b,a
        if a==1: return b
        return s[a,b] if (a,b) in s else min(roman(a,b),roman(b,a))
def seqs(P,L,e,U,limit=10**6):
    """non-increasing d, prefix sums<=U(P,j), suffix automatically; sum C2<=C2(P). Built from smallest up? prefix from largest."""
    cap=C2(P); out=[]
    pre=[U(P,j) for j in range(L+1)]
    def go(j,last,s,c,cur):
        r=L-j
        if r==0:
            if s==0: out.append(tuple(cur))
            return len(out)<=limit
        hi=min(last,s,pre[j+1]-(e-s))
        for d in range(hi,-1,-1):
            if d*r<s: break
            c2=c-C2(d); 
            if c2<0: continue
            s2=s-d; r2=r-1
            if r2:
                q,m=divmod(s2,r2)
                if r2*C2(q)+m*q>c2: continue
            cur.append(d)
            ok=go(j+1,d,s2,c2,cur); cur.pop()
            if not ok: return False
        return True
    ok=go(0,P,e,cap,[])
    return out,ok
def types(P,L,e,ks,ns,U):
    """row types allowed: reach, n_i, min degree, neighbourhood deletion"""
    K=len(ks); T=[]
    rmin=e-U(P-1,L)
    need=[e-U(P-1,L-j) for j in range(L+1)]
    def ok(t):
        tot=sum(t)
        if tot<rmin: return False
        j=0; rem=tot
        for i in range(K-1,-1,-1):
            for _ in range(t[i]):
                j+=1; rem+=ks[i]-1
                if rem<need[j]: return False
        return True
    def rec(i,left,cur):
        if i==K:
            t=tuple(cur)
            if ok(t): T.append(t)
            return
        k=ks[i]
        for x in range(ns[i]+1):
            if x*(k-1)>left: break
            rec(i+1,left-x*(k-1),cur+[x])
    rec(0,P-1,[]); return T
def system(P,ks,ns,T):
    K=len(ks)
    M=np.array([list(t)+[C2(x) for x in t]+[t[i]*t[j] for j in range(K) for i in range(j)] for t in T],dtype=np.int64)
    rhs=[k*n for k,n in zip(ks,ns)]+[C2(n) for n in ns]+[ns[i]*ns[j] for j in range(K) for i in range(j)]
    return M,rhs
def farkas(P,M,rhs,K):
    """integer certificate or None"""
    if len(M)==0: return dict(a=0,w=[],empty=1)
    n=len(rhs)
    h=highspy.Highs(); h.silent(); h.setOptionValue('threads',1)
    lp=highspy.HighsLp(); nc=n+1; nr=len(M)
    lp.num_col_=nc; lp.num_row_=nr
    lp.col_cost_=np.array([P]+rhs,float)
    lp.col_lower_=np.array([-200.]*(1+K)+[0.]*(n-K)); lp.col_upper_=np.array([200.]*(1+K)+[10.]*(n-K))
    lp.row_lower_=np.zeros(nr); lp.row_upper_=np.full(nr,highspy.kHighsInf)
    A=np.hstack([np.ones((nr,1)),M]).astype(float)
    lp.a_matrix_.format_=highspy.MatrixFormat.kRowwise
    nz=A!=0
    lp.a_matrix_.start_=np.concatenate([[0],np.cumsum(nz.sum(1))]).astype(np.int32)
    lp.a_matrix_.index_=np.nonzero(nz)[1].astype(np.int32); lp.a_matrix_.value_=A[nz]
    h.passModel(lp); h.run()
    x=np.array(h.getSolution().col_value)
    if h.getInfo().objective_function_value>-1e-7: return None
    for D in (1,2,3,4,6,12,60,840,10**4,10**6,10**8):
        w=np.rint(x[1:]*D).astype(np.int64); w[K:]=np.maximum(w[K:],0)
        a=-int((M@w).min()); tot=a*P+sum(int(u)*v for u,v in zip(w,rhs))
        if tot<0: return dict(a=a,w=[int(u) for u in w])
    return None
def one(a):
    P,L,e,s=a
    ks=sorted(set(s),reverse=True); ns=[s.count(k) for k in ks]
    T=types(P,L,e,ks,ns,UB); M,rhs=system(P,ks,ns,T)
    r=farkas(P,M,rhs,len(ks))
    return s,r
UB=Led()
def init(u): UB.clear(); UB.update(u)
def refute(P,L,e,pool,limit=20000):
    """returns (nseq, leftovers) or None if too many"""
    S,ok=seqs(P,L,e,UB,limit)
    if not ok: return None
    init_ub=dict(UB)
    if not S: return 0,[],[]
    R=pool(4,S,P,L,e)
    return len(S),[s for s,r in R if r is None],R
def run_pool(n,S,P,L,e):
    args=[(P,L,e,s) for s in S]
    if len(S)<40: return [one(a) for a in args]
    with Pool(4) as p: return p.map(one,args,chunksize=max(1,min(50,len(S)//16)))
if __name__=='__main__':
    LB={tuple(map(int,k.split(','))):v[0] for k,v in json.load(open(S+'lb.json')).items()}
    N=int(sys.argv[1]); out=open(S+'lvl1.log','w'); left={}
    for tot in range(4,2*N+1):
        for m in range(max(2,tot-N),tot//2+1):
            n=tot-m
            u=min(roman(m,n),roman(n,m))
            if m>2: u=min(u,UB(m-1,n)*m//(m-1))
            if n>m: u=min(u,UB(m,n-1)*n//(n-1))
            u0=u; t0=time.time(); info=[]
            while u>LB[m,n]:
                done=False
                for P,L in ((m,n),(n,m)):
                    r=refute(P,L,u,run_pool)
                    if r is None: info.append((P,L,u,'many')); continue
                    if not r[1]: done=True; info.append((P,L,u,r[0],0)); break
                    info.append((P,L,u,r[0],len(r[1])))
                    left[f'{P},{L},{u}']=r[1]
                if not done: break
                u-=1
            UB[m,n]=u
            print(m,n,'LB',LB[m,n],'start',u0,'UB',u,'gap',u-LB[m,n],info,round(time.time()-t0,1),file=out,flush=True)
    json.dump({f'{a},{b}':v for (a,b),v in UB.items()},open(S+'ub1.json','w')); json.dump(left,open(S+'left1.json','w'))
