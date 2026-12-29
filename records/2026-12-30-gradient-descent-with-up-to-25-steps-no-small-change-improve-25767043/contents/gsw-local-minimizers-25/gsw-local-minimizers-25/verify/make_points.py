"""Proposes the points in ../data/points.json with a floating-point semidefinite solver.  Nothing here is trusted: second.py checks every point."""
import json, os, sys
import numpy as np, scipy.sparse as sp, clarabel
if not __debug__: sys.exit("refusing to run with -O: the checks need assertions")
import second as S
def propose(t):
    h,w,M,nv,nP,I,s,off,rows,rhs,A,B=S.setup(t); R=len(rows); N=len(h); J=w; ix={(i,j):I(i,j) for i in range(M) for j in range(i,M)}; fl=lambda y: float(y.mid())
    # max eps: A z=rhs, B z>=eps*D, P-eps I psd ; scale rows of A
    sc=np.abs(A).max(1); As=A/sc[:,None]; bs=np.array(rhs)/sc
    # svec upper triangle column-stacked
    tri=[(i,j) for j in range(M) for i in range(j+1)]
    T=np.zeros((len(tri),nv+1))
    for a,(i,j) in enumerate(tri):
        T[a,ix[i,j]]=-(1 if i==j else 2**.5)
        if i==j: T[a,nv]=.1
    K=np.vstack([np.c_[As,np.zeros(R)],np.c_[-B,np.ones(len(off))],T,np.r_[np.zeros(nv),1][None]])
    bb=np.r_[bs,np.zeros(len(off)),np.zeros(len(tri)),1]
    q=np.zeros(nv+1); q[nv]=-1
    st=clarabel.DefaultSettings(); st.verbose=False; st.max_threads=1
    sol=clarabel.DefaultSolver(sp.csc_matrix((nv+1,nv+1)),q,sp.csc_matrix(K),bb,[clarabel.ZeroConeT(R),clarabel.NonnegativeConeT(len(off)),clarabel.PSDTriangleConeT(M),clarabel.NonnegativeConeT(1)],st).solve()
    x=np.array(sol.x); eps=x[nv]
    return x[:nv],eps
if __name__=='__main__':
    D={}
    for n in range(1,26):
        for t in S.best(n): x,e=propose(t); assert e>1e-9,S.word(t); D[S.word(t)]=[float(v) for v in x]
    json.dump(D,open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","data","points.json"),"w"),separators=(",",":")); print("proposed",len(D),"points")
