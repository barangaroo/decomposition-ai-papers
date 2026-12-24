# Farkas certificates: integer weights (alpha, beta_i, gamma_i>=0, delta_ij>=0), F(t)>=0 on all types, total<0
import sys,json; from fractions import Fraction
A=sys.argv[1:]; sys.argv=['x']+A[:3]
from gen_enum import *
import numpy as np
from scipy.optimize import linprog
def cert(sq):
    ks,T=types(sq,P-1); K=len(ks); pr=[(i,j) for j in range(K) for i in range(j)]
    row=lambda t:list(t)+[C2(x) for x in t]+[t[i]*t[j] for i,j in pr]
    M=[row(t) for t in T]; rhs=[k*sq[k] for k in ks]+[C2(sq[k]) for k in ks]+[sq[ks[i]]*sq[ks[j]] for i,j in pr]
    n=len(rhs); A_=-np.hstack([np.ones((len(T),1)),np.array(M,float)])
    c=np.array([P]+rhs,float); b=[(-50,50)]*(1+K)+[(0,10)]*(n-K)
    r=linprog(c,A_ub=A_,b_ub=np.zeros(len(T)),bounds=b,method='highs')
    if r.fun>-1e-6: return None
    for D in (1,2,3,4,6,12,60,1000,10**6):
        w=[round(x*D) for x in r.x[1:]]
        w=[x if i<K else max(x,0) for i,x in enumerate(w)]
        a=-min(sum(x*y for x,y in zip(w,m)) for m in M)
        tot=a*P+sum(x*y for x,y in zip(w,rhs))
        if tot<0: return dict(seq=[[k,sq[k]] for k in ks],alpha=a,w=w,total=tot)
    return None
if __name__=='__main__':
    from multiprocessing import Pool
    S=seqs(L,e,C2(P),P)
    with Pool(4) as p: R=p.map(cert,S,chunksize=8)
    print(P,L,e,len(S),'certified',sum(r is not None for r in R))
    for s,r in zip(S,R):
        if r is None: print('LEFT',s)
    json.dump([r for r in R if r],open(f'far_{P}_{L}_{e}.json','w'))
