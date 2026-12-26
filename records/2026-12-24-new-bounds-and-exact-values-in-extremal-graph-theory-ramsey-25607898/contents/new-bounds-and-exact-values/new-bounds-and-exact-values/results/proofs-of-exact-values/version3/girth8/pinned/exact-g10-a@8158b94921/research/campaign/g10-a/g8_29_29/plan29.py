"""plan29.py AUDIT DIR m n e PAIR singles|minset BASE TL  : like singles.py / minset.py, on the audit's LP and the live list of live_m_n_e_PAIR.json (livegen.py). Only a plan, no proof."""
import sys,os; P0=os.path.dirname(os.path.abspath(__file__)); AR=sys.argv[7:]; sys.argv=sys.argv[:7]+['count']
s=open(P0+'/livegen_s.py').read().split("\nif __name__ == '__main__':")[0]; exec(s)
import numpy as np,scipy.sparse as sp; from scipy.optimize import milp,LinearConstraint,Bounds
for q in json.load(open(FJ))['steps']: L.discard((q[0],q[1]))
SYMP=sorted(R)==sorted(C)                        # refuting a type on one side refutes it on the other
T=sorted(L); live=[me[v] for v in T]; H=np.array(h,float); ine=np.array([k[0] in('two','three') for k in ks])
free=lambda v:(29-1-sum(k-1 for k,_ in pt(v[1])))*(29-size[v])
if AR[0]=='singles':
    c=0
    for v in sorted(T,key=lambda v:(-w(v),free(v))):
        if SYMP and v[0]=='col': continue
        K={v}|({('col',v[1])} if SYMP else set()); y=far(row,A,[int(x) for x in h],[me[u] for u in T if u not in K])
        if y: c+=1; print(*v,'w',w(v),'free',free(v),flush=True)
    print('singles',c)
else:
    base,TL=float(AR[1]),float(AR[2]); G=sorted({v[1] if SYMP else v for v in T},key=str); pos={g:i for i,g in enumerate(G)}; B=A[:,live].T.tocsr(); M=np.asarray(abs(B).sum(axis=1)).ravel(); k=len(ks); t0=len(G); Z=sp.lil_matrix((len(T),t0))
    for r,v in enumerate(T): Z[r,pos[v[1] if SYMP else v]]=M[r]
    rep={(v[1] if SYMP else v):v for v in T}; top=max(w(v) for v in T); cost=[base**(top-w(rep[g])) for g in G]
    con=[LinearConstraint(sp.hstack([B,Z.tocsr()]).tocsc(),0,np.inf),LinearConstraint(sp.hstack([sp.csr_matrix(H[None,:]),sp.csr_matrix((1,t0))]).tocsc(),-np.inf,-.01)]
    r=milp(np.r_[np.zeros(k),cost],constraints=con,integrality=np.r_[np.zeros(k),np.ones(t0)],bounds=Bounds(np.r_[np.where(ine,0,-1.),np.zeros(t0)],np.ones(k+t0)),options=dict(time_limit=TL))
    print(t,'pair',PK,'live',len(T),'status',r.status,'cost',r.fun,'bound',r.mip_dual_bound)
    if r.x is not None:
        for g in sorted((g for g in G if r.x[k+pos[g]]>.5),key=lambda g:-w(rep[g])): print(' ',*rep[g],'w',w(rep[g]),'free',free(rep[g]))
