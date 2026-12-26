import json,numpy as np,scipy.sparse as sp
from combo import *
c=load(); refs=json.load(open('/tmp/claude-0/s/351210180451/scratchpad/partial_840.json'))['sat']; dead={r['config'] for r in refs}; out=[]
for kc,pd,nm in cases():
    L,X=sys_(c,kc,pd,dead); rec=dict(case=nm.split()[1],profile={str(k):v for k,v in kc.items()},live=len(L))
    if X is None: rec['farkas']='no live configuration'; out.append(rec); print(nm,'no live',flush=True); continue
    M,b,qs,rid,ps,ks=X; r,nc=M.shape; E=sp.identity(r,format='csc')
    if 'Infeas' not in str(solve(M,b).getModelStatus()): print(nm,'feasible, skipped',flush=True); continue
    y=np.array(solve(sp.csc_matrix(sp.hstack([M,E,-E])),b,[0]*nc+[1]*(2*r)).getSolution().row_dual); Mi=M.astype(np.int64); bi=b.astype(np.int64); ok=False
    cls=np.array([ps.index(c.ty[c.cf[i][0]][2]) for i in L]+[len(ps)+ks.index(q[0]) for q in qs])
    for sc in(1,2,3,4,6,12,60,10**3,10**5,10**7):
        z=np.rint(y*sc).astype(np.int64); v=Mi.T@z
        for a in range(len(ps)+len(ks)):
            w=v[cls==a]
            if len(w): z[a]-=max(0,int(w.max()))
        v=Mi.T@z
        if v.max()<=0 and int(z@bi)>0: ok=True; break
    assert ok,nm
    rec['farkas']=dict(a={str(p):int(z[i]) for i,p in enumerate(ps)},b={str(k):int(z[len(ps)+i]) for i,k in enumerate(ks)},delta=[[t,q[0],q[1],int(z[k])] for (t,q),k in rid.items() if z[k]],value=int(z@bi))
    out.append(rec); print(nm,'exact certificate, value',int(z@bi),'scale',sc,flush=True)
json.dump(out,open('combo_certs.json','w')); print('certificates',len(out))
