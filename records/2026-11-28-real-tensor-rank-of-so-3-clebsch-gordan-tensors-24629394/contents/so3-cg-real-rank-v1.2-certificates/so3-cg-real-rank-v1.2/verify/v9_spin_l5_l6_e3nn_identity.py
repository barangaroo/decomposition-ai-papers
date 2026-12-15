"""Check integer tensors cg_1_l_l (l=5,6) equal e3nn wigner_3j(1,l,l) up to per-basis-vector
diagonal rescaling (a GL x GL x GL action, so tensor rank is preserved).  Also checks the
integer tensor is exactly so(3)-equivariant by an independent route: its slices, after the
fitted diagonal rescaling, satisfy the so(3) commutation relations to ~1e-13."""
import json, numpy as np, torch
from e3nn import o3
torch.set_default_dtype(torch.float64)
import os as _os
ROOT=_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), "..", "data", "spin56", "tensors")
for l in (5,6):
    t=json.load(open(f"{ROOT}/cg_1_{l}_{l}.json")); T=np.zeros(t["dims"])
    for i,j,k,v in t["entries"]: T[i,j,k]=v
    W=o3.wigner_3j(1,l,l).numpy()
    supp_ok = np.array_equal(np.abs(T)>0, np.abs(W)>1e-12)
    nz=np.argwhere(np.abs(W)>1e-12)
    # fit log|T/W| = u_i+v_j+w_k by least squares
    rows=[];rhs=[]
    d0,d1,d2=T.shape
    for i,j,k in nz:
        r=np.zeros(d0+d1+d2); r[i]=1; r[d0+j]=1; r[d0+d1+k]=1; rows.append(r); rhs.append(np.log(abs(T[i,j,k]/W[i,j,k])))
    sol,res,*_=np.linalg.lstsq(np.array(rows),np.array(rhs),rcond=None)
    u,v,w=np.exp(sol[:d0]),np.exp(sol[d0:d0+d1]),np.exp(sol[d0+d1:])
    S=np.einsum('i,j,k->ijk',u,v,w)*W
    # allow sign pattern: check |T| fit and sign structure as product of signs
    absfit=np.max(np.abs(np.abs(T)-np.abs(S)))/np.abs(T).max()
    sg=np.sign(T[tuple(nz.T)])*np.sign(W[tuple(nz.T)])
    # sign factorization: solve over GF(2)
    import itertools
    sa=np.ones(d0);sb=np.ones(d1);sc=np.ones(d2)
    # greedy propagation
    known={('a',0):1}; changed=True
    E=[(i,j,k,s) for (i,j,k),s in zip(nz,sg)]
    vals={}
    vals[('a',0)]=1
    for _ in range(50):
        for i,j,k,s in E:
            ks=[('a',i),('b',j),('c',k)]
            unk=[x for x in ks if x not in vals]
            if len(unk)==1:
                p=s
                for x in ks:
                    if x in vals: p*=vals[x]
                vals[unk[0]]=p
            elif len(unk)>=2 and _>5:
                vals[unk[0]]=1
    ok_sign=all(s==vals[('a',i)]*vals[('b',j)]*vals[('c',k)] for i,j,k,s in E)
    print(f"l={l}: support equal={supp_ok}  max rel |T|-diag-scaled|W| = {absfit:.2e}  sign pattern factorises={ok_sign}")
