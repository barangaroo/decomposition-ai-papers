"""How certificate.json was found. Not needed for verification.

Solves a small semidefinite feasibility problem for each node (clarabel), rounds the multipliers
to integers, and when the solver finds no combination with enough numerical margin (this does
not certify that none exists) splits on two complex linear forms taken from the dual solution. Needs numpy, scipy and clarabel. Different library versions may
produce different integers; any output is checked only by check_real.py and check_hermitian.py.
Usage: python3 find_certificate.py > certificate.json
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import json
import math
from itertools import permutations
import numpy as np
import clarabel as cb
from scipy.sparse import csc_matrix

eye=np.eye(6,dtype=np.int64)
variables=np.hstack([eye,1j*math.sqrt(3)*eye])
def norm(u):
    return np.rint(np.outer(u.conj(),u).real).astype(np.int64)

def pos(t,i,j,k):
    a,b,c=sorted((i,j,k))
    r=False
    if c==5:
        r=b-a==4 or (b-a==2 and a+1<t) or (b-a==3 and (a-1)%5>=t)
    return r!=bool(((i>j)+(i>k)+(j>k))%2)

def forms(t):
    x,y=np.split(np.eye(12,dtype=np.int64),2)
    rows=[]
    for i,j in permutations(range(6),2):
        active=[k for k in range(6) if k not in (i,j) and pos(t,i,j,k)]
        c=3*x[i]-6*y[i]-3*sum(x[i]-x[k] for k in active)
        d=3*y[i]+2*x[i]-3*sum(y[i]-y[k] for k in active)
        m=np.outer(x[i]-x[j],d)-np.outer(y[i]-y[j],c)
        rows.append(m+m.T)
    e=variables
    D=sum(norm(e[i]-e[(i+1)%5]) for i in range(5))
    return rows+[sum(norm(u) for u in e[:5])-3*D]

def branch(C):
    u,v=(C[0]+1j*math.sqrt(3)*C[1])@variables
    S,T=2*norm(u),2*norm(v)
    p=np.outer(u.conj(),v)
    W=2*(p+p.T)
    for L,a,b in [(S-T,4,7),(W.real,4,7),(W.imag/math.sqrt(3),1,3)]:
        for s in (-1,1):
            yield np.rint(a*(S+T)-s*b*L).astype(np.int64)

def solve(matrices):
    count=len(matrices)
    scales=np.array([1]*30+[4./np.max(abs(m)) for m in matrices[30:]])
    h=np.stack(matrices)*scales[:,None,None]
    u,v=np.tril_indices(12)
    A=np.zeros((1+count+len(u),count+1))
    A[0,:-1]=1
    A[1:count+1,:-1]=-np.eye(count)
    A[count+1:,:-1]=-h[:,u,v].T
    A[count+1:,-1]=u==v
    A[count+1:]*=np.where(u==v,1.,math.sqrt(2.))[:,None]
    b=np.zeros(len(A))
    b[0]=1
    c=np.zeros(count+1)
    c[-1]=-1
    cones=[cb.ZeroConeT(1),cb.NonnegativeConeT(count),cb.PSDTriangleConeT(12)]
    s=cb.DefaultSettings()
    s.verbose=False
    s.max_threads=1
    z=cb.DefaultSolver(csc_matrix((count+1,count+1)),c,csc_matrix(A),b,cones,s).solve()
    if z.x[-1]>1.e-8:
        w=np.maximum(0,np.array(z.x[:-1])*scales)
        for q in range(3,13):
            k=np.rint(w*10**q).astype(np.int64)
            S=np.einsum("i,ijk->jk",k,np.stack(matrices))
            if np.linalg.eigvalsh(S)[0]>0.01:
                return k.tolist()
        raise ArithmeticError("rounding")
    Y=np.zeros((12,12))
    Y[u,v]=np.asarray(z.z[-len(u):])/np.where(u==v,2.,math.sqrt(2.))
    Y=Y+Y.T
    G=variables@Y@variables.conj().T
    val,Q=np.linalg.eigh(G)
    P=Q[:,-2:].conj().T/np.sqrt(val[-2:])[:,None]
    P=P/np.max(np.abs(P))*8
    return np.rint(np.array([P.real,P.imag/math.sqrt(3)])).astype(np.int64)

def tree(matrices):
    assert len(matrices)<=43
    t=solve(matrices)
    if isinstance(t,list):
        return {'weights':t}
    return {'coeffs':t.tolist(),'children':[tree(matrices+[f]) for f in branch(t)]}

if __name__=='__main__':
    print(json.dumps([tree(forms(t)) for t in range(3)],separators=(',',':')))
