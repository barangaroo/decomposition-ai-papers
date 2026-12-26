# enumerate degree-count vectors (n7..n11) passing per-vertex local counting test
import itertools
from math import comb
K=range(7,12)
def cap(du,dv,adj): return min(4, du+dv-13-2*adj)
def local_ok(d, n):  # returns list of feasible neighbour distributions m for a vertex of degree d
    res=[]
    avail={j:n[j]-(1 if j==d else 0) for j in K}
    for m in itertools.product(*[range(0,min(avail[j],d)+1) for j in K]):
        if sum(m)!=d: continue
        md=dict(zip(K,m))
        if any(md[j]>0 and cap(j,d,1)<0 for j in K): continue
        if any(avail[j]-md[j]>0 and cap(j,d,0)<0 for j in K): continue
        lhs=sum(md[j]*(j-1) for j in K)
        rhs=sum(md[j]*cap(j,d,1) for j in K)+sum((avail[j]-md[j])*cap(j,d,0) for j in K)
        if lhs<=rhs: res.append((md,rhs-lhs))
    return res
out=[]
for nv in itertools.product(range(23),repeat=5):
    if sum(nv)!=22: continue
    n=dict(zip(K,nv))
    if sum(k*n[k] for k in K)%2: continue
    S=sum(k*n[k] for k in K)
    if sum(n[k]*comb(k,2) for k in K)>924 or sum(n[k]*comb(21-k,2) for k in K)>1617: continue
    ok=True
    for k in K:
        if n[k] and not local_ok(k,n): ok=False;break
    if ok: out.append(nv)
print(len(out))
for o in out: print(o, 'edges',sum(k*c for k,c in zip(K,o))//2)
