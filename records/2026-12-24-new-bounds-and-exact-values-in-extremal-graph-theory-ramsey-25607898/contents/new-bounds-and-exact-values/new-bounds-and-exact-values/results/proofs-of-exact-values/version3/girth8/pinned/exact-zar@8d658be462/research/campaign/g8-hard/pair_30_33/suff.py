import sys; import nbhd_lp as L, itertools, numpy as np, time, csv
from scipy.optimize import linprog
from run_rooted import pairs,fmt
m,n,e=map(int,sys.argv[1:4]); lim=float(sys.argv[4]); R,C=pairs(m,n,e)[0]; V,K,h,A=L.model(R,C,m,n,e)
nm={(('row','col')[v[0]],v[1],fmt(v[2])):i for i,v in enumerate(V) if v[0]!='slack'}; T=sorted(nm)
def mx(i,z):
    c=np.zeros(len(V)); c[i]=-1; r=linprog(c,A_eq=A,b_eq=h,bounds=[(0,0 if j in z else None) for j in range(len(V))],method='highs'); return None if r.status==2 else -r.fun
def close(z,full=True):
    z=set(z); ch=True
    while ch:
        ch=False
        r=linprog(np.zeros(len(V)),A_eq=A,b_eq=h,bounds=[(0,0 if j in z else None) for j in range(len(V))],method='highs')
        if r.status==2: return None
        if not full: return z
        for t in T:
            i=nm[t]
            if i in z: continue
            x=mx(i,z)
            if x is None: return None
            if x<1-1e-6: z.add(i); ch=True
    return z
z0=close({nm[r['side'],int(r['D']),r['type']] for r in csv.DictReader(open('ad_%d_%d_%d.csv'%(m,n,e)))}); 
if z0 is None: print('CLOSED'); raise SystemExit
live=[t for t in T if nm[t] not in z0]
from collections import Counter
print(len(V),'types',len(T),'live',Counter(t[:2] for t in live))
for t in live: print(*t,'max %.2f'%mx(nm[t],z0))
t0=time.time()
for t in live:
    if time.time()-t0>lim: print('time'); break
    r=close(z0|{nm[t]}); print('one',*t,'->','CLOSES' if r is None else len(r)-len(z0),flush=True)
