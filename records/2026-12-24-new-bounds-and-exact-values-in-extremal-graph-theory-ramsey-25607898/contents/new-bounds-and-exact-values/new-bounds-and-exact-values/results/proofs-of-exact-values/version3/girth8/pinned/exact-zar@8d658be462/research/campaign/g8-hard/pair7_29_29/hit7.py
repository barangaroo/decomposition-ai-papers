"""small closing sets for (29,29)@101 pair 7 from the merged refuted types (symmetric; floating LP, planning only)"""
import sys,json,time,numpy as np,nbhd_lp as L
from collections import Counter
from scipy.optimize import linprog
from ortools.sat.python import cp_model
from run_rooted import pairs,fmt
m=n=29;e=101; R,C=pairs(m,n,e)[7]; V,K,h,A=L.model(R,C,m,n,e); N=len(V); G={}
for i,v in enumerate(V):
    if v[0]!='slack': G.setdefault((v[1],fmt(v[2])),[]).append(i)
ref=set()
for f in ('c7.json','a7.json'):
    for s in json.load(open(f))['steps']: ref.add(s[1])
for f in ('c7.csv','a7.csv'):
    for l in open(f):
        r=l.strip().split(';')
        if 's VERIFIED UNSAT' in r: ref.add(r[1])
for x in sys.argv[2:]: ref.add(x)
names={fmt_[1]:fmt_ for fmt_ in G}; unk=[r for r in ref if r not in names]
z=set(); [z.update(G[names[r]]) for r in ref if r in names]; print('all types',len(G),'refuted by others',len(ref),'of them not in my list',len(unk))
def lp(z,c): return linprog(c,A_eq=A,b_eq=h,bounds=[(0,0 if j in z else None) for j in range(N)],method='highs')
def mx(i,z):
    c=np.zeros(N);c[i]=-1;r=lp(z,c);return None if r.status==2 else -r.fun
def close(z):
    z=set(z);ch=True
    while ch:
        ch=False
        if lp(z,np.zeros(N)).status==2: return None
        for k in G:
            if G[k][0] in z: continue
            x=mx(G[k][0],z)
            if x is None: return None
            if x<1-1e-6: z.update(G[k]);ch=True
    return z
z0=close(z)
if z0 is None: print('CLOSED ALREADY'); sys.exit()
live=[k for k in G if G[k][0] not in z0]; mm={k:mx(G[k][0],z0) for k in live}; print('live',len(live),Counter(k[0] for k in live)); json.dump([list(k) for k in live],open('live7.json','w'))
def search(cost,lim):
    sets=[];t0=time.time();it=0
    while time.time()-t0<lim:
        M=cp_model.CpModel();x={k:M.NewBoolVar('') for k in live}
        for s in sets: M.AddBoolOr([x[k] for k in s])
        M.Minimize(sum(cost[k]*x[k] for k in live)); s=cp_model.CpSolver();s.parameters.num_workers=1;s.parameters.max_time_in_seconds=15;s.Solve(M);it+=1
        Hh=[k for k in live if sets and s.Value(x[k])];zz=set(z0);[zz.update(G[k]) for k in Hh]
        c2=close(zz)
        if c2 is None: return Hh,it
        for _ in range(8):
            w=np.random.rand(N)+.1;zc=set(c2)
            for rr in range(5):
                r=lp(zc,w)
                if r.status!=0: break
                sup=[k for k in live if any(r.x[i]>1e-7 for i in G[k])];w=(np.random.rand(N)+.5)/(r.x+.05)
            else: sets.append(sup)
        if not sets: return Hh,it
    return None,(len(Hh),it)
if __name__=='__main__':
    r,it=search({k:1 for k in live},float(sys.argv[1])); print('min set',it,'' if r else 'TIME: lower bound (size, rounds)')
    for k in r or []: print('  ',*k,'max %.1f'%mm[k])
    for k in sorted(live,key=lambda k:-mm[k]):
        zz=set(z0)|set(G[k]);c=close(zz);print('one',*k,'max %.1f'%mm[k],'->','CLOSES' if c is None else (len(c)-len(z0))//2,flush=True)
