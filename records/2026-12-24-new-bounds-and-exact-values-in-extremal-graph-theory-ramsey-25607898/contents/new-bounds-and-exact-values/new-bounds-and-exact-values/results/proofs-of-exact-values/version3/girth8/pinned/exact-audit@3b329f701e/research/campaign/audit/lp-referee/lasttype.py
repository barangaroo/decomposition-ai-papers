#!/usr/bin/env python3
"""lasttype.py DIR m n e PAIR JOBS LIMIT KK 'side TYPE' [-- 'side TYPE' ..] : one stubborn type, split into 2^KK cubes on literals "column j of the CNF has degree >= 4" (maxcube.chosen; cubes cover by truth values).
The list K = state of liverun_*.json, minus the types after -- (refuted by another thread: they must be proved elsewhere, the result is conditional on them), then LP.  Tells first whether the pair closes by LP when the type falls.
Ledger lasttype_m_n_e_PAIR.csv: side;type;KK;cube;CNF sha256;proof sha256;bytes;verdict;seconds; the list K goes to lasttype_m_n_e_PAIR_K.json."""
import os,sys,json,time
BB=sys.argv; HERE=os.path.dirname(os.path.abspath(__file__)); sys.argv=['liverun.py',*BB[1:6],'1','1']; SRC=open(HERE+'/liverun.py').read(); exec(SRC[:SRC.index("import threading\nif os.path")])
J1,lim,KK=int(BB[6]),int(BB[7]),int(BB[8]); vv=tuple(BB[9].split(' ',1)); oth=[tuple(x.split(' ',1)) for x in BB[11:]]
if os.path.exists(out+'.json'):
    for a,b,kind,y in json.load(open(out+'.json'))['steps']: do((a,b),kind,y)
print('own state',len(L),flush=True)
assert all(v in set(ids) for v in oth)
for v in oth: drop(v)
lp(); K=frozenset(L); assert vv in K; print('with the types of the other thread, and LP',len(K),{f'{s}{d}':sum(v[0]==s and deg(v)==d for v in L) for s in num for d in num[s]},flush=True); save=lambda:None
json.dump(sorted(K),open(f'lasttype_{t}_{PK}_K.json','w')); drop(vv); lp(); print('if it falls:', 'CLOSED' if fin() else 'open, left %d'%len(L),flush=True)
T=pt(vv[1]); f=f'lasttype_{t}_{PK}.csv'; have={tuple(l.split(';')[:4]) for l in open(f)} if os.path.exists(f) else set()
def cubes():
    F=cnf_own(K,vv); base=list(F.cl); nv=F.nv; js=chosen(F,T,len(T),len(R if vv[0]=='col' else C),KK) if KK else []; lits=[F.cols[j].ge(4) for j in js]
    for c in range(2**KK):
        F.cl=base+[(l if c>>b&1 else -l,) for b,l in enumerate(lits)]; yield c,F.text()
def go(q):
    c,x=q
    if (vv[0],vv[1],str(KK),str(c)) in have: return True
    r=drive.solve(x,lim)
    with drive.CL:
        print(time.strftime('%H:%M:%S'),'cube',c,'of',2**KK,r['status'],r.get('verdict'),r['solve_s'],flush=True)
        if r['status']=='UNSAT': open(f,'a').write(';'.join(map(str,[*vv,KK,c,r['cnf_sha'],r['proof_sha'],r['proof_bytes'],r['verdict'],r['solve_s']]))+'\n')
    return r['status']=='UNSAT'
with ThreadPoolExecutor(J1) as ex: ok=list(ex.map(go,list(cubes())))
print('end',sum(ok),'of',len(ok),'cubes verified')
