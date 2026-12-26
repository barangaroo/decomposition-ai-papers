#!/usr/bin/env python3
"""lpsteps.py HARD BOUNDS m n e OUT [INDEX ..] : try to close the pairs of gaps_m_n_e.json by LP steps alone.  HARD = folder of g8-hard (its LP model is used for the SEARCH only).
Step: type t is impossible if the LP for the other vertices (right side h - A_t) has an integer Farkas certificate over the types still alive.  Repeated until nothing changes.
Output lines have the format of farkas_*.jsonl and are checked by lpcheck2.job, with own model and exact integers.  Usage of SAT: none."""
import json,os,sys,time
H,B,m,n,e,out=sys.argv[1],os.path.abspath(sys.argv[2]),*map(int,sys.argv[3:6]),sys.argv[6]; sel=set(map(int,sys.argv[7:])); os.environ['G8BOUNDS']=B; sys.path.insert(0,H); sys.argv=sys.argv[:1]
import nbhd_lp as L
from run_rooted import fmt
G=json.load(open(f'gaps_{m}_{n}_{e}.json'))
for k,(R,C) in enumerate(G):
    if sel and k not in sel: continue
    t0=time.time(); V,keys,h,A=L.model(R,C,m,n,e); zero=set(); steps=[]; pack=lambda y:[[list(q),v] for q,v in zip(keys,y) if v]; nt=[i for i,v in enumerate(V) if v[0]!='slack']; y=L.farkas(V,keys,h,A,zero)
    seen={}
    while y is None:
        z=L.solve(V,h,A,zero,[0 if V[i][0]=='slack' else 1 for i in range(len(V))]); act=[i for i in nt if z.x is not None and z.x[i]>1e-7]; got=0
        for i in act+[i for i in nt if i not in act]:
            if i in zero or seen.get(i)==len(zero): continue
            c=L.farkas(V,keys,h-A[:,[i]].toarray().ravel(),A,zero); seen[i]=len(zero)
            if c is not None:
                s,d,T=V[i]; steps.append([('row','col')[s],d,fmt(T),pack(c)]); zero.add(i); got+=1
                y=L.farkas(V,keys,h,A,zero)
                if y is not None: break
        if not got: break
    print(m,n,e,'pair',k,'types',len(nt),'removed',len(zero),'CLOSED' if y is not None else 'open, left %d'%(len(nt)-len(zero)),round(time.time()-t0),'s',flush=True)
    if y is not None: open(out,'a').write(json.dumps(dict(pair=k,R=R,C=C,steps=steps,y=pack(y)),separators=(',',':'))+'\n')
    else: open(out+'.open','a').write(json.dumps(dict(pair=k,R=R,C=C,left=[[V[i][0],V[i][1],V[i][2]] for i in nt if i not in zero],steps=steps),separators=(',',':'))+'\n')
