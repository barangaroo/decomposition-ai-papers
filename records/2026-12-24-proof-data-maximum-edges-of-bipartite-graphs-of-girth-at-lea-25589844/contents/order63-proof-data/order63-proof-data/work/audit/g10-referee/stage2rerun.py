#!/usr/bin/env python3
"""stage2rerun.py THEORYDIR ORDER63DIR LISTS.json LIMIT OUT.csv : second run of the stage-2 refutations of (31,32) at 91 edges (two_sided_steps.json).  LISTS.json: own live rows and columns after stage 1, from twostage3132.py.
The live rows for an entry: own two-sided closure of these lists without the first 'after' roots (the largest closed subset of the full lists lies inside them).  CNF hash compared, cadical + cake_lpr."""
import sys,os,json,types,glob
from collections import Counter,defaultdict
sys.modules.setdefault('highspy',types.SimpleNamespace(kHighsInf=float('inf')))
TD,O=map(os.path.abspath,sys.argv[1:3]); HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE+'/..'); import drive; sys.path.insert(0,TD); import local,chain
src=open(HERE+'/cfg.py').read(); exec(src[src.index('def proj(f)'):src.index('import types as _t')]); IN=dict(chain.ledger())
for a,b,v in json.load(open(O+'/assumed.json'))+[[z['m'],z['n'],z['ex']] for z in (json.load(open(f)) for f in glob.glob(O+'/out/*_e*.json')+glob.glob(TD+'/cells/*.json')) if z.get('complete',True) and (z['m'],z['n'])!=(31,32)]: IN[a,b]=min(v,IN.get((a,b),999))
c=local.Cell(31,32,91,chain.bounds(IN,63,62)); assert len(c.cf)==219648; ct=lambda q:tuple(sorted(tuple(c.ty[u][1]) for u in c.members(q))); name={(tuple(c.ty[t][1]),tuple(sorted(ct(q) for q in ch))):i for i,(t,ch,_) in enumerate(c.cf)}
L=json.load(open(sys.argv[3])); A,B=({eval(x) for x in L[k]} for k in ('rows','columns')); num=sorted(name[f] for f in A); back={i:f for f,i in name.items()}; seq=[]
for k,z in enumerate(json.load(open(O+'/two_sided_steps.json'))):
    X,_=live2(A-set(seq[:z['after']]),B); i=num[z['small']]; assert z['after']<=k and back[i] in X; r=drive.solve(local.encode(c.spec(i,sorted(name[g] for g in X))).decode(),int(sys.argv[4])); same=r['cnf_sha']==z['cnf_sha']; seq.append(back[i])
    open(sys.argv[5],'a').write(';'.join(map(str,(k,i,r['status'] if same else 'CNF DIFFERS',r['verdict'],r['cnf_sha'],r.get('proof_sha'),int(r.get('proof_sha')==z['proof_sha']),r['solve_s'])))+'\n'); print(k,i,'after',z['after'],'live',len(X),'CNF',same,r['status'],r['verdict'],r['solve_s'],flush=True)
print('done')
