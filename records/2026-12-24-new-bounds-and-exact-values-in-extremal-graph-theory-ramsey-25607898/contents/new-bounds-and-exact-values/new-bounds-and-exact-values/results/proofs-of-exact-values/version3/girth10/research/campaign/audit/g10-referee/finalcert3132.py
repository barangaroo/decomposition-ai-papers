#!/usr/bin/env python3
"""finalcert3132.py THEORYDIR ORDER63DIR LISTS.json : the finished record out/31_32_e91.json: g10-theory's own integer certificate on MY final live lists (closure of the lists of twostage3132.py without all four roots of stage 2).
Their cells are built only to translate the numbers of row types and column types in 'delta'."""
import sys,os
from collections import Counter
s=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'stage2rerun.py')).read(); exec(s[:s.index("for k,z in enumerate(json.load(open(O+'/two_sided_steps.json')))")])
Z=json.load(open(O+'/out/31_32_e91.json')); assert (Z['m'],Z['n'],Z['e'],Z['ex'],Z['complete'])==(31,32,91,90,True); X,Y=live2(A-{back[y['config']] for y in Z['sat2']},B); print('final live, mine',[len(X),len(Y)],'file',Z['final_live'],flush=True)
d=local.Cell(32,31,91,chain.bounds(IN,63,62),lim_cols=8e6,lim_cfg=6e6); print('column configurations',len(d.cf),'file',Z['configs'],flush=True); K=(c,d); de={}
for x,t,k,j,v in Z['farkas']['delta']: q=K[x]; assert type(v) is int; de[x,tuple(q.ty[t][1]),tuple(sorted(tuple(q.ty[u][1]) for u in q.members((k,j))))]=v
assert len(de)==len(Z['farkas']['delta']); b=Z['farkas']['base']; r=[max(b[2*x]+b[2*x+1]*len(t)+sum(de.get((x,t,q),0) for q in g)-sum(de.get((1-x,u,pcol((t,g))),0) for u in pcol((t,g))) for t,g in L) for x,L in ((0,X),(1,Y))]; tot=b[0]*31+b[1]*91+b[2]*32+b[3]*91
print('certificate: max on rows',r[0],', on columns',r[1],', total',tot,'->','PASS' if max(r)<=0<tot else 'FAIL')
