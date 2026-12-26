#!/usr/bin/env python3
"""maxcheck.py DIR m n e PAIR SIDE : exact check of a finished largest-root split (max_*.json + maxsat_*.csv).  No LP solver, no numpy: python integers only.
Required: every possible type of the side is listed once; the list is ordered by w (non-decreasing); each type without certificate has a 's VERIFIED UNSAT' row whose CNF hash regenerates;
each certificate y: y >= 0 on inequality rows, y.A_v >= 0 for every type of the other side and every listed type up to and including its own, y.(h - A_T) < 0."""
import os,sys
a0=sys.argv; sys.argv=a0[:5]; K,SD=int(a0[5]),int(a0[6]); exec(open('maxsat.py').read().split("\nif __name__=='__main__':")[0]); w3=W
src=open('lpcheck2.py').read(); src=src[src.index('tp=lambda'):src.index('def job(')]; import numpy as np, scipy.sparse as sp; exec(src); import hashlib
z=json.load(open(f'max_{t}_{K}_{SD}.json')); names,row,A,rhs=table(tuple(z['R']),tuple(z['C'])); A=A.tocsc(); inv={i:k for k,i in row.items()}
col=lambda j:[(inv[int(i)],int(x)) for i,x in zip(A.indices[A.indptr[j]:A.indptr[j+1]],A.data[A.indptr[j]:A.indptr[j+1]])]
pr=lambda f:tuple((int(x.split(':')[0]),tuple(map(int,x.split(':')[1].split('.')))) for x in f.split()); s='col' if SD else 'row'
pos={q:j for j,q in enumerate(names)}; lst=[(o[0],o[1],o[2]) for o in z['order']]; mine={q for q in names if q[0]==s}; assert len(lst)==len(set(lst)) and set(lst)==mine and (sum(1 for _ in names)-len(mine))>=0
ws=[w3(pr(q[2])) for q in lst]; assert ws==sorted(ws) and all(o[3]==w for o,w in zip(z['order'],ws))
G=json.load(open(f'gaps_{t}.json'))[K]; assert [list(z['R']),list(z['C'])]==G
f=f'maxsat_{t}_{K}_{SD}.csv'; sat={l.split(';')[0]:l.strip().split(';') for l in open(f)} if os.path.exists(f) else {}; C={j:col(j) for j in range(len(names))}; oth=[j for j,q in enumerate(names) if q[0]!=s]; nl=ns=0; bad=[]
for p,o in enumerate(z['order']):
    if o[4] is None:
        r=sat.get(o[2]); ok=bool(r) and r[4]=='s VERIFIED UNSAT'
        if ok: F,X,deg=cnf2(z['R'],z['C'],SD,o[1],pr(o[2]),e); ok=hashlib.sha256(F.text().encode()).hexdigest()==r[1]
        ns+=ok; bad+=[] if ok else [(o[2],'SAT row missing or wrong')]; continue
    y={tp(k):v for k,v in o[4]}; ok=all(type(v) is int for v in y.values()) and not any(v<0 for k,v in y.items() if k[0] in('two','three')); ev=lambda j:sum(y.get(k,0)*x for k,x in C[j])
    ok=ok and all(ev(j)>=0 for j in oth) and all(ev(pos[q])>=0 for q in lst[:p+1]) and sum(v*rhs(k) for k,v in y.items())-ev(pos[lst[p]])<0; nl+=ok; bad+=[] if ok else [(o[2],'certificate')]
print(t,'pair',K,'side',s,'types',len(lst),'LP certificates ok',nl,'SAT rows ok',ns,'PASS' if not bad else 'FAIL %s'%bad[:3])
