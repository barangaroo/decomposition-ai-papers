#!/usr/bin/env python3
"""twostage3132.py THEORYDIR ORDER63DIR OUT.json : the end of (31,32) at 91 edges in two stages (g10-theory, assemble31.py), checked with own lists of BOTH sides (cfg.Side) and own two-sided closure (cfg.live2).
Stage 1: all refutations of state_31_32.json dead.  Then own live rows and columns.  Stage 2: the entries of two_sided_steps.json ('small' = position in their sorted list of live rows): the root must be on my live list, the CNF is made again
from the live rows after stage 1 and the first 'after' entries, hash compared.  At the end 208147 is taken as dead (HYPOTHESIS unless a record is given) and an own LP certificate in integers is looked for: sum y=m, sum deg=e, sum y'=n, sum deg'=e and
the incidence equations.  OUT: the live lists and the certificate."""
import sys,os,json,hashlib,tempfile,glob
from collections import Counter
TD,O,OUT=os.path.abspath(sys.argv[1]),os.path.abspath(sys.argv[2]),sys.argv[3]; HERE=os.path.dirname(os.path.abspath(__file__)); st=json.load(open(O+'/state_31_32.json')); ST2=json.load(open(O+'/two_sided_steps.json')); LAST=208147
out=[z for z in (json.load(open(f)) for f in glob.glob(O+'/out/*_e*.json')) if (z['m'],z['n'])!=(31,32)]; A=json.load(open(O+'/assumed.json')); inp=[[z['m'],z['n'],z['ex']] for z in out]; cells=[[z['m'],z['n']] for z in (json.load(open(f)) for f in glob.glob(TD+'/cells/*.json')) if z.get('complete',True)]
Zf=dict(m=31,n=32,e=91,ex=90,mode='one-sided',side=0,configs=[219648],sat=st['sat'],farkas='x',final_live=[0],assumed=A,inputs=inp,prior=[list(x) for x in sorted({tuple(x[:2]) for x in A+inp+cells}) if sum(x)<=63 and tuple(x)!=(31,32)])
tmp=tempfile.NamedTemporaryFile('w',suffix='.json',delete=False); json.dump(Zf,tmp); tmp.close(); sys.argv=['cfg.py',TD,tmp.name]; __file__=HERE+'/cfg.py'; exec(open(HERE+'/cfg.py').read().split("vok=lambda z")[0])
c=th[0,'c']; H=lambda t:hashlib.sha256(local.encode(t)).hexdigest(); idx={f:i for i,f in enumerate(th[0])}; B=Side(32,31); print('column side: own configurations',len(B.F),flush=True)
sat=st['sat']; assert all(z['side']==0 and 0<=z['after']<=i and z['verdict']=='s VERIFIED UNSAT' for i,z in enumerate(sat)); dead={th[0][z['config']] for z in sat}; one=live1(me[0].F-dead); LA,LB=live2(me[0].F-dead,B.F); print('stage 1:',len(sat),'refutations; live one-sided',len(one),'two-sided rows',len(LA),'columns',len(LB),'row degrees',dict(Counter(len(f[0]) for f in LA)),'column degrees',dict(Counter(len(f[0]) for f in LB)),flush=True)
small=sorted(idx[f] for f in LA); print('live rows by their numbers',small); d2=set(); seq=[]
for i,z in enumerate(ST2):
    a=z['after']; assert z['side']==0 and 0<=a<=i and z['verdict']=='s VERIFIED UNSAT'; X,_=live2(me[0].F-dead-set(seq[:a]),B.F); f=th[0][small[z['small']]]; ok=f in X and H(c.spec(idx[f],sorted(idx[g] for g in X)))==z['cnf_sha']; print('stage 2 entry',i,'root',idx[f],'after',a,'live rows then',len(X),'CNF hash','equal' if ok else 'DIFFERS',flush=True); seq.append(f)
X,Y=live2(me[0].F-dead-set(seq),B.F); print('live after stage 2 so far',len(X),len(Y),'208147 among them',th[0][LAST] in X); X,Y=live2(me[0].F-dead-set(seq)-{th[0][LAST]},B.F); print('with 208147 dead too:',len(X),'rows',len(Y),'columns')
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
m,n,e=31,32,91; L=(X,Y); C=[]
for x in (0,1):
    for t,g in sorted(L[x]):
        k=Counter({(x,'n'):1,(x,'e'):len(t)})
        for q in g: k[x,t,q]+=1
        q=pcol((t,g))
        for u in q: k[1-x,u,q]-=1
        C.append((x,k))
rhs={(0,'n'):m,(0,'e'):e,(1,'n'):n,(1,'e'):e}; good=not X or not Y; z={}
if not good:
    rid={}; I=[];J=[];V=[]
    for j,(x,k) in enumerate(C):
        for a,v in k.items():
            if v: I.append(rid.setdefault(a,len(rid))); J.append(j); V.append(v)
    M=sp.csr_matrix((V,(I,J)),shape=(len(rid),len(C))); b=np.array([rhs.get(k,0) for k in rid],float); r=linprog(-b,A_ub=M.T.tocsr(),b_ub=np.zeros(len(C)),bounds=[(-1,1)]*len(rid),method='highs')
    for mu in (1,2,3,4,6,12,60,1000,10**5,10**7) if r.status==0 and -r.fun>1e-7 else ():
        z=dict(zip(rid,(int(round(v*mu)) for v in r.x)))
        for x in (0,1): z[x,'n']-=max(0,max(sum(z.get(k,0)*v for k,v in c_.items()) for s,c_ in C if s==x))
        if all(sum(z.get(k,0)*v for k,v in c_.items())<=0 for _,c_ in C) and sum(z.get(k,0)*v for k,v in rhs.items())>0: good=True; break
print('own certificate:', 'total %d > 0, checked in integers'%sum(z.get(k,0)*v for k,v in rhs.items()) if z and good else 'no live configuration on a side' if good else 'NONE FOUND','->','208147 IS THE LAST ROOT NEEDED' if good else 'NOT ENOUGH')
json.dump(dict(rows=sorted(map(repr,LA)),columns=sorted(map(repr,LB)),certificate=[[repr(k),v] for k,v in z.items() if v]),open(OUT,'w'))
