"""Stage 3: for each 11_3 configuration, SAT for the 11 x 33 block (points T vs quadruples).
Columns 0..21: the 22 pairs of S not in a triple (2 T-points each); 22..32: one per point of S (3 T-points each).
Rules: any two T-points in exactly one quadruple; each (s,t) pair in exactly one quadruple; each T-point on 7 quadruples. T-rows lexicographically ordered."""
import json,sys,os,time,subprocess,tempfile
from itertools import combinations
from multiprocessing import Pool
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool,CNF
import sattype as Q
S='/tmp/claude-0/s/905588967860/scratchpad/'
def enc(T):
    cov={frozenset(q) for t in T for q in combinations(t,2)}; E=[q for q in combinations(range(11),2) if frozenset(q) not in cov]; assert len(E)==22
    cols=[set(q) for q in E]+[{s} for s in range(11)]; pool=IDPool(); a=[[pool.id((t,j)) for j in range(33)] for t in range(11)]; cl=[]
    ex=lambda l,k:cl.extend(CardEnc.equals(l,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    for j in range(33): ex([a[t][j] for t in range(11)],2 if j<22 else 3)
    for t in range(11):
        ex([a[t][j] for j in range(22)],4); ex([a[t][j] for j in range(22,33)],3)
        for s in range(11): ex([a[t][j] for j in range(33) if s in cols[j]],1)
    for t in range(11):
        for u in range(t):
            b=[]
            for j in range(33): x=pool.id(('b',t,u,j)); b.append(x); cl.extend([[-a[t][j],-a[u][j],x],[-x,a[t][j]],[-x,a[u][j]]])
            ex(b,1)
    for t in range(10):
        prev=None; u,v=a[t],a[t+1]
        for k in range(33):
            p=[-prev] if prev else []; cl.append(p+[u[k],-v[k]])
            if k<32: e=pool.id(('l',t,k)); cl.extend([p+[-u[k],-v[k],e],p+[u[k],v[k],e]]); prev=e
    return CNF(from_clauses=cl),a,cols
def run(x):
    i,T,tl=x; t0=time.time(); f,a,cols=enc(T); rc,M=Q.cad(f,tl)
    if rc==10: return i,'SAT',[sorted(c)+[11+t for t in range(11) if a[t][j] in M] for j,c in enumerate(cols)]+[list(t) for t in T],time.time()-t0
    return i,{20:'UNSAT'}.get(rc,'TO'),None,time.time()-t0
if __name__=='__main__':
    C=json.load(open(S+'pbd/c113.json')); tl=int(sys.argv[1])
    with Pool(3) as p:
        for i,r,B,t in p.imap_unordered(run,[(i,T,tl) for i,T in enumerate(C)]):
            print(i,r,round(t,1),flush=True)
            if B:
                ok=len(B)==44 and len({frozenset(q) for b in B for q in combinations(b,2)})==231==sum(len(b)*(len(b)-1)//2 for b in B); print('DESIGN verified',ok,B); json.dump(B,open(S+'pbd/pbd22_33.json','w'))
