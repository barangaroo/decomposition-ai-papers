"""Iterated one-sided test over all cells, wavefront.  Start: published bounds (base.csv). Only deletion + level-1 (one side) with exact integer certificates.
Lowers each bound until neither side refutes it or it meets the best known matrix.  iterated.py N out.json procs [seqlimit]"""
import csv,json,sys,time
ARG=sys.argv; sys.argv=['x']
import certify as Z; from certify import level1,seqs,Stuck; from sweep3 import one
from multiprocessing import Pool
S='/tmp/claude-0/s/905588967860/scratchpad/'; LIM=int(ARG[4]) if len(ARG)>4 else 60000
def side(P,L,e):
    q,ok=seqs(P,L,e,Z.UB,LIM)
    if not ok: return None
    for s in q:                       # stop at the first surviving sequence
        try:
            if level1(P,L,e,s) is None: return False
        except Stuck: return None
    return True
def cell(a):
    k,lb,ub=a; Z.UB.clear(); Z.UB.update(ub); m,n=k; u=ub[k]; note=''; t=time.time()
    if m>2: u=min(u,Z.UB(m-1,n)*m//(m-1))
    if n>m: u=min(u,Z.UB(m,n-1)*n//(n-1))
    while u>lb:
        Z.UB[k]=u; r=[]
        for P,L in ((m,n),(n,m)):
            r.append(side(P,L,u))
            if r[-1]: break
        if True in r: u-=1; continue
        if None in r: note='undecided'
        break
    return k,u,note,round(time.time()-t,1)
if __name__=='__main__':
    N=int(ARG[1]); B={(int(r['m']),int(r['n'])):int(r['ub']) for r in csv.DictReader(open('base.csv'))}
    W={tuple(map(int,k.split(','))):v[0] for k,v in json.load(open(S+'lb2.json')).items()}
    ub={k:v for k,v in B.items() if k[1]<=N}; todo=set(ub); done=set(); run={}; nk=lambda a,b:(min(a,b),max(a,b)); und=[]
    with Pool(int(ARG[3])) as p:
        while todo or run:
            for k in sorted(todo,key=lambda k:(sum(k),k)):
                if len(run)>=int(ARG[3])*3: break
                m,n=k
                if (m==2 or nk(m-1,n) in done) and (n==m or n==2 or nk(m,n-1) in done): run[k]=p.apply_async(cell,((k,W[k],dict(ub)),)); todo.discard(k)
            dn=[k for k in run if run[k].ready()]
            if not dn: time.sleep(.01)
            for k in dn:
                _,u,note,t=run.pop(k).get(); ub[k]=u; done.add(k)
                if note: und.append(k)
                if t>20: print(k,u,note,t,flush=True)
    json.dump({f'{a},{b}':v for (a,b),v in ub.items()},open(ARG[2],'w')); print('undecided (sequence limit):',und,'DONE',flush=True)
