#!/usr/bin/env python3
"""Referee positive controls near the extremal value.
1. certificates (own decoder) planted in ref_solve's CNF and in encode_col's CNF, every size-3 column as root over 12 draws
2. free solve (graph NOT given) of the (w,t) cases that occur in the (20,30) certificate, stops at first SAT"""
import glob,os,random,sys,tempfile
import ref_solve as R, ref_small as S
D="/home/user/decomposition.ai/research/results/bipartite-girth10-rect/certs/"
def load(m,n):
    l=open(glob.glob(D+f"b468_m{m}_n{n}_e*.g6")[0]).read().split()[0]; b=[ord(c)-63 for c in l]; N=b[0]
    bits=''.join(format(v,'06b') for v in b[1:]); A=[set() for _ in range(N)]; k=0
    for j in range(N):
        for i in range(j):
            if bits[k]=='1': A[i].add(j);A[j].add(i)
            k+=1
    side={0};fr=[0];odd=set()
    while fr:
        v=fr.pop()
        for w in A[v]:
            if w not in side|odd: (odd if v in side else side).add(w);fr.append(w)
    assert len(side|odd)==N
    rows=sorted(side if len(side)==m else odd); assert len(rows)==m; ix={v:i for i,v in enumerate(rows)}
    return [tuple(sorted(ix[r] for r in A[v])) for v in range(N) if v not in ix]
rng=random.Random(7)
for m,n in ((18,26),(19,25),(19,26),(20,25),(20,26),(20,29),(20,30),(18,27)):
    c=load(m,n); S.lemma2(m,c)
    for _ in range(12): S.mine(rng,m,c,0)
    for _ in range(3): S.theirs(rng,m,c,0)
    print("planted certificate",(m,n),"E",sum(map(len,c)),"accepted by both encoders",flush=True)
c=load(20,30); N=S.dist2(20,c); cs=set()
for r in (k for k in c if len(k)==3):
    t=lambda a:sum(len(k)==3 and a in k and k!=r for k in c)
    q=sorted(((len(N[a]),t(a)) for a in r),reverse=True); cs.add((tuple(x for x,_ in q),tuple(y for _,y in q)))
for w,t in sorted(cs):
    r=R.run(20,23,7,0,w,t,200,False,os.environ["TMPDIR"]); print("free (20,30) E=67",r,flush=True)
    if r[2].startswith("SAT"): break
