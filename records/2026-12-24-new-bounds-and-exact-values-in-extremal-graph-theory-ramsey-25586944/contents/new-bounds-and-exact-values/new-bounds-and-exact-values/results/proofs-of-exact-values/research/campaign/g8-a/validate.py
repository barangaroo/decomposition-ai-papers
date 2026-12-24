#!/usr/bin/env python3
"""Encoder tests.  (A) For every known graph (certificates and lb.json; random subgraphs of
them, k = own edge count) and every admissible root, on both sides, the matching cube must be SAT
under assumptions fixing the root's child degrees, and the model must be girth >= 8.
(B) small cells: exists SAT cube at ex, none at ex+1 (no pruning by U, no degree bounds)."""
import json, random, sys, itertools
from pysat.solvers import Cadical153
import lb, driver as D
from encode_root import build
random.seed(int(sys.argv[1])); lim=int(sys.argv[2])
L=json.load(open('lb.json')); tests=fails=0
def model(M,m,n): 
    S={v for v in M[:m*n] if v>0}; return [frozenset(j for j in range(n) if i*n+j+1 in S) for i in range(m)]
G=[(tuple(map(int,k.split(','))),[frozenset(r) for r in v]) for k,v in L.items()]
G=[g for g in G if 8<=sum(g[0])<=lim and g[0][0]>=3]
for (m,n),R in random.sample(G,min(40,len(G))):
    if random.random()<.5: R=lb.tr(R,n); m,n=n,m
    R=[set(r) for r in R]
    for _ in range(random.choice([0,0,1,2,4])):
        i=random.choice([i for i in range(m) if R[i]]); R[i].remove(random.choice(sorted(R[i])))
    C=lb.tr(R,n); k=sum(map(len,R)); rm=min(map(len,R)); cm=min(map(len,C))
    s=[sum(len(C[j])-1 for j in r) for r in R]; mx=max(s)
    assert mx>=D.lower_root(m,n,k)
    i=random.choice([i for i in range(m) if s[i]==mx]) 
    P=tuple(sorted((len(C[j])-1 for j in R[i]),reverse=True))
    assert P in set(D.cubes(m,n,k,rm,cm,D.closure()[0])[1]), (P,m,n,k)
    # child degrees in canonical order, as assumptions through --sub
    bl=sorted([sorted((len(R[a])-1 for a in C[j] if a!=i),reverse=True) for j in R[i]],key=lambda b:(-len(b),[-x for x in b]))
    sub=[x for b in bl for x in b]
    top,cl=build(m,n,k,P,rm,cm,sub)
    with Cadical153(bootstrap_with=cl) as S:
        r=S.solve(); tests+=1
        if not r: fails+=1; print('FAIL',m,n,k,P,sub)
        else:
            M=model(S.get_model(),m,n); assert lb.ok(M) and sum(map(len,M))>=k
            assert [min(7,len(M[a])-1) for a in range(1,mx+1)]==[min(7,x) for x in sub]
print('A',tests,'fails',fails)
Ub={k:10**6 for k in itertools.product(range(41),repeat=2)}
KN={(4,4):8,(4,5):9,(5,5):10,(5,6):12,(6,6):13,(6,7):14,(7,7):16,(6,8):16,(7,8):17,(6,9):18}
for (m,n),e in KN.items():
    for a,b in {(m,n),(n,m)}:
        res=[]
        for k in (e,e+1):
            any_=False
            for P in D.cubes(a,b,k,0,0,Ub)[1]:
                top,cl=build(a,b,k,P)
                with Cadical153(bootstrap_with=cl) as S:
                    if S.solve(): any_=True; assert lb.ok(model(S.get_model(),a,b))
            res.append(any_)
        print('B',a,b,e,res); assert res==[True,False]
