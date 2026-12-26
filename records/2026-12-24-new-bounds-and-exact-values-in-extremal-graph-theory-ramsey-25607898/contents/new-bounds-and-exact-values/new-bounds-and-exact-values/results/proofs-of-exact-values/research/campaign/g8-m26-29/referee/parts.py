"""exhaustive semantics of Enc.card, lex, at_least, weighted on small inputs (their code)"""
import sys, itertools
sys.path.insert(0,'/home/user/decomposition.ai/research/campaign/g8-m26-29'); sys.dont_write_bytecode=True
from encode_root import Enc, at_least, weighted
from pysat.solvers import Solver
def table(nv,cl):
    with Solver('cadical153',bootstrap_with=cl) as s:
        for v in itertools.product((0,1),repeat=nv): yield v, s.solve(assumptions=[i+1 if b else -i-1 for i,b in enumerate(v)])
n=0
for nv in range(1,7):
    for k in range(0,nv+2):
        for kind,f in (('atleast',lambda s:s>=k),('atmost',lambda s:s<=k),('equals',lambda s:s==k)):
            e=Enc(nv); e.card(kind,list(range(1,nv+1)),k)
            for v,r in table(nv,e.cl): assert r==f(sum(v)),(kind,nv,k,v); n+=1
for L in (1,2,3,4):
    e=Enc(2*L); e.lex(list(range(1,L+1)),list(range(L+1,2*L+1)))
    for v,r in table(2*L,e.cl): assert r==(v[:L]>=v[L:]); n+=1
for w in [(1,),(2,3),(1,2,3),(4,4,2,1),(3,3,3,2,2),(2,2,2,2,1,1)]:
    for b in range(0,sum(w)+2):
        e=Enc(len(w)); weighted(e,[(i+1,k) for i,k in enumerate(w)],b)
        for v,r in table(len(w),e.cl): assert r==(sum(x*k for x,k in zip(v,w))<=b),(w,b,v); n+=1
for nv in (3,5,6):
    for top in range(1,nv+1):
        for b in range(top+1):
            e=Enc(nv); g=at_least(e,list(range(1,nv+1)),top); weighted(e,[(g[t],1) for t in range(1,top+1)],b)
            for v,r in table(nv,e.cl): assert r==(min(sum(v),top)<=b); n+=1
print('ok',n,'assignments')
