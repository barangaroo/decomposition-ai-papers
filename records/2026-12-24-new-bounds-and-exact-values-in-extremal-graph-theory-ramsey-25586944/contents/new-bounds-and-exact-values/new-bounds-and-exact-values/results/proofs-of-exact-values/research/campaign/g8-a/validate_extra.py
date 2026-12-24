"""Extra options (--edgesum, --rcr, --ball): plant a real graph with the exact values of these
quantities in that graph.  Fixing its child degrees the CNF must be SAT, and raising one value that the planted
graph attains must exclude that graph (all x fixed).  Every model is re-checked by direct counting."""
import json, random, sys, time
from pysat.solvers import Cadical153
import lb, driver as D
from encode_root import build
random.seed(int(sys.argv[1])); T=time.time(); n_ok=n_ex=0
G=[(tuple(map(int,k.split(','))),v) for k,v in json.load(open('lb.json')).items()]
G=[g for g in G if 12<=sum(g[0])<=26 and g[0][0]>=5]
def stats(R,m,n):
    C=lb.tr(R,n); s=[sum(len(C[j])-1 for j in r) for r in R]
    es=min(len(R[i])+len(C[j]) for i in range(m) for j in R[i])
    rc=min([len(C[j])+len(R[a])+len(R[b]) for j in range(n) for a in C[j] for b in C[j] if a<b] or [0])
    ball={}
    for i in range(m): ball[len(R[i])]=min(ball.get(len(R[i]),99),s[i])
    return C,s,es,rc,ball
def model(M,m,n):
    S={v for v in M[:m*n] if v>0}; return [frozenset(j for j in range(n) if i*n+j+1 in S) for i in range(m)]
while time.time()-T<40:
    (m,n),R=random.choice(G); R=[set(r) for r in R]
    if random.random()<.5: R=[set(r) for r in lb.tr(R,n)]; m,n=n,m
    for _ in range(random.choice([0,1,2,5])):
        i=random.choice([i for i in range(m) if R[i]]); R[i].remove(random.choice(sorted(R[i])))
    C,s,es,rc,ball=stats(R,m,n); k=sum(map(len,R)); mx=max(s)
    if es>9 or rc>11 or max(ball)>8 or mx==0: continue
    i=random.choice([i for i in range(m) if s[i]==mx])
    bl=sorted([[len(C[j])-1]+sorted((len(R[a])-1 for a in C[j] if a!=i),reverse=True) for j in R[i]],reverse=True)
    P=tuple(b[0] for b in bl); sub=[x for b in bl for x in b[1:]]
    top,cl=build(m,n,k,P,min(map(len,R)),min(map(len,C)),sub,edgesum=es,rcr=rc,ball=ball)
    with Cadical153(bootstrap_with=cl) as S:
        assert S.solve(),(m,n,P,sub,es,rc,ball)
        M=model(S.get_model(),m,n)
    _,_,e2,r2,b2=stats(M,m,n); assert lb.ok(M) and e2>=es and (r2>=rc or r2==0) and all(v>=ball.get(t,0) for t,v in b2.items())
    n_ok+=1
    # tightness, on the model just found
    bad=[dict(edgesum=e2+1)] if e2<9 else []
    if 0<r2<11: bad.append(dict(rcr=r2+1))
    t=random.choice(sorted(b2)); 
    if t<9: bad.append(dict(ball={t:b2[t]+1}))
    for o in bad:
        top,cl=build(m,n,k,P,0,0,sub,**o)
        fix=[(1 if j in M[a] else -1)*(a*n+j+1) for a in range(m) for j in range(n)]
        with Cadical153(bootstrap_with=cl) as S: assert not S.solve(assumptions=fix),(o,); n_ex+=1
print('planted SAT',n_ok,'tight UNSAT',n_ex,'no failure')
