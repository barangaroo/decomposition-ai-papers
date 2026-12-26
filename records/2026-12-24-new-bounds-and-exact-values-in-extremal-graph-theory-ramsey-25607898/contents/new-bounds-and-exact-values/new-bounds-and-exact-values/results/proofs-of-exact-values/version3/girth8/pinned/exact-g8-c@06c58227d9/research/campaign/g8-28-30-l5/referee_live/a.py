# own reference for live(): (1) all models on free small matrices vs brute force; (2) fixed random matrices, random list subsets, constants for four
import sys,random,itertools
from collections import Counter
from pysat.solvers import Cadical153
AUD='/tmp/ref_ml/research/campaign/audit'; sys.path.insert(0,AUD); import aenc
src=open('/home/user/decomposition.ai/research/campaign/g8-28-30-l5/maxlive.py').read()
exec(src[src.index('def live('):src.index('\ndef typ(')])
def ref(G):
    m,n=len(G),len(G[0]); N={('r',i):[('c',j) for j in range(n) if G[i][j]] for i in range(m)}
    N.update({('c',j):[('r',i) for i in range(m) if G[i][j]] for j in range(n)})
    ty={v:tuple(sorted((len(N[x]),tuple(sorted(len(N[y]) for y in N[x] if y!=v))) for x in N[v])) for v in N}
    return [ty['r',i] for i in range(m)],[ty['c',j] for j in range(n)]
pool=[T for d in (3,4) for T in itertools.combinations_with_replacement([(k,q) for k in (3,4) for q in itertools.combinations_with_replacement((3,4),k-1)],d)]
rnd=random.Random(11); st=Counter()
for M,N in ((4,4),(4,5),(5,4),(5,5)):
    allG=[]; rowsets=[r for r in itertools.product((0,1),repeat=N) if sum(r) in (3,4)]
    for G in itertools.product(rowsets,repeat=M):
        if all(sum(c) in (3,4) for c in zip(*G)): allG.append((G,*map(frozenset,ref(G))))
    bydeg={}
    for g in allG: bydeg.setdefault(tuple(map(sum,g[0])),[]).append(g)
    for rep in range(12):
        dg=rnd.choice(sorted(bydeg)); S=bydeg[dg]
        if len(S)>6000: S=None
        if S is None: continue
        g0=rnd.choice(S); p=rnd.choice((0,.15,.5)); ur=sorted(set().union(*[g[1] for g in S])); uc=sorted(set().union(*[g[2] for g in S]))
        LO=set(g0[1])|{t for t in ur if rnd.random()<p}|set(rnd.sample(pool,5)); LX=set(g0[2])|{t for t in uc if rnd.random()<p}|set(rnd.sample(pool,5))
        if rep%4==3: LO.discard(rnd.choice(sorted(g0[1])))
        want={g[0] for g in S if g[1]<=LO and g[2]<=LX}
        F=aenc.CNF(); X=[[F.new() for _ in range(N)] for _ in range(M)]; f=[F.new() for _ in range(N)]
        for i in range(M):
            for v in itertools.product((0,1),repeat=N):
                if sum(v)!=dg[i]: F.add(*[-x if b else x for x,b in zip(X[i],v)])
        for j in range(N):
            c=[X[i][j] for i in range(M)]
            for v in itertools.product((0,1),repeat=M):
                neg=[-x if b else x for x,b in zip(c,v)]
                if sum(v) not in (3,4): F.add(*neg)
                else: F.add(*neg,f[j] if sum(v)==4 else -f[j])
        live(F,X,list(dg),f,LO,LX); got=set()
        with Cadical153(bootstrap_with=[list(z) for z in F.cl]) as s:
            while s.solve():
                mo=set(x for x in s.get_model() if x>0); G=tuple(tuple(int(x in mo) for x in r) for r in X); got.add(G); s.add_clause([-x if x in mo else x for r in X for x in r])
        st['enum ok' if got==want else 'ENUM BAD']+=1; st['models']+=len(want); st['of']+=len(S)
        if got!=want: print('BAD',M,N,dg,len(got),len(want))
print(dict(st),flush=True)
while st['fixed']<600:
    M,N=rnd.randint(4,12),rnd.randint(4,12); G=[[0]*N for _ in range(M)]; q=rnd.choice((0,.02,.1,.3))
    for _ in range(3000):
        i,j=rnd.randrange(M),rnd.randrange(N); r,c=sum(G[i]),sum(w[j] for w in G)
        if G[i][j]:
            if r>4 or c>4 or (r>3 and c>3 and rnd.random()<.3): G[i][j]=0
        elif r<3 or c<3 or (r<4 and c<4 and rnd.random()<q): G[i][j]=1
    if not {sum(r) for r in G}|{sum(c) for c in zip(*G)}<={3,4}: continue
    tr,tc=map(set,ref(G)); cd=[sum(c) for c in zip(*G)]; st['fixed']+=1
    for kind in range(4):
        LO=set(tr)|set(rnd.sample(pool,rnd.choice((0,30,200)))); LX=set(tc)|set(rnd.sample(pool,rnd.choice((0,30,200))))
        if kind==1: LO-=set(rnd.sample(sorted(tr),1))
        if kind==2: LX-=set(rnd.sample(sorted(tc),1))
        if kind==3: LO={t for t in LO if rnd.random()<.9}; LX={t for t in LX if rnd.random()<.9}
        F=aenc.CNF(); X=[[F.new() for _ in range(N)] for _ in range(M)]; f=[(x==4) if rnd.random()<.4 else F.new() for x in cd]
        for i in range(M):
            for j in range(N): F.add(X[i][j] if G[i][j] else -X[i][j])
        for j in range(N):
            if type(f[j]) is not bool: F.add(f[j] if cd[j]==4 else -f[j])
        live(F,X,list(map(sum,G)),f,LO,LX)
        with Cadical153(bootstrap_with=[list(z) for z in F.cl]) as s: a=s.solve()
        w=tr<=LO and tc<=LX; st['fixed %s want %s got %s'%(kind,w,a)]+=1
print(dict(st))
