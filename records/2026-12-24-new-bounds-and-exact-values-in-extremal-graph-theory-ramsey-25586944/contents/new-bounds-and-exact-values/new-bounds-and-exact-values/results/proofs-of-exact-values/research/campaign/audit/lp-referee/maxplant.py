#!/usr/bin/env python3
"""maxplant.py DIR SEED COUNT : like 'maxsat.py plant', but the graph itself is fixed: relabelled by own code until no allowed swap makes the outer part larger, then given as assumptions.
Control: the same with the ball limit of the root's side lowered by one, when some other vertex attains it (must be rejected)."""
import sys,random
D0,seed,cnt=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); rnd=random.Random(seed)
sys.argv=['maxsat.py',D0,'26','26','88']; exec(open('maxsat.py').read().split("\nif __name__=='__main__':")[0])
from pysat.solvers import Cadical153
lay=open('captest.py').read(); lay=lay[lay.index('def layout'):lay.index('def sat(')].replace('key=lambda x:-deg(x)','key=lambda x:deg(x)'); exec(lay)
st=Counter(); U=lambda a,b:max(0,a*b)
while st['graphs']<cnt:
    M,N=rnd.randint(9,17),rnd.randint(9,18); A=[set() for _ in range(M)]; B=[set() for _ in range(N)]; P=[(i,j) for i in range(M) for j in range(N)]; rnd.shuffle(P)
    for i,j in P:
        r3={w for x in {y for w in A[i] for y in B[w]}|{i} for w in A[x]}; r5={w for x in {y for w in r3 for y in B[w]} for w in A[x]}
        if j not in r5 and len(A[i])<5 and len(B[j])<5: A[i].add(j); B[j].add(i)
    if not all(A) or not all(B): continue
    r=sorted(map(len,A)); c=sorted(map(len,B)); E=sum(r); st['graphs']+=1; globals().update(m=M,n=N,e=E)
    for side in (0,1):
        a,b=(A,B) if side==0 else (B,A); ty=lambda v:tuple(sorted((len(b[w]),tuple(sorted(len(a[x]) for x in b[w] if x!=v))) for w in a[v])); tys=[ty(v) for v in range(len(a))]
        v=max(range(len(a)),key=lambda v:W(tys[v])); T=tys[v]; F,X,deg=cnf2(r,c,side,len(T),T,E); Q=layout(a,b,v); lo=1+sum(len(q) for _,q in T); d=len(T)
        u=[(1 if Q[i][j] else -1)*X[lo+i][d+j] for i in range(len(Q)) for j in range(len(Q[0]) if Q else 0)]
        with Cadical153(bootstrap_with=[list(z) for z in F.cl]) as s: ok=s.solve(assumptions=u)
        st['accepted']+=ok; st['outer rows']+=len(Q)
        if not ok: print('LOST',r,c,side,T)
        if sum(W(x)==W(T) for x in tys)>1 and Q:
            keep=W; W=lambda T:keep(T)-1; F,X,deg=cnf2(r,c,side,len(T),T,E); W=keep
            with Cadical153(bootstrap_with=[list(z) for z in F.cl]) as s: st['controls rejected']+=not s.solve(assumptions=u); st['controls']+=1
print(dict(st))
