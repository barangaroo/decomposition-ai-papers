#!/usr/bin/env python3
"""captest.py DIR SEED COUNT : root caps against real graphs.  Random girth-8 graph G, random root vertex, random set 'dead' of types that G does not contain.
(1) caps.compute_rooted must hold in G; (2) G, relabelled by own code until no allowed swap improves it, must satisfy the package CNF with these caps and blk, both for row and column roots;
(3) control: an attained cap lowered by one; the CNF should mostly reject G (it need not: inner rows are not counted)."""
import sys,os,random,itertools
D,seed,cnt=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); sys.path.insert(0,D); sys.argv=sys.argv[:1]
import caps,nbhd_lp as L,bounds
from rooted import build
from run_rooted import fmt
from collections import Counter
from pysat.solvers import Cadical153
rnd=random.Random(seed)
def graph(m,n):
    A=[set() for _ in range(m)]; B=[set() for _ in range(n)]; P=[(i,j) for i in range(m) for j in range(n)]; rnd.shuffle(P)
    if rnd.random()<.5: P.sort(key=lambda x:rnd.random())
    for i,j in P:
        near={k for w in A[i] for k in B[w]}|{i}; w3={w for k in near for w in A[k]}
        far={k for w in w3 for k in B[w]}; w5={w for k in far for w in A[k]}          # distance <= 5 would close C4 or C6 (<=3: C4, 5: C6)
        if j not in w5 and len(A[i])<5 and len(B[j])<5: A[i].add(j); B[j].add(i)
    return A,B
def ty(A,B,v): return tuple(sorted((len(B[w]),tuple(sorted(len(A[x]) for x in B[w] if x!=v))) for w in A[v]))
def layout(A,B,v):
    """own maximal labelling: returns inner, matrix rows for outer rows x non-root columns"""
    deg=lambda x:len(A[x]); br=[]
    for w in A[v]: br.append([w,[[x,sorted(A[x]-{w})] for x in sorted((x for x in B[w] if x!=v),key=deg)]])
    key=lambda b:(len(B[b[0]]),tuple(deg(x) for x,_ in b[1])); br.sort(key=key)
    used={v}|{x for b in br for x,_ in b[1]}; outer=sorted((x for x in range(len(A)) if x not in used),key=lambda x:-deg(x))
    uc=set(A[v])|{c for b in br for _,k in b[1] for c in k}; far=[c for c in range(len(B)) if c not in uc]
    def string():
        cols=[c for b in br for _,k in b[1] for c in k]+far; return [[int(c in A[y]) for c in cols] for y in outer]
    best=string(); go=True
    while go:
        go=False; moves=[(outer,i) for i in range(len(outer)-1) if deg(outer[i])==deg(outer[i+1])]+[(far,i) for i in range(len(far)-1)]+[(br,i) for i in range(len(br)-1) if key(br[i])==key(br[i+1])]
        for b in br:
            moves+=[(b[1],i) for i in range(len(b[1])-1) if deg(b[1][i][0])==deg(b[1][i+1][0])]
            for _,k in b[1]: moves+=[(k,i) for i in range(len(k)-1)]
        for l,i in moves:
            l[i],l[i+1]=l[i+1],l[i]; s=string()
            if s>best: best=s; go=True
            else: l[i],l[i+1]=l[i+1],l[i]
    return best
def sat(R,C,d,T,req,M,cp):
    top,cl=build(R,C,d,T,req,blk=True,caps=cp); u=[]; w=len(M[0]) if M else 0
    for a,r in enumerate(M):
        for b,x in enumerate(r): u.append((1 if x else -1)*(a*w+b+1))
    with Cadical153(bootstrap_with=cl) as s: return s.solve(assumptions=u)
st=Counter(); bad=0
while st['graphs']<cnt:
    m,n=rnd.randint(8,14),rnd.randint(8,15); A,B=graph(m,n)
    if min(map(len,A))<1 or min(map(len,B))<1: continue
    R=sorted(map(len,A)); C=sorted(map(len,B)); e=sum(R)
    here=Counter([(0,len(A[v]),fmt(ty(A,B,v))) for v in range(m)]+[(1,len(B[v]),fmt(ty(B,A,v))) for v in range(n)])
    cls=Counter([(0,len(A[v]),tuple(sorted(len(B[w]) for w in A[v]))) for v in range(m)]+[(1,len(B[v]),tuple(sorted(len(A[w]) for w in B[v]))) for v in range(n)])
    try: V,*_=L.model(R,C,m,n,e)
    except AssertionError: continue
    names=[(v[0],v[1],fmt(v[2])) for v in V if v[0]!='slack']; st['graphs']+=1
    if set(here)-set(names): bad+=1; print('TYPE MISSING',set(here)-set(names)); continue
    if len(names)>6000: st['graphs']-=1; continue
    for side in (0,1):
        a,b=(A,B) if side==0 else (B,A); v=rnd.randrange(len(a)); T=ty(a,b,v); root=(side,len(a[v]),fmt(T)); p=rnd.choice([0,.5,.9,1]); dead=[q for q in names if q not in here and rnd.random()<p]
        z=caps.compute_rooted(R,C,m,n,e,root,dead)
        if z is None: bad+=1; print('LP EXCLUDES AN EXISTING ROOT',m,n,root); continue
        lst=caps.pack(*z)
        if not caps.check(R,C,m,n,e,lst,root,dead): bad+=1; print('check rejects own caps')
        tight=[]
        for q in lst:
            k=cls[q[0],q[1],tuple(q[2])]; st['caps']+=1
            if k>q[3]: bad+=1; print('CAP VIOLATED',R,C,root,q[:4],k)
            if k==q[3]: st['attained']+=1; tight.append(q)
        M=layout(a,b,v); rq=bounds.table(m,n,e); rq=rq if side==0 else [list(x) for x in zip(*rq)]; rr,cc=(R,C) if side==0 else (C,R)
        o=lambda l:caps.oriented([(q[0],q[1],tuple(q[2]),q[3]) for q in l],('row','col')[side])
        ok=sat(rr,cc,len(a[v]),T,rq,M,o(lst)); st['CNF accepts, '+('row','col')[side]]+=ok
        if not ok: bad+=1; print('CNF REJECTS A REAL GRAPH',R,C,root)
        pos=[q for q in tight if q[3]>0]
        if pos:
            q=rnd.choice(pos); low=[q[:3]+[q[3]-1]+q[4:] if x is q else x for x in lst]; st['controls']+=1; st['controls rejected']+=not sat(rr,cc,len(a[v]),T,rq,M,o(low))
            if side==1:                                                  # orientation control: sides not exchanged for a column root
                wrong=[(x[0],x[1],tuple(x[2]),x[3]) for x in lst]; st['unoriented tried']+=1
                try: st['unoriented rejected']+=not sat(rr,cc,len(a[v]),T,rq,M,wrong)
                except KeyError: st['unoriented crashes']+=1
print(dict(st),'BAD',bad)
