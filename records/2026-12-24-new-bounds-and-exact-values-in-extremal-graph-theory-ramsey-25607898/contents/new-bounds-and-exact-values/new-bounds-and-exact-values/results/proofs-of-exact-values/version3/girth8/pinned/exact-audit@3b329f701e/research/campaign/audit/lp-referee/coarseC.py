#!/usr/bin/env python3
"""coarseC.py COL4DIR SEED COUNT YMAX : own test of g8-e's PROOF4 route (conf6.configs, encC.build) on real girth-8 graphs with row degrees 3 to 5 and columns 3 and 4 only, 2 to YMAX of size 4.
By own code: the arrangement (D, S) of the size-4 columns.  Required: some renaming of the lines turns it into a member of conf6.configs(R, y); the CNF, symmetry clauses included, is satisfiable; for EVERY root line the CNF accepts this very
graph (joins as units, no symmetry clauses).  Controls with the graph fixed: one point of a size-4 column given another degree in D, or a meeting left out of S: rejected.
NEED5=1: only graphs with a row of degree 5 on a size-4 column, made at random by edge switching (the certificates have next to none)."""
import sys,os,glob,random,itertools,re
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__)); D0=os.path.abspath(sys.argv[1]); seed,cnt,ymax=map(int,sys.argv[2:5]); sys.path[:0]=[D0,HERE+'/..']; import conf6,encC,enc4,acheck; from pysat.solvers import Cadical153
SRC=open(HERE+'/coarseV.py').read(); exec(SRC[SRC.index("rnd=random.Random(seed)"):SRC.index("while st['graphs']<cnt:")]); memo={}
NEED5=os.environ.get('NEED5')
import math
def switch(M,y,fives,fours,steps=60000):
    """own random girth-8 graph: M rows (given numbers of degree 5 and 4, others 3), y columns of size 4, others 3; a row of degree 5 lies on a size-4 column; edge switchings with annealing until no 4- or 6-cycle"""
    dg=[5]*fives+[4]*fours+[3]*(M-fives-fours); E=sum(dg)
    if (E-4*y)%3: return None
    ln=[4]*y+[3]*((E-4*y)//3); st_=[i for i,d in enumerate(dg) for _ in range(d)]; rnd.shuffle(st_); L=[]; p=0
    for k in ln: L.append(st_[p:p+k]); p+=k
    N=len(L)
    def cost():
        bad=0; nb=[Counter() for _ in range(M)]
        for l in L:
            for a in l:
                for b in l: nb[a][b]+=1
        for l in L: bad+=6*(len(l)-len(set(l)))
        for a in range(M):
            for b,c in nb[a].items():
                if b>a: bad+=3*(c-1)+sum(1 for x in nb[b] if x>b and x in nb[a])
        return bad-sum(math.comb(len(set(l)),3) for l in L)
    c=cost(); T=1.5
    for t in range(steps):
        if c<=0: break
        T=max(0.15,T*0.9997); a,b=rnd.sample(range(N),2); i=rnd.randrange(len(L[a])); j=rnd.randrange(len(L[b]))
        if L[a][i]==L[b][j] or L[a][i] in L[b] or L[b][j] in L[a]: continue
        L[a][i],L[b][j]=L[b][j],L[a][i]; n=cost()
        if n<=c or rnd.random()<math.exp((c-n)/T): c=n
        else: L[a][i],L[b][j]=L[b][j],L[a][i]
    if c>0: return None
    return [[int(i in l) for l in L] for i in range(M)]
def with5():
    while 1:
        M=rnd.randint(26,32); g=switch(M,rnd.randint(2,ymax),rnd.randint(1,2),rnd.randint(0,6))
        if g and any(sum(g[i])==5 and any(g[i][j] and sum(r[j] for r in g)==4 for j in range(len(g[0]))) for i in range(M)): return g
while st['graphs']<cnt:
    g=with5() if NEED5 else [r[:] for r in rnd.choice(G0)]; M=len(g); target=ymax if NEED5 else rnd.randint(2,ymax)
    for _ in range(300):
        fo=[j for j,c in enumerate(zip(*g)) if sum(c)==4]
        if len(fo)<=target: break
        j=rnd.choice(fo); w=[i for i in range(M) if g[i][j] and sum(g[i])>=4]
        if w: g[rnd.choice(w)][j]=0
    cs=[sum(c) for c in zip(*g)]; R=sorted(map(sum,g)); y=cs.count(4)
    if min(R)<3 or max(R)>5 or not set(cs)<={3,4} or not 2<=y<=ymax: continue
    assert acheck.check_matrix(g,'g8')==sum(cs); L=[frozenset(i for i in range(M) if g[i][j]) for j in range(len(cs))]; big=[l for l in L if len(l)==4]; dh=[sum(x) for x in g]; on={i:[a for a,l in enumerate(big) if i in l] for i in range(M)}
    D=[tuple(sorted(dh[i] for i in l)) for l in big]; S=[(tuple(v),dh[i]) for i,v in on.items() if len(v)>1]; k=(tuple(R),y)
    if k not in memo: memo[k]=set(conf6.configs(R,y))
    st['graphs']+=1; st['size-4 columns',y]+=1; st['with a row of degree 5']+=5 in R; st['with a row of degree 5 on a size-4 column']+=any(5 in d for d in D); st['with a full line']+=any(20+sum(2*(d-3) for d in D[a])+sum(len(s)-1 for s,_ in S if a in s)==M for a in range(y)); hit=None
    for q in itertools.permutations(range(y)):
        inv={q[a]:a for a in range(y)}; c=(tuple(D[inv[b]] for b in range(y)),tuple(sorted((tuple(sorted(q[l] for l in s)),d) for s,d in S)))
        if c in memo[k]: hit=(c,[big[inv[b]] for b in range(y)]); break
    st['arrangement in the list']+=bool(hit)
    if not hit: print('NOT IN THE LIST',R,y,D,S,flush=True); continue
    c,bg=hit; ok=sat(encC.build(R,y,c)); st['CNF satisfiable']+=ok
    if not ok: print('LOST',R,y,c,flush=True)
    on={i:[a for a,l in enumerate(bg) if i in l] for i in range(M)}
    def graph(r,cc):
        """units: joins of the graph, numbered as the root r asks (own numbering())"""
        ty,ball,out,lab=encC.place(c,y,r); at=[(s,d) for s,d in c[1] if r in s]; rd=[d for s,d in at]; left=list(c[0][r]); [left.remove(d) for d in rd]; num=numbering(M,ty,ball,(tuple(s for s,d in c[1]),r,tuple(rd)+tuple(left)),L,bg,r,on,dh)
        return sat(encC.build(R,y,cc,units={tuple(sorted((num[x],num[w]))) for l in L for x,w in itertools.combinations(l,2)},sb=False,r=r))
    for r in range(y):
        st['roots']+=1; ok=graph(r,c); st['graph accepted']+=ok
        if not ok: print('GRAPH LOST',R,y,c,r,flush=True)
        o=[l for l in range(y) if l!=r]; l=rnd.choice(o); D2=list(c[0]); z=list(D2[l]); fixed=[d for s,d in c[1] if l in s]; free=list(z); [free.remove(d) for d in fixed]
        if free: a=rnd.choice(free); b=rnd.choice([d for d in (3,4,5) if d!=a and d<=max(R)] or [a]); z.remove(a); z.append(b); D2[l]=tuple(sorted(z)); st['degree changed']+=b!=a; st['degree changed, rejected']+=b!=a and not graph(r,(tuple(D2),c[1]))
        m=[x for x in c[1] if r not in x[0]]
        if m: x=rnd.choice(m); st['meeting left out']+=1; st['meeting left out, rejected']+=not graph(r,(c[0],tuple(s for s in c[1] if s!=x)))
for k,v in sorted(st.items(),key=str): print(k,v)
