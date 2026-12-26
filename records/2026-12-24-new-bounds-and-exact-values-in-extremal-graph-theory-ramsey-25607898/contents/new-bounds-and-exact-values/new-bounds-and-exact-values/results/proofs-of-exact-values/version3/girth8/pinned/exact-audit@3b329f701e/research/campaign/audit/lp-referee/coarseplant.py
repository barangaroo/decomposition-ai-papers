#!/usr/bin/env python3
"""coarseplant.py COL4DIR SEED COUNT YMAX [any] : own test of g8-e's coarse split with a size-2 column (PROOF5.md, confU.cases, encU.build).
Real girth-8 graphs with row degrees 3 to 5 and column sizes 3, 4 and exactly one 2 (known graphs, either way round, with edges removed).  By own code: H = G minus the size-2 column, the meeting pattern of its size-4 columns, for EVERY
size-4 column of largest fan the degrees of its points.  Required: some renaming of the lines turns (pattern, root, degrees) into a case of the list; the CNF of that case, symmetry clauses included, is satisfiable; and
with sb=False the CNF accepts this very graph (joins given as units).  Controls: one edge more, and top5 below the true number together with the graph itself as units, must be rejected.
any: the root is a size-4 column that is NOT of largest fan (Lemma D6); no list is used, the case is written down directly from the graph.  'any marked': the root also holds a point of the size-2 column."""
import sys,os,glob,random,itertools,re
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__)); D=os.path.abspath(sys.argv[1]); seed,cnt,ymax=map(int,sys.argv[2:5]); sys.path[:0]=[D,HERE+'/..']; import confU,encU,enc4,acheck; from pysat.solvers import Cadical153
ANY='any' in sys.argv; rnd=random.Random(seed); st=Counter(); memo={}
def sat(z,u=()):
    with Cadical153(bootstrap_with=z[1]) as s: return s.solve(assumptions=list(u))
G0=[]
for f in sorted(glob.glob(HERE+'/../../../results/bipartite-girth8-rect/certs/b46_m*_n*_e*.g6')):
    M,N=map(int,re.search(r'm(\d+)_n(\d+)_e',f).groups())
    if N<=34: g=acheck.matrix(acheck.g6(open(f).read()),M); G0+=[g,[list(x) for x in zip(*g)]]
tries=0; cols2=lambda g,j:{i for i in range(len(g)) if g[i][j]}
while st['graphs']<cnt and tries<400000:
    tries+=1; g=[r[:] for r in rnd.choice(G0)]
    for _ in range(rnd.randint(1,12)):                       # thin out: remove edges, columns that become too small go away
        i=rnd.randrange(len(g)); o=[j for j in range(len(g[0])) if g[i][j]]
        if len(o)>3: g[i][rnd.choice(o)]=0
    cs=[sum(c) for c in zip(*g)]; k=[j for j,c in enumerate(cs) if c>=2]; g=[[r[j] for j in k] for r in g]; cs=[cs[j] for j in k]; rs=list(map(sum,g)); M=len(g)
    if min(rs)<3 or max(rs)>5 or cs.count(2)!=1 or max(cs)>4 or not 1<=cs.count(4)<=ymax or M<20: continue
    assert acheck.check_matrix(g,'g8')==sum(rs); two=cs.index(2); L=[frozenset(i for i in range(M) if g[i][j]) for j in range(len(cs)) if j!=two]; big=[l for l in L if len(l)==4]; y=len(big); dh=[sum(i in l for l in L) for i in range(M)]; E=sum(dh); top5=rs.count(5)
    on={i:[a for a,l in enumerate(big) if i in l] for i in range(M)}; S=[tuple(v) for v in on.values() if len(v)>1]; fan=[sum(len(s)-1 for s in S if a in s) for a in range(y)]
    low=[x for x in range(y) if fan[x]<max(fan)]
    if ANY and not low: continue
    if 'marked' in sys.argv:                                 # only roots that hold a point of the size-2 column
        low=[x for x in low if big[x]&cols2(g,two)]
        if not low: continue
    if (M,y) not in memo and not ANY: C=confU.cases(M,y); memo[M,y]={}; [memo[M,y].setdefault(c[0],[]).append(c) for c in C]
    st['graphs']+=1; print('graph',st['graphs'],M,y,flush=True); st['y=%d'%y]+=1; st['with a degree 2 in H']+=2 in dh; st['patterns not empty']+=bool(S)
    a=rnd.choice(low if ANY else [x for x in range(y) if fan[x]==max(fan)]); hit=None
    if ANY:
        T=tuple(sorted(S)); at=[s for s in T if a in s]; pt={tuple(on[i]):dh[i] for i in big[a] if len(on[i])>1}; hit=((T,a,tuple(pt[s] for s in at)+tuple(sorted(dh[i] for i in big[a] if len(on[i])==1))),list(range(y)),a); st['root with a marked point']+=any(i in cols2(g,two) for i in big[a])
    for q in itertools.permutations(range(y)) if not ANY else ():               # own search for the renaming, no use of canon
        T=tuple(sorted(tuple(sorted(q[l] for l in s)) for s in S))
        for c in memo[M,y].get(T,[]):
            for a in range(y):
                if q[a]!=c[1]: continue
                at=[s for s in c[0] if c[1] in s]; pt={tuple(sorted(q[l] for l in on[i])):dh[i] for i in big[a] if len(on[i])>1}; rest=sorted(dh[i] for i in big[a] if len(on[i])==1)
                if tuple(pt[s] for s in at)==c[2][:len(at)] and sorted(c[2][len(at):])==rest: hit=(c,q,a)
        if hit: break
    st['case found']+=bool(hit)
    if not hit: print('NO CASE',M,y,S,dh); continue
    c,q,a=hit; z=encU.build(M,y,E,top5,c); ok=sat(z); st['CNF satisfiable']+=ok
    if not ok: print('LOST',M,y,E,c)
    # the graph itself, numbered as the ball asks, without symmetry clauses
    ty,ball,out,lab=encU.place(c[0],y,c[1],c[2]); inv={q[x]:big[x] for x in range(y)}; num={}; B=enc4.Ball(M,ty); at=[tuple(l for l in s if l!=c[1]) for s in c[0] if c[1] in s]; at+=[()]*(4-len(at)); pts=sorted(zip(c[2],at),key=lambda p:(-p[0],-len(p[1]),p[1])); free=set(big[a])
    for i,(d,s) in enumerate(pts): x=next(v for v in sorted(free) if dh[v]==d and (all(v in inv[l] for l in s) if s else len(on[v])==1)); free.discard(x); num[x]=i
    back={i:x for x,i in num.items()}; nb=iter(ball)
    for gg in range(4):
        ln=[inv[next(nb)] for _ in range(ty[gg][1])]+[l for l in L if back[gg] in l and len(l)==3]
        for (g2,P),l in zip([w for w in B.lines if w[0]==gg],ln):
            for p,x in zip(P,sorted(l-{back[gg]})): num[x]=p
    o=iter(B.outer); [num.setdefault(x,None) for x in range(M)]; num={x:(next(o) if p is None else p) for x,p in num.items()}; assert sorted(num.values())==list(range(M))
    U={tuple(sorted((num[x],num[w]))) for l in L for x,w in itertools.combinations(l,2)}; own=lambda e,t:sat(encU.build(M,y,e,t,c,units=U,sb=False)); g1=None
    ok=own(E,top5); st['this graph accepted']+=ok; st['one edge more rejected']+=not own(E+1,top5)
    if not ok: st['not accepted (order of twins?)']+=len(set(lab))<len(lab)
    if top5: st['top5 controls']+=1; st['top5 one less rejected']+=not own(E,top5-1)
for k,v in st.items(): print(k,v)
