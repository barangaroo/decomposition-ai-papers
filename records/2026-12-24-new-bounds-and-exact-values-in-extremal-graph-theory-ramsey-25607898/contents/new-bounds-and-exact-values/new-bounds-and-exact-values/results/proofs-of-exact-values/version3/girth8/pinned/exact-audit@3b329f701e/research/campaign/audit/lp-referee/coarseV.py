#!/usr/bin/env python3
"""coarseV.py COL4DIR SEED COUNT [YMAX] : own test of Lemma D7 (encV.build) on real girth-8 graphs: row degrees 3 to 5, columns 3 and 4 and one of size 2 whose two rows have degree >= 4.  H = G minus that column.
For every size-4 column l of H (score by own code) the case with root l is written down from the graph, and the graph itself is given as joins, without symmetry clauses:
 score(l) largest: encV must accept;  score(l) not largest: encV must reject, while encU accepts (so the new clauses are what rejects);  largest, one edge more: rejected.
With YMAX: for a largest root also the full CNF with symmetry clauses must be satisfiable (only graphs with at most YMAX size-4 columns)."""
import sys,os,glob,random,itertools,re
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__)); D=os.path.abspath(sys.argv[1]); seed,cnt=map(int,sys.argv[2:4]); ymax=int(sys.argv[4]) if len(sys.argv)>4 else 0; sys.path[:0]=[D,HERE+'/..']; import encU,encV,enc4,acheck; from pysat.solvers import Cadical153
rnd=random.Random(seed); st=Counter(); G0=[]
for f in sorted(glob.glob(HERE+'/../../../results/bipartite-girth8-rect/certs/b46_m*_n*_e*.g6')):
    M,N=map(int,re.search(r'm(\d+)_n(\d+)_e',f).groups())
    if N<=36 and M>=20: g=acheck.matrix(acheck.g6(open(f).read()),M); G0+=[x for x in (g,[list(z) for z in zip(*g)]) if set(map(sum,x))<={3,4,5} and set(map(sum,zip(*x)))<={3,4}]
print('start graphs',len(G0),flush=True)
def sat(z):
    with Cadical153(bootstrap_with=z[1]) as s: return s.solve()
def numbering(M,ty,ball,c,L,big,a,on,dh):
    """own numbering of the points of H as enc4.Ball asks; the lines keep their own names"""
    B=enc4.Ball(M,ty); r=c[1]; at=[tuple(l for l in s if l!=r) for s in c[0] if r in s]; at+=[()]*(4-len(at)); pts=sorted(zip(c[2],at),key=lambda p:(-p[0],-len(p[1]),p[1])); free=set(big[a]); num={}
    for i,(d,s) in enumerate(pts): x=next(v for v in sorted(free) if dh[v]==d and (all(v in big[l] for l in s) if s else len(on[v])==1)); free.discard(x); num[x]=i
    back={i:x for x,i in num.items()}; nb=iter(ball)
    for g in range(4):
        ln=[big[next(nb)] for _ in range(ty[g][1])]+[l for l in L if back[g] in l and len(l)==3]
        for (_,P),l in zip([w for w in B.lines if w[0]==g],ln):
            for p,x in zip(P,sorted(l-{back[g]})): num[x]=p
    o=iter(B.outer); num.update({x:next(o) for x in range(M) if x not in num}); assert sorted(num.values())==list(range(M)); return num
while st['graphs']<cnt:
    g=[r[:] for r in rnd.choice(G0)]; M=len(g); rs=lambda:list(map(sum,g)); cs=[sum(c) for c in zip(*g)]; q=[j for j,c in enumerate(cs) if c==3 and sum(sum(g[i])>=4 for i in range(M) if g[i][j])==3]
    if not q: continue
    two=rnd.choice(q); g[rnd.choice([i for i in range(M) if g[i][two]])][two]=0; keep={i for i in range(M) if g[i][two]}; target=rnd.randint(2,ymax or 12)
    for _ in range(300):                                     # lower the number of size-4 columns
        fo=[j for j,c in enumerate(zip(*g)) if sum(c)==4]
        if len(fo)<=target: break
        j=rnd.choice(fo); w=[i for i in range(M) if g[i][j] and sum(g[i])>=(5 if i in keep else 4)]
        if w: g[rnd.choice(w)][j]=0
    cs=[sum(c) for c in zip(*g)]
    if min(rs())<3 or max(rs())>5 or cs.count(2)!=1 or not set(cs)<={2,3,4} or cs.count(4)<2 or (ymax and cs.count(4)>ymax): continue
    assert acheck.check_matrix(g,'g8')==sum(cs); L=[frozenset(i for i in range(M) if g[i][j]) for j in range(len(cs)) if j!=two]; big=[l for l in L if len(l)==4]; y=len(big); dh=[sum(i in l for l in L) for i in range(M)]; assert min(dh)>=3
    E=sum(dh); top5=rs().count(5); on={i:[a for a,l in enumerate(big) if i in l] for i in range(M)}; S=tuple(sorted(tuple(v) for v in on.values() if len(v)>1)); score=[sum(2*(dh[i]-3)+len(on[i])-1 for i in l) for l in big]; best=max(score)
    st['graphs']+=1; st['size-4 columns',y]+=1; done=set()
    for a in range(y):
        pt={tuple(on[i]):dh[i] for i in big[a] if len(on[i])>1}; at=[s for s in S if a in s]; c=(S,a,tuple(pt[s] for s in at)+tuple(sorted(dh[i] for i in big[a] if len(on[i])==1))); ty,ball,out,lab=encU.place(S,y,a,c[2]); num=numbering(M,ty,ball,c,L,big,a,on,dh)
        X={tuple(sorted((num[x],num[w]))) for l in L for x,w in itertools.combinations(l,2)}; mk='with a marked point' if big[a]&keep else 'no marked point'
        if score[a]==best:
            full=enc4.build
            def nosb(R,yy,t,sb,*k): return full(R,yy,t,False,*k)
            enc4.build=nosb
            try: v1=sat(encV.build(M,y,E,top5,c,units=X)); v2=sat(encV.build(M,y,E+1,top5,c,units=X))
            finally: enc4.build=full
            st['largest score, accepted',mk]+=v1; st['largest score',mk]+=1; st['one edge more, rejected']+=not v2; st['one edge more']+=1
            if not v1: print('LOST',M,y,E,c,flush=True)
            if ymax and not done: done.add(a); v=sat(encV.build(M,y,E,top5,c)); st['with symmetry clauses, satisfiable']+=v; st['with symmetry clauses']+=1
        elif rnd.random()<.4:
            full=enc4.build
            def nosb(R,yy,t,sb,*k): return full(R,yy,t,False,*k)
            enc4.build=nosb
            try: v1=sat(encV.build(M,y,E,top5,c,units=X))
            finally: enc4.build=full
            v2=sat(encU.build(M,y,E,top5,c,units=X,sb=False)); st['not largest: encV rejects']+=not v1; st['not largest: encU accepts']+=v2; st['not largest']+=1
for k,v in sorted(st.items(),key=str): print(k,v)
