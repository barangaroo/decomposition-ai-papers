#!/usr/bin/env python3
"""Exhaustive check: number of labelled models (projected on x,g) of my encoder (sym 0) and of henc (sym/ball off, and ball on)
 vs brute force over all graphs, for small m; also orbit coverage of henc's symmetry breaking; and Enc.card with repeated literals."""
import sys,os,itertools,random
from collections import Counter
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),".."))
import henc,refenc
from pysat.solvers import Cadical153,Glucose4
from controls import girth
def models(nv,cl,V):
    s=Glucose4(bootstrap_with=[list(c) for c in cl]) if all(len(c) for c in cl) else None
    out=set()
    while s and s.solve():
        M=s.get_model(); k=tuple(M[v-1]>0 for v in V); out.add(k); s.add_clause([-v if b else v for v,b in zip(V,k)])
    return out
def brute(m,prof,kmax):
    """all hypergraphs: big columns with sizes prof (labelled), g any graph with <=kmax edges, girth>=10"""
    prs=list(itertools.combinations(range(m),2)); res=[]
    for bigs in itertools.product(*[itertools.combinations(range(m),d) for d in prof]):
        for k in range(kmax+1):
            for es in itertools.combinations(prs,k):
                cols=list(bigs)+list(es); ed=[(a,m+j) for j,c in enumerate(cols) for a in c]
                if girth(m+len(cols),ed)>=10: res.append((bigs,es))
    return res
tot=0
for m,prof,kmax in ((5,(),5),(5,(3,),4),(6,(3,),4),(6,(4,),3),(6,(3,3),3),(7,(3,3),2),(7,(4,3),2),(6,(5,),2),(7,(3,3,3),2)):
    sz=sorted(set(prof),reverse=True); by={}
    for bigs,es in brute(m,prof,kmax):
        T=[tuple([sum(a in e for e in es)]+[sum(a in b for b in bigs if len(b)==d) for d in sz]) for a in range(m)]
        if all(T[i]>=T[i+1] for i in range(m-1)): by.setdefault(tuple(T),set()).add((bigs,es))
    for T,gs in by.items():
        d=sorted(Counter(T).items(),reverse=True); n=len(prof)+len(next(iter(gs))[1])
        key=lambda B,g,b:tuple([a in b[0][i] for a in range(m) for i in range(len(prof))]+[(p in b[1]) for p in itertools.combinations(range(m),2)])
        want={key(0,0,b) for b in gs}
        F,x,h=refenc.encode(m,prof,list(T),0); V=[v for r in x for v in r]+[h[p] for p in itertools.combinations(range(m),2)]
        assert models(F.n,F.c,V)==want,("mine",m,prof,T)
        F,x,h=refenc.encode(m,prof,list(T),0,ball=True); assert models(F.n,F.c,[v for r in x for v in r]+[h[p] for p in itertools.combinations(range(m),2)])==want,"mine ball"
        for sym,ball in ((False,False),(False,True),(True,True),('mine',True)):
            if sym=='mine': E,B,g=refenc.encode(m,prof,list(T),3,ball=True); E.nv,E.cl=E.n,E.c
            else: E,B,g=henc.build(m,n,prof,d,sym=sym,ball=ball)
            V=[v for r in B for v in r]+[g[p] for p in itertools.combinations(range(m),2)]
            got=models(E.nv,E.cl,V)
            if not sym: assert got==want,("theirs",m,prof,T,ball,len(got),len(want))
            else:
                assert got<=want
                # every orbit under type/size preserving permutations must be hit
                cls=[[i for i in range(m) if T[i]==t] for t in dict.fromkeys(T)]; cc=[[i for i in range(len(prof)) if prof[i]==s] for s in sz]
                seen=set()
                for k in got:
                    bigs=[frozenset(a for a in range(m) if k[a*len(prof)+i]) for i in range(len(prof))]
                    es=[p for p,b in zip(itertools.combinations(range(m),2),k[m*len(prof):]) if b]
                    for ps in itertools.product(*[itertools.permutations(c) for c in cls]):
                        mp={a:b for c,q in zip(cls,ps) for a,b in zip(c,q)}
                        nb=[tuple(sorted(mp[a] for a in b)) for b in bigs]; ne=tuple(sorted(tuple(sorted((mp[a],mp[b]))) for a,b in es))
                        for qs in itertools.product(*[itertools.permutations(c) for c in cc]):
                            z=[None]*len(prof)
                            for c,q in zip(cc,qs):
                                for a,b in zip(c,q): z[b]=nb[a]
                            seen.add((tuple(z),ne))
                assert seen==gs,("orbit missed",m,prof,T,len(seen),len(gs))
        tot+=1
    print("m",m,"prof",prof,"type sequences",len(by),"graphs",sum(map(len,by.values())),"ok",flush=True)
print("type sequences checked",tot)
rnd=random.Random(1); c=0
for _ in range(1500):
    N=rnd.randint(1,7); w=[rnd.randint(1,6) for _ in range(N)]; k=rnd.randint(0,sum(w)+1); kind=rnd.choice(("eq","le")); wt=w if kind=="le" else [1]*N; k=k if kind=="le" else rnd.randint(0,N+1)
    for big in (0,1):
        E=henc.Enc(); V=[E.new() for _ in range(N)]; lits=[v for v,q in zip(V,wt) for _ in range(q)]
        if big and kind=="le": lits=lits*8; kk=k*8+rnd.randint(0,7)
        else: kk=k
        E.card(lits,kk,kind); bad=any(len(q)==0 for q in E.cl); s=Glucose4(bootstrap_with=[q for q in E.cl if q])
        for a in itertools.product((0,1),repeat=N):
            S=sum(x*lits.count(v) for x,v in zip(a,V)); t=(S==kk) if kind=="eq" else S<=kk
            r=(not bad) and s.solve(assumptions=[v if x else -v for x,v in zip(a,V)]); assert r==t,(w,kk,kind,a,r,t); c+=1
        s.delete()
print("Enc.card evaluations",c,"ok")
