#!/usr/bin/env python3
"""Tests of the coarse level.  small M1-M2 N1-N2: SAT/UNSAT agreement of all coarse cubes (no deletion bounds) with encode.py
--exact --colmin=2; every model is decoded and checked.  wit MIN MAX: every witness graph with min column degree >= 2 and
rows <= columns satisfies its own coarse cube (as units, no symmetry breaking), and its p-distribution is in the plan list when
min column degree >= 2 is provable.  Usage: validate2.py small|wit A B CADICAL WORK"""
import sys,os,subprocess,itertools,re,glob
from collections import Counter
import rowtypes as R,penc,pcubes
from validate import OLD,solve,girth
mode,A,B_,cad,work=sys.argv[1:6]; bad=n1=n2=0
if mode=="small":
    a,b=map(int,A.split("-")); c,d=map(int,B_.split("-")); R.star_ok=lambda *x:True
    for m in range(a,b+1):
        for n in range(c,d+1):
            for E in range(2*n,2*n+30):
                f=os.path.join(work,"p2o%d.cnf"%os.getpid()); subprocess.run([sys.executable,OLD,str(m),str(n),str(E),f,"--exact","--colmin=2"],check=True,stdout=subprocess.DEVNULL)
                rc,_=solve(cad,f); profs=[]
                def rec(rem,mx,cur):
                    if rem==0: profs.append(tuple(cur)); return
                    for e in range(min(rem,mx),0,-1): rec(rem-e,e,cur+[e+2])
                rec(E-2*n,E-2*n,[]); got=False; k=0
                for p in profs:
                    if len(p)>n or (p and p[0]>m): continue
                    s,T,o=pcubes.pdists(m,n,E,p)
                    for q in o:
                        enc,B,g=penc.build(m,n,p,q,s,T); enc.write(f); r2,mod=solve(cad,f); k+=1; assert r2 in(10,20)
                        if r2==10:
                            got=True; cols=[[x for x in range(m) if B[x][i] in mod] for i in range(len(p))]+[[x,y] for x,y in itertools.combinations(range(m),2) if g[x,y] in mod]
                            assert len(cols)==n and sum(map(len,cols))==E and girth(m,cols)>=10
                            assert Counter(sum(len(c)-1 for c in cols if x in c) for x in range(m))==Counter(q)
                ok=got==(rc==10); bad+=not ok; n1+=1
                print(m,n,E,"SAT" if got else "UNSAT","cubes",k,"OK" if ok else "MISMATCH",flush=True)
                if rc==20: break
else:
    import networkx as nx
    for f in sorted(glob.glob(os.path.join(R.B10,"certs","*.g6"))):
        a,b,e=map(int,re.search(r"m(\d+)_n(\d+)_e(\d+)",f).groups())
        if not int(A)<=a+b<=int(B_): continue
        G=nx.from_graph6_bytes(open(f,"rb").read().strip().splitlines()[0]); assert G.number_of_edges()==e
        comps=[nx.bipartite.sets(G.subgraph(c)) for c in nx.connected_components(G)]
        side=next(set().union(*[q[k] for q,k in zip(comps,ks)]) for ks in itertools.product((0,1),repeat=len(comps)) if sum(len(q[k]) for q,k in zip(comps,ks))==a)
        cols=set(G)-side; m,n=a,b
        if min(G.degree(c) for c in cols)<2: continue
        big=sorted((c for c in cols if G.degree(c)>2),key=lambda c:-G.degree(c)); prof=tuple(G.degree(c) for c in big)
        pv={r:sum(G.degree(c)-1 for c in G[r]) for r in side}; rs=sorted(side,key=lambda r:pv[r]); q=dict(Counter(pv.values()))
        u=R.ub(m,n-1); listed="n/a"
        if u is not None and e-u>=2: listed=q in pcubes.pdists(m,n,e,prof)[2]; bad+=not listed
        so=R.star_ok; R.star_ok=lambda *x:True; s,T,_=pcubes.pdists(m,n,e,prof); R.star_ok=so
        enc,B,g=penc.build(m,n,prof,q,s,T,sym=False)
        for x,r in enumerate(rs):
            for i,c in enumerate(big): enc.add([B[x][i] if G.has_edge(r,c) else -B[x][i]])
        two={frozenset(rs.index(r) for r in G[c]) for c in cols if G.degree(c)==2}
        for x in range(m):
            for y in range(x): enc.add([g[x,y] if frozenset((x,y)) in two else -g[x,y]])
        fn=os.path.join(work,"p2w%d.cnf"%os.getpid()); enc.write(fn); rc,_=solve(cad,fn); bad+=rc!=10; n2+=1
        print(m,n,e,prof,"listed",listed,"accepted",rc==10,flush=True)
print("small",n1,"witness",n2,"bad",bad)
