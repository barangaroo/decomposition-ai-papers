#!/usr/bin/env python3
"""Full-scale positive controls.  Every witness graph in ../../results/bipartite-girth10-rect/certs with all column
degrees >= 2 (either orientation) is mapped to its profile and row-type distribution.  Checks: (1) the profile and
distribution are in the list produced for E = its edge count WITH the deletion bounds (when min column degree >= 2 is
provable at that E); (2) and (3) below.  Usage: positive.py CADICAL WORK MIN(m+n) MAX(m+n)"""
import sys,os,glob,re,subprocess
from collections import Counter
import networkx as nx, rowtypes as R, henc
HERE=os.path.dirname(os.path.abspath(__file__))
cad,work,minn,maxn=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]); n1=n2=n3=bad=0
for f in sorted(glob.glob(os.path.join(R.B10,"certs","*.g6"))):
    a,b,e=map(int,re.search(r"m(\d+)_n(\d+)_e(\d+)",f).groups())
    if not minn<=a+b<=maxn: continue
    G=nx.from_graph6_bytes(open(f,"rb").read().strip().splitlines()[0])
    assert G.number_of_edges()==e
    # choose sides of size a / b over components
    comps=[nx.bipartite.sets(G.subgraph(c)) for c in nx.connected_components(G)]
    import itertools
    side=next(set().union(*[q[k] for q,k in zip(comps,ks)]) for ks in itertools.product((0,1),repeat=len(comps)) if sum(len(q[k]) for q,k in zip(comps,ks))==a)
    for rows in (side,set(G)-side):
        cols=set(G)-rows; m,n=len(rows),len(cols)
        if min(G.degree(c) for c in cols)<2: continue
        prof=tuple(sorted((G.degree(c) for c in cols if G.degree(c)>2),reverse=True)); sizes=sorted(set(prof),reverse=True)
        cnt=Counter(tuple(sum(G.degree(c)==d for c in G[r]) for d in [2]+sizes) for r in rows)
        u=R.ub(m,n-1); listed="n/a"
        if m<=n and u is not None and e-u>=2:
            sz,T,mn,o=R.distributions(m,n,e,prof)
            listed=any({T[i][0]:k for i,k in c}==dict(cnt) for w,c in o); n1+=1; bad+=not listed
        dist=sorted(cnt.items())
        # (2) the witness itself, as unit clauses, satisfies the CNF without symmetry breaking (ball constraint included)
        typ=lambda r:tuple(sum(G.degree(c)==d for c in G[r]) for d in [2]+sizes)
        rs=sorted(rows,key=typ); big=sorted((c for c in cols if G.degree(c)>2),key=lambda c:-G.degree(c))
        enc,B,g=henc.build(m,n,prof,dist,sym=False)
        for x,r in enumerate(rs):
            for i,c in enumerate(big): enc.add([B[x][i] if G.has_edge(r,c) else -B[x][i]])
        two={frozenset(rs.index(r) for r in G[c]) for c in cols if G.degree(c)==2}
        for x in range(m):
            for y in range(x): enc.add([g[x,y] if frozenset((x,y)) in two else -g[x,y]])
        fn=os.path.join(work,"pos%d.cnf"%os.getpid()); enc.write(fn)
        fix=subprocess.run([cad,"-q","-n","-t","100",fn],stdout=subprocess.DEVNULL).returncode; n2+=1; bad+=fix!=10
        # (3) free solve of the real cube CNF (symmetry breaking on); hitting the time cap is inconclusive, UNSAT is an error
        free="skipped"
        if m<=n:
            henc.build(m,n,prof,dist)[0].write(fn)
            rc=subprocess.run([cad,"-q","-n","-t","100",fn],stdout=subprocess.DEVNULL).returncode; bad+=rc==20
            free={10:"SAT",20:"UNSAT"}.get(rc,"time cap"); n3+=rc==10
        os.remove(fn)
        print(m,n,e,prof,"listed",listed,"| witness accepted",fix==10,"| free solve",free,flush=True)
print("listed checks",n1,"witness checks",n2,"free solves SAT",n3,"bad",bad)
