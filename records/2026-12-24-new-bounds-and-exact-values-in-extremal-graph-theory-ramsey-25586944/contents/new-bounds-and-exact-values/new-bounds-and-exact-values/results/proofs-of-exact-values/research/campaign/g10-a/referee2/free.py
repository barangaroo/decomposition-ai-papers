#!/usr/bin/env python3
"""Referee 2: labelling-independent test.  For random girth>=10 graphs and a few certificate graphs, solve the CNF of the graph's own
(profile, p-distribution) and (profile, type distribution) freely, symmetry ON: must be SAT.   usage: free.py DIR WORK N [certs]"""
import sys,random
import witness as X
from collections import Counter
R,penc,henc,pcubes=X.R,X.penc,X.henc,X.pcubes
def go(name,m,n,rs,C):
    big=sorted((c for c in C if len(c)>2),key=lambda c:-len(c)); prof=tuple(map(len,big)); sz=sorted(set(prof))[::-1]; e=sum(map(len,C))
    p={r:sum(len(c)-1 for c in C if r in c) for r in rs}
    ty={r:(sum(r in c for c in C if len(c)==2),)+tuple(sum(r in c for c in big if len(c)==d) for d in sz) for r in rs}
    so=R.star_ok; R.star_ok=lambda *x:True; S,T,L=pcubes.pdists(m,n,e,prof); R.star_ok=so; o=[]
    dist=sorted(Counter(ty.values()).items(),key=lambda t:[q[0] for q in T].index(t[0]))
    for E in (penc.build(m,n,prof,dict(Counter(p.values())),S,T)[0],henc.build(m,n,prof,dist)[0]):
        with X.Solver("cd15",bootstrap_with=E.cl) as s: o.append(s.solve())
    print(name,m,n,prof,"coarse",o[0],"fine",o[1],flush=True); return o
if __name__=="__main__":
    rng=random.Random(9); c=Counter()
    if len(sys.argv)>4:
        for f in ("m13_n15_e34","m16_n20_e46","m17_n21_e49","m18_n22_e52","m18_n23_e53"):
            m,n=int(f[1:3]),int(f[5:7]); N,Ed=X.g6(X.CERTS+"/b468_"+f+".g6"); S,adj=X.sides(N,Ed,m); s=set(S)
            for o in [go(f,m,n,S,[set(adj[v]) for v in range(N) if v not in s])]: c["coarse",o[0]]+=1; c["fine",o[1]]+=1
    for i in range(int(sys.argv[3])):
        m=rng.randint(9,14); C=X.randgraph(rng,m,rng.randint(2,6)); o=go("rand%d"%i,m,len(C),list(range(m)),C); c["coarse",o[0]]+=1; c["fine",o[1]]+=1
    print("SUMMARY",dict(c))
