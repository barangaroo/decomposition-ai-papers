#!/usr/bin/env python3
"""Referee: own graph6 decoder and girth test (edge deletion + BFS) of the lower-bound certificates."""
import glob, itertools, os, sys
D=os.environ.get("CERTS","/home/user/decomposition.ai/research/results/bipartite-girth10-rect/certs")
def g6(s):
    b=[ord(c)-63 for c in s.strip()]; n=b[0]; assert n<63
    bits=''.join(format(v,'06b') for v in b[1:]); it=iter(bits); E=[]
    for j in range(n):
        for i in range(j):
            if next(it)=='1': E.append((i,j))
    assert '1' not in ''.join(it)
    return n,E
def dist(adj,s,t,ban):
    seen={s};fr=[s];d=0
    while fr:
        d+=1;nx=[]
        for v in fr:
            for w in adj[v]:
                if {v,w}==ban: continue
                if w==t: return d
                if w not in seen: seen.add(w);nx.append(w)
        fr=nx
    return 10**9
for m,n,e in ((19,28,62),(20,28,64),(20,30,67),(19,26,60)):
    f=glob.glob(f"{D}/b468_m{m}_n{n}_e*.g6")[0]
    L=[l for l in open(f).read().split('\n') if l]
    for l in L:
        N,E=g6(l); adj=[set() for _ in range(N)]
        for a,b in E: adj[a].add(b);adj[b].add(a)
        girth=min(dist(adj,a,b,{a,b})+1 for a,b in E)
        col=[None]*N; comps=[]
        for s in range(N):
            if col[s] is None:
                col[s]=0;st=[s];c=[1,0]
                while st:
                    v=st.pop()
                    for w in adj[v]:
                        if col[w] is None: col[w]=1-col[v];c[col[w]]+=1;st.append(w)
                        assert col[w]!=col[v]
                comps.append(c)
        sides={0}
        for c in comps: sides={x+y for x in sides for y in c}
        print(os.path.basename(f),"N",N,"edges",len(E),"want",e,"girth",girth,"components",len(comps),"side m possible",m in sides,
              "OK" if len(E)==e and N==m+n and girth>=10 and m in sides else "BAD")
