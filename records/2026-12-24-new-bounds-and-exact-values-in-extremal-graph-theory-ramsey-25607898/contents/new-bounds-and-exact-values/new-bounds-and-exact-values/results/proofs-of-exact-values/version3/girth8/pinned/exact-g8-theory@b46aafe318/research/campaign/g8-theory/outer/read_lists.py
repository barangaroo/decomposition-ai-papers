import sys,glob,re,json; sys.path.insert(0,'/home/user/decomposition.ai/research/campaign/g8-theory')
import networkx as nx, climb
from implied import TABLE
from collections import defaultdict
W={}
for f in sorted(glob.glob('mckay/x/**/b46_n*',recursive=True)):
    N,E=map(int,re.search(r'_n(\d+)e(\d+)',f).groups())
    if N<54: continue
    data=[l for l in open(f,'rb').read().split(b'\n') if l]; S=defaultdict(int)
    for l in data:
        G=nx.from_sparse6_bytes(l) if l[:1]==b':' else nx.from_graph6_bytes(l)
        assert G.number_of_edges()==E and G.number_of_nodes()==N and nx.is_bipartite(G) and nx.girth(G)>=8
        sums={0}
        for c in nx.connected_components(G):
            a,b=map(len,nx.bipartite.sets(G.subgraph(c))); sums={s+x for s in sums for x in(a,b)}
        for s in sums:
            if s<=N-s: S[s,N-s]+=1
    print(N,E,len(data),dict(S),flush=True)
    for c in S: W[c]=E
LB=climb.lower_bounds(36)
for c,v in W.items(): LB[c]=max(LB.get(c,0),v)
g=lambda m,n:LB.get((min(m,n),max(m,n)),0)
for _ in range(3):
    for N in range(40,73):
        for m in range(18,N//2+1): LB[m,N-m]=max(g(m,N-m),g(m-1,N-m)+1,g(m,N-m-1)+1)
    for N in range(72,40,-1):
        for m in range(18,N//2+1):
            n=N-m;e=g(m,n)
            for a,b,d in((m-1,n,e//m),(m,n-1,e//n)): k=(min(a,b),max(a,b)); LB[k]=max(LB.get(k,0),e-d)
U=climb.Bounds()
for c,v in TABLE.items(): U.add(*c,v)
U.add(22,26,78);U.add(23,25,78)
for m in range(24,34): print(m,*['%3d%s'%(g(m,n),'t ' if (m,n) in TABLE else '= ' if U(m,n)==g(m,n) else '+%d'%(U(m,n)-g(m,n))) if n>=m else '     ' for n in range(26,37)])
json.dump([[m,n,g(m,n)] for m in range(24,34) for n in range(m,37)],open('lb.json','w'))
