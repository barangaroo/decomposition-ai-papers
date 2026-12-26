import sys,glob,os,re,networkx as nx
from collections import deque
def girth(G):
    best=10**9
    for s in G:
        dist={s:0};par={s:None};q=deque([s])
        while q:
            u=q.popleft()
            for w in G[u]:
                if w not in dist: dist[w]=dist[u]+1;par[w]=u;q.append(w)
                elif par[u]!=w: best=min(best,dist[u]+dist[w]+1)
    return best
for f in sorted(glob.glob(sys.argv[1]+'/*.g6')):
    r,m,g,n=map(int,re.match(r'r(\d+)_m(\d+)_g(\d+)_n(\d+)',os.path.basename(f)).groups())
    G=nx.from_graph6_bytes(open(f,'rb').read().strip())
    degs=set(dict(G.degree()).values())
    print(os.path.basename(f),'n',G.number_of_nodes()==n,'degset',degs=={r,m},'girth',girth(G),'ok',G.number_of_nodes()==n and degs=={r,m} and girth(G)>=g)
