import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import glob,re,os,sys,subprocess,random,networkx as nx
from multiprocessing import Pool
exec(open('rect10.py').read().split("gaps=sorted")[0])
D='lit2/dl/x_b468'; GF='/tmp/claude-0/s/929936469962/scratchpad/gen/code/gf'
graphs={}
for f in glob.glob(f'{D}/**/*.s6',recursive=True):
    N=int(re.search(r'_n(\d+)e',f).group(1))
    if N>=17: graphs.setdefault(N,[]).extend(nx.from_sparse6_bytes(l.strip().encode()) for l in open(f) if l.strip())
def sides(G):
    comps=[nx.bipartite.sets(G.subgraph(c)) for c in nx.connected_components(G)]
    res=[(set(),set())]
    for a,b in comps: res=[(x|a,y|b) for x,y in res]+[(x|b,y|a) for x,y in res]
    return res
def write(G,A,B,path):
    m={v:i for i,v in enumerate(sorted(A))}; m.update({v:len(A)+i for i,v in enumerate(sorted(B))})
    H=nx.Graph(); H.add_nodes_from(range(len(A)+len(B))); H.add_edges_from((m[u],m[v]) for u,v in G.edges())
    open(path,'wb').write(nx.to_graph6_bytes(H,header=False))
def seeds(m,n):
    out=[]; N=m+n
    for G in graphs.get(N+1,[])[:20]:
        for A,B in sides(G):
            for (X,Y,big) in ((A,B,'B'),):
                if len(X)==m and len(Y)==n+1:
                    v=min(Y,key=G.degree); H=G.copy(); H.remove_node(v); out.append((H,X,Y-{v}))
                if len(X)==m+1 and len(Y)==n:
                    v=min(X,key=G.degree); H=G.copy(); H.remove_node(v); out.append((H,X-{v},Y))
    for G in graphs.get(N-1,[])[:20]:
        for A,B in sides(G):
            if len(A)==m-1 and len(B)==n: H=G.copy(); H.add_node(10**6); out.append((H,A|{10**6},B))
            if len(A)==m and len(B)==n-1: H=G.copy(); H.add_node(10**6); out.append((H,A,B|{10**6}))
    random.shuffle(out); return out[:4]
def job(args):
    m,n,core=args; N=m+n; best=-1
    cand=seeds(m,n); paths=[]
    for i,(G,A,B) in enumerate(cand):
        p=f'rect10/seed_{m}_{n}_{i}.g6'; write(G,A,B,p); paths.append(p)
    paths.append('-')
    for i,p in enumerate(paths):
        out=f'rect10/out_{m}_{n}_{i}.g6'
        r=subprocess.run(['taskset','-c',str(core),GF,'4,6,8',str(N),p,out,str(random.randrange(10**9)),'12','0.4','0.05','20',str(m)],capture_output=True,text=True)
        G=nx.from_graph6_bytes(open(out).read().strip().encode()); e=G.number_of_edges()
        assert all((u<m)!=(v<m) for u,v in G.edges()) and (nx.girth(G)>=10 or nx.is_forest(G))
        if e>best: best=e; os.replace(out,f'rect10/best_{m}_{n}.g6')
    return m,n,best
cells=[(m,n) for (m,n) in U if m>=8 and U[m,n]-L.get((m,n),0)<=4 and L.get((m,n),-1)<U[m,n]]
cells.sort(key=lambda c:c[0]+c[1])
print(len(cells),flush=True)
with Pool(4) as P:
    for i,(m,n,b) in enumerate(P.imap_unordered(job,[(m,n,i%4) for i,(m,n) in enumerate(cells)])):
        print(m,n,b,'L',L.get((m,n)),'U',U[m,n],'EXACT' if b==U[m,n] else '',flush=True)
