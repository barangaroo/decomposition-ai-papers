import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
# usage: buildtable.py partsfile graphsdir searchdir girth outdir prefix
import sys,json,glob,re,networkx as nx,csv,os,collections
PF,GD,SD,GIR,O,PRE=sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]),sys.argv[5],sys.argv[6]
os.makedirs(f'{O}/certs',exist_ok=True)
rows={}
for l in open(PF):
    p=l.split(); N,E,tag=int(p[0]),int(p[1]),p[2]
    if N<17: continue
    rows[N]=(E,tag,set(int(x) for x in p[4:] if x.isdigit()))
L,U,src={},{},{}
for N,(E,tag,parts) in rows.items():
    if tag=='maybe': continue
    for m in range(1,N//2+1):
        n=N-m
        if m in parts: L[m,n]=U[m,n]=E
        else: U[m,n]=E-1 if tag=='all' else E
for f in glob.glob(f'{SD}/best_*.g6'):
    m,n=map(int,re.search(r'best_(\d+)_(\d+)',f).groups()); e=nx.from_graph6_bytes(open(f).read().strip().encode()).number_of_edges()
    if (m,n) in U and e>L.get((m,n),-1): L[m,n]=e
key=lambda a,b:(min(a,b),max(a,b))
for it in range(200):
    ch=False
    for (m,n) in list(U):
        for a,b in ((m-1,n),(m,n-1)):
            k=key(a,b)
            if k in L and L[k]+1>L.get((m,n),-1): L[m,n]=L[k]+1; ch=True
        for a,b in ((m+1,n),(m,n+1)):
            k=key(a,b)
            if k in U and U[k]<U[m,n]: U[m,n]=U[k]; ch=True
    if not ch: break
graphs={}
for f in glob.glob(f'{GD}/**/*.s6',recursive=True):
    N=int(re.search(r'_n(\d+)e',f).group(1)); graphs.setdefault(N,[]).extend((nx.from_sparse6_bytes(l.strip().encode()),f.split('/')[-1]) for l in open(f) if l.strip())
def sides(G):
    comps=[nx.bipartite.sets(G.subgraph(c)) for c in nx.connected_components(G)]
    res=[(set(),set())]
    for a,b in comps: res=[(x|a,y|b) for x,y in res]+[(x|b,y|a) for x,y in res]
    return res
def norm(G,A,B):
    mp={v:i for i,v in enumerate(sorted(A))}; mp.update({v:len(A)+i for i,v in enumerate(sorted(B))})
    H=nx.Graph(); H.add_nodes_from(range(len(A)+len(B))); H.add_edges_from((mp[u],mp[v]) for u,v in G.edges()); return H
memo={}
def build(m,n,depth=0):
    if (m,n) in memo: return memo[m,n]
    e=L[m,n]; N=m+n
    for G,f in graphs.get(N,[]):
        if G.number_of_edges()==e:
            for A,B in sides(G):
                if len(A)==m: memo[m,n]=(norm(G,A,B),'Afzaly-McKay list '+f); return memo[m,n]
    p=f'{SD}/best_{m}_{n}.g6'
    if os.path.exists(p):
        G=nx.from_graph6_bytes(open(p).read().strip().encode())
        if G.number_of_edges()==e: memo[m,n]=(G,'local search'); return memo[m,n]
    if depth>80: return None
    for a,b in ((m-1,n),(m,n-1)):
        k=key(a,b)
        if L.get(k)!=e-1: continue
        r=build(*k,depth=depth+1)
        if r is None: continue
        H,_=r; a2,b2=k
        G=nx.Graph(); G.add_nodes_from(range(N))
        if (a2,b2)==(m,n-1):   # add right vertex joined to left vertex 0
            G.add_edges_from(H.edges()); G.add_edge(0,N-1)
        elif (a2,b2)==(m-1,n): # add left vertex at index m-1
            G.add_edges_from(((u if u<a2 else u+1),(v if v<a2 else v+1)) for u,v in H.edges()); G.add_edge(a2,a2+1)
        elif (a2,b2)==(n,m-1): # neighbour stored swapped: H has left n, right m-1; swap sides then add left vertex
            Hs=nx.relabel_nodes(H,{v:(v+m-1 if v<n else v-n) for v in H}); G.add_edges_from(((u if u<m-1 else u+1),(v if v<m-1 else v+1)) for u,v in Hs.edges()); G.add_edge(m-1,m)
        else: continue
        memo[m,n]=(G,f'pendant vertex added to ({a2},{b2})'); return memo[m,n]
    return None
def okg(G):
    if G.number_of_edges()==0 or nx.is_forest(G): return True
    return nx.girth(G)>=GIR
out=[]
for (m,n) in sorted(U,key=lambda k:(k[0]+k[1],k[0])):
    if m<3 or L.get((m,n))!=U[m,n]: continue
    r=build(m,n)
    if r is None: print('nocert',m,n); continue
    G,how=r; N=m+n; E,tag,_=rows[N]
    assert G.number_of_nodes()==N and G.number_of_edges()==U[m,n] and all((u<m)!=(v<m) for u,v in G.edges()) and okg(G), (m,n,how)
    ub=(f'listed graph on N={N} has sides ({m},{n}); E(N)={E} exact' if how.startswith('Afzaly') else
        f'complete list N={N} (E={E}) has no ({m},{n}) graph -> <= {E-1}' if U[m,n]==E-1 else 'monotone from larger exact cell')
    fn=f'certs/{PRE}_m{m}_n{n}_e{U[m,n]}.g6'; open(f'{O}/{fn}','wb').write(nx.to_graph6_bytes(G,header=False))
    out.append(dict(m=m,n=n,ex=U[m,n],lower_bound_from=how,upper_bound_from=ub,new=('read off list' if how.startswith('Afzaly') else 'yes'),cert=fn))
w=csv.DictWriter(open(f'{O}/exact_table.csv','w',newline=''),fieldnames=list(out[0])); w.writeheader(); w.writerows(out)
print(len(out),collections.Counter(r['new'] for r in out),collections.Counter(r['upper_bound_from'].split()[0] for r in out))
