# From a Moore ({4,M};7) graph (hub = vertex with degree M), delete hub-neighbour a and its 3 children,
# add hub2 joined to a's grandchildren. Report pairwise distances among grandchildren in G - {a, children}.
import sys, itertools, random
from collections import deque
def load(fn):
    t=open(fn).read().split(); n=int(t[0]); tg=list(map(int,t[1:1+n])); e=int(t[1+n]); return n,tg,[(int(t[2+n+2*i]),int(t[3+n+2*i])) for i in range(e)]
def save(fn,n,tg,E):
    open(fn,"w").write("%d\n%s\n%d\n"%(n," ".join(map(str,tg)),len(E))+"".join("%d %d\n"%e for e in E))
def dists(adj,s,removed):
    d={s:0}; q=deque([s])
    while q:
        x=q.popleft()
        for y in adj[x]:
            if y not in removed and y not in d: d[y]=d[x]+1; q.append(y)
    return d
fn=sys.argv[1]; m_target=int(sys.argv[2]); out=sys.argv[3] if len(sys.argv)>3 else None
n,tg,E=load(fn); adj=[set() for _ in range(n)]
for a,b in E: adj[a].add(b); adj[b].add(a)
h=max(range(n),key=lambda v:len(adj[v])); best=None
for a in adj[h]:
    ch=[c for c in adj[a] if c!=h]; rem={a,*ch}; gc=[x for c in ch for x in adj[c] if x!=a]
    D={x:dists(adj,x,rem) for x in gc}
    bad=[(x,y,D[x].get(y,99)) for x,y in itertools.combinations(gc,2) if D[x].get(y,99)<5]
    hist={}
    for x,y in itertools.combinations(gc,2): k=D[x].get(y,99); hist[k]=hist.get(k,0)+1
    print("a=%d bad pairs=%d hist=%s"%(a,len(bad),dict(sorted(hist.items()))))
    if best is None or len(bad)<best[0]: best=(len(bad),a,ch,gc,D)
if out:
    nb,a,ch,gc,D=best
    # greedy max compatible subset of grandchildren for hub2 (pairwise dist>=5)
    order=gc[:]; random.shuffle(order); S=[]
    for x in order:
        if all(D[x].get(y,99)>=5 for y in S): S.append(x)
    rem={a,*ch}; keep=[v for v in range(n) if v not in rem]; mp={v:i for i,v in enumerate(keep)}
    E2=[(mp[x],mp[y]) for x,y in E if x not in rem and y not in rem]
    N=len(keep)+1; hub2=N-1; tg2=[4]*N; tg2[mp[h]]=m_target; tg2[hub2]=m_target
    E2+=[(mp[x],hub2) for x in S[:m_target]]
    save(out,N,tg2,E2); print("seed n=%d hub2 gets %d of %d grandchildren"%(N,min(len(S),m_target),len(gc)))
