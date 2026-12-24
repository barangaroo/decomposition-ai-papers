import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import sys
from collections import deque
def load(fn):
    t=open(fn).read().split(); n=int(t[0]); tg=list(map(int,t[1:1+n])); e=int(t[1+n]); E=[(int(t[2+n+2*i]),int(t[3+n+2*i])) for i in range(e)]
    return n,tg,E
def girth(n,adj):
    g=10**9
    for s in range(n):
        d=[-1]*n; p=[-1]*n; d[s]=0; q=deque([s])
        while q:
            x=q.popleft()
            for y in adj[x]:
                if d[y]<0: d[y]=d[x]+1; p[y]=x; q.append(y)
                elif p[x]!=y: g=min(g,d[x]+d[y]+1)
    return g
n,tg,E=load(sys.argv[1]); adj=[set() for _ in range(n)]
for a,b in E:
    assert a!=b and b not in adj[a]; adj[a].add(b); adj[b].add(a)
degs=sorted(set(len(a) for a in adj))
print("n=%d edges=%d degset=%s girth=%d deg==tgt:%s"%(n,len(E),degs,girth(n,adj),all(len(adj[i])==tg[i] for i in range(n))))
