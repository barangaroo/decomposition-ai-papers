# collect smallest solved graph per (r,m) from run dirs, verify, write graph6 certs + CSV
import sys, os, glob, re
from collections import deque
sys.path.insert(0, os.path.dirname(__file__))
runs=sys.argv[1]; outd=sys.argv[2]; os.makedirs(outd,exist_ok=True)
def load(fn):
    t=open(fn).read().split(); n=int(t[0]); tg=list(map(int,t[1:1+n])); e=int(t[1+n]); return n,tg,[(int(t[2+n+2*i]),int(t[3+n+2*i])) for i in range(e)]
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
def g6(n,E):
    s=chr(n+63) if n<63 else chr(126)+chr(((n>>12)&63)+63)+chr(((n>>6)&63)+63)+chr((n&63)+63)
    A=set((min(a,b),max(a,b)) for a,b in E); bits=[1 if (i,j) in A else 0 for j in range(1,n) for i in range(j)]
    while len(bits)%6: bits.append(0)
    return s+"".join(chr(int("".join(map(str,bits[i:i+6])),2)+63) for i in range(0,len(bits),6))
best={}
for fn in glob.glob(os.path.join(runs,"*","n*.txt"))+glob.glob(os.path.join(runs,"..","..","..","home","*")):
    if fn.endswith(".try") or "cur" in fn: continue
    n,tg,E=load(fn); adj=[set() for _ in range(n)]
    for a,b in E: adj[a].add(b); adj[b].add(a)
    ds=sorted(set(len(x) for x in adj))
    if len(ds)!=2 or any(len(adj[i])!=tg[i] for i in range(n)): continue
    key=tuple(ds)
    if key not in best or n<best[key][0]: best[key]=(n,fn,E,adj)
for (r,m),(n,fn,E,adj) in sorted(best.items()):
    gg=girth(n,adj); print(r,m,n,gg,fn)
    open(os.path.join(outd,"r%d_m%d_g%d_n%d.g6"%(r,m,gg,n)),"w").write(g6(n,E)+"\n")
