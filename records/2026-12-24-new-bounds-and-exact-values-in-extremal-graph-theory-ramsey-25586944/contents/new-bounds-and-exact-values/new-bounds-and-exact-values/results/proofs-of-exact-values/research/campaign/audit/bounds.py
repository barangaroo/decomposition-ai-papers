"""Upper-bound table built only from: star lemma for min(m,n)<=10, one-step min-degree deletion, and cells
refuted by our own CNF + cake_lpr in this directory.  Nothing external is read."""
from functools import lru_cache
import itertools
def brute_f4(m):
    P=list(itertools.combinations(range(m),2)); best=0
    def rec(i,adj,e):
        nonlocal best
        best=max(best,e)
        if e+len(P)-i<=best: return
        a,b=P[i]
        # adding ab must not close a cycle of length 3 or 4
        N=adj[a]; ok=not (N&adj[b]) and not any(adj[v]&adj[b]&~(1<<a) for v in range(m) if N>>v&1 and v!=b)
        if ok:
            A=list(adj); A[a]|=1<<b; A[b]|=1<<a; rec(i+1,A,e+1)
        rec(i+1,adj,e)
    rec(0,[0]*m,0); return best
F4=[0]+[brute_f4(m) for m in range(1,7)]
for m in range(7,11): F4.append(m*F4[m-1]//(m-2))
F3=[m*m//4 for m in range(60)]
class Table:
    def __init__(s,fam): s.fam=fam; s.cert={}; s.memo={}
    def setcert(s,m,n,u): s.cert[min(m,n),max(m,n)]=u; s.memo={}
    def U(s,m,n):
        if m>n: m,n=n,m
        if m==0: return 0
        if m==1: return n
        if (m,n) in s.memo: return s.memo[m,n]
        why=[]
        f=F3 if s.fam=='g8' else F4
        if m<len(f): why.append(n+f[m])
        if n<len(f): why.append(m+f[n])
        why.append(m*s.U(m-1,n)//(m-1)); why.append(n*s.U(m,n-1)//(n-1))
        if (m,n) in s.cert: why.append(s.cert[m,n])
        s.memo[m,n]=min(why); return s.memo[m,n]
