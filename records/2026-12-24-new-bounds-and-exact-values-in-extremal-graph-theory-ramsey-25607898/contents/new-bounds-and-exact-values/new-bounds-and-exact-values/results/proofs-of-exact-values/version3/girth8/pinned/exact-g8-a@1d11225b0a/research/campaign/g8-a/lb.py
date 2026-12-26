"""Lower bounds for ex(m,n), girth>=8, from the certificate graphs: greedy vertex
deletion and pendant-vertex addition.  Every graph is re-checked (exact girth test).
Writes lb.json {"m,n": [edges as row->cols]}."""
import glob, json, os, itertools, random
from driver import G8, key, HERE
def ok(R):  # rows as sets of columns
    m=len(R)
    for a,b in itertools.combinations(range(m),2):
        if len(R[a]&R[b])>1: return False
    P=[[bool(a!=b and R[a]&R[b]) for b in range(m)] for a in range(m)]
    for a,b,c in itertools.combinations(range(m),3):
        if P[a][b] and P[b][c] and P[a][c] and not (R[a]&R[b]&R[c]): return False
    return True
def tr(R,n): return [frozenset(i for i in range(len(R)) if j in R[i]) for j in range(n)]
best={}
def put(R,n):
    m=len(R)
    if m>n: R=tr(R,n); m,n=n,m
    e=sum(map(len,R))
    if (m,n) in best and sum(map(len,best[m,n]))>=e: return False
    assert ok(R); best[m,n]=R; return True
def g6(line):
    b=[ord(c)-63 for c in line.strip()]; N=b[0]; bits=[(v>>k)&1 for v in b[1:] for k in range(5,-1,-1)]
    adj=[set() for _ in range(N)]; t=0
    for j in range(1,N):
        for i in range(j):
            if bits[t]: adj[i].add(j); adj[j].add(i)
            t+=1
    return adj
def bip(adj,m):
    """all bipartitions with a side of size m (components may be flipped)"""
    N=len(adj); col=[None]*N; comps=[]
    for s in range(N):
        if col[s] is None:
            col[s]=0; q=[s]; A=[[s],[]]
            for u in q:
                for w in adj[u]:
                    if col[w] is None: col[w]=1-col[u]; A[col[w]].append(w); q.append(w)
            comps.append(A)
    for f in itertools.product((0,1),repeat=len(comps)):
        S=[v for A,x in zip(comps,f) for v in A[x]]
        if len(S)==m: return S
def main():
    random.seed(1)
    for f in glob.glob(G8+'/certs/*.g6'):
        p=os.path.basename(f).split('_'); m,n=[int(q[1:]) for q in p if q[0] in 'mn' and q[1:].isdigit()][:2]
        adj=g6(open(f).readline()); S=bip(adj,m); T=[v for v in range(len(adj)) if v not in S]
        put([frozenset(T.index(w) for w in adj[v]) for v in S],n)
    old=os.path.join(HERE,'lb.json')      # keep graphs found by SAT
    if os.path.exists(old):
        for k,v in json.load(open(old)).items(): put([frozenset(r) for r in v],int(k.split(',')[1]))
    for m in range(4,15):                 # columns of degree 2 = edges of a triangle-free graph
        a=m//2; E=[(i,a+j) for i in range(a) for j in range(m-a)]
        for n in range(m,min(39,len(E))+1): put([frozenset(t for t in range(n) if i in E[t]) for i in range(m)],n)
    ch=True
    while ch:
        ch=False
        for (m,n) in sorted(best,key=sum,reverse=True):
            R=best[m,n]; C=tr(R,n)
            i=min(range(m),key=lambda i:len(R[i])); j=min(range(n),key=lambda j:len(C[j]))
            if m>2: ch|=put(R[:i]+R[i+1:],n)
            if n>2: ch|=put(tr(C[:j]+C[j+1:],m),n-1)
            if n<39: ch|=put([R[0]|{n}]+R[1:],n+1)
            if m<39: ch|=put(R+[frozenset([0])],n)
    json.dump({'%d,%d'%k:[sorted(r) for r in v] for k,v in sorted(best.items())},open(os.path.join(HERE,'lb.json'),'w'))
if __name__=='__main__': main()
