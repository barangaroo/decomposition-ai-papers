#!/usr/bin/env python3
"""Referee 2, check 4.  Known graphs as unit clauses in the coarse CNF (penc) and the fine CNF (henc).
 off   penc, symmetry off, any order inside equal p        on    penc, symmetry on, after relabelling
 fine  henc, symmetry on, after relabelling (equal type)
Relabelling: swap adjacent rows of equal p (type) / adjacent big columns of equal size while the vector (B row by row, g row by row)
strictly grows.  At such a local maximum all adjacent-swap constraints of Lemma 5 must hold, so the CNF must accept it.
Allowed types: with the real deletion bounds (certified, else table) when colmin>=2, at E = the graph's own edge count.
usage: witness.py MODULEDIR WORK [certs|quick|rand] [N]   prints one line per graph, last line = failures"""
import sys,os,glob,re,random,itertools
from collections import Counter
mod=sys.argv[1]; W=sys.argv[2]; mode=sys.argv[3]; sys.path.insert(0,mod)
import rowtypes as R,penc,henc,pcubes
H=os.path.dirname(os.path.abspath(__file__)); CERTS=os.path.join(H,"../../../results/bipartite-girth10-rect/certs")
from pysat.solvers import Solver
def g6(path):
    s=open(path,"rb").read().strip().splitlines()[0]
    if s.startswith(b">>graph6<<"): s=s[10:]
    d=[c-63 for c in s]; n=d[0]; assert n<63; bits=[(x>>(5-i))&1 for x in d[1:] for i in range(6)]; k=0; E=[]
    for j in range(1,n):
        for i in range(j):
            if bits[k]: E.append((i,j))
            k+=1
    return n,E
def sides(n,E,m):
    """all row sets of size m (one per choice of sides of the components); first one with every column of degree >=2"""
    adj=[[] for _ in range(n)]
    for a,b in E: adj[a].append(b); adj[b].append(a)
    col=[None]*n; comps=[]
    for s in range(n):
        if col[s] is None:
            col[s]=0; q=[s]
            for u in q:
                for w in adj[u]:
                    if col[w] is None: col[w]=1-col[u]; q.append(w)
                    assert col[w]!=col[u]
            comps.append(q)
    for ch in itertools.product((0,1),repeat=len(comps)):
        S=[v for q,k in zip(comps,ch) for v in q if col[v]==k]
        if len(S)==m and all(len(adj[v])>=2 for v in range(n) if v not in set(S)): return S,adj
    return None,adj
def relabel(m,rows,cols,key,ckey):
    """rows: order of row names, cols: list of big columns (sets of names); g: set of pairs"""
    big,g=cols
    def vec(r,c): return [x in b for x in r for b in c]+[frozenset((x,y)) in g for x in r for y in r]
    r=list(rows); c=list(big); v=vec(r,c); moved=True
    while moved:
        moved=False
        for i in range(m-1):
            if key[r[i]]==key[r[i+1]]:
                s=r[:]; s[i],s[i+1]=s[i+1],s[i]; w=vec(s,c)
                if w>v: r,v,moved=s,w,True
        for i in range(len(c)-1):
            if len(c[i])==len(c[i+1]):
                s=c[:]; s[i],s[i+1]=s[i+1],s[i]; w=vec(r,s)
                if w>v: c,v,moved=s,w,True
    return r,c
def accept(enc,B,g,r,c,G):
    if any(len(q)==0 for q in enc.cl): return False
    u=[]
    for a in range(len(r)):
        for i in range(len(c)): u.append(B[a][i] if r[a] in c[i] else -B[a][i])
        for b in range(a): u.append(g[a,b] if frozenset((r[a],r[b])) in G else -g[a,b])
    with Solver("cd15",bootstrap_with=enc.cl) as s:
        for l in u: s.add_clause([l])
        return s.solve()
def test(m,n,rowset,columns,real):
    """columns: list of sets of row names"""
    e=sum(map(len,columns)); big=sorted((c for c in columns if len(c)>2),key=lambda c:-len(c)); G={frozenset(c) for c in columns if len(c)==2}
    prof=tuple(map(len,big)); sz=sorted(set(prof))[::-1]
    p={r:sum(len(c)-1 for c in columns if r in c) for r in rowset}; sq={r:sum((len(c)-1)**2 for c in columns if r in c) for r in rowset}
    ty={r:(sum(r in c for c in G),)+tuple(sum(r in c for c in big if len(c)==d) for d in sz) for r in rowset}
    slack=min(m-(1+sum(1+p[u] for u in rowset if u!=r and any(r in c and u in c for c in columns))-sq[r]) for r in rowset); assert slack>=0
    so=R.star_ok
    if not real: R.star_ok=lambda *x:True
    try: S,T,L=pcubes.pdists(m,n,e,prof)
    finally: R.star_ok=so
    tl={t[0] for t in T}; q=dict(Counter(p.values())); res={"listed":q in L,"types":set(ty.values())<=tl}
    rows=sorted(rowset,key=lambda r:p[r])
    E,B,g=penc.build(m,n,prof,q,S,T,sym=False); res["off"]=accept(E,B,g,rows,big,G)
    r,c=relabel(m,rows,(big,G),p,None); E,B,g=penc.build(m,n,prof,q,S,T); res["on"]=accept(E,B,g,r,c,G)
    order={t[0]:i for i,t in enumerate(T)}; rows=sorted(rowset,key=lambda r:order.get(ty[r],99)); r,c=relabel(m,rows,(big,G),ty,None)
    dist=[(t,k) for t,k in sorted(Counter(ty.values()).items(),key=lambda x:order.get(x[0],99))]
    E,B,g=henc.build(m,n,prof,dist); res["fine"]=accept(E,B,g,r,c,G)
    return slack,prof,res
def randgraph(rng,m,maxd,tries=400):
    cols=[]; N=[set([i]) for i in range(m)]      # N: rows within distance 2
    def okcol(c):
        # new column c keeps girth>=10 iff rows of c are pairwise at row-distance >4 (more than 4 steps)
        for a,b in itertools.combinations(c,2):
            if b in N[a] or N[a]&N[b]: return False
            # distance 6: a - x - y - b gives an 8-cycle with c
            if any(N[x]&N[b] for x in N[a]): return False
        return True
    for _ in range(tries):
        c=set(rng.sample(range(m),rng.choice([2,2,2,3,3,4,5,6][:maxd+2])))
        if okcol(c):
            cols.append(c)
            for a in c: N[a]|=c
    return cols
if __name__=="__main__":
    fails=[]; cnt=Counter(); tight=0
    def rep(name,m,n,o):
        global tight
        sl,prof,res=o; tight+=sl==0
        for k,v in res.items(): cnt[k,v]+=1
        if not all(res.values()): fails.append((name,[k for k,v in res.items() if not v]))
        print(name,"slack",sl,prof,res,flush=True)
    if mode in("certs","quick"):
        R.assume_table(); todo=[]
        for f in glob.glob(CERTS+"/*.g6"):
            m,n,e=map(int,re.search(r"m(\d+)_n(\d+)_e(\d+)",f).groups()); N,Ed=g6(f); assert N==m+n and len(Ed)==e
            for a,b in ((m,n),(n,m)) if mode=="certs" else ((m,n),):
                if a>26 or (a==n and m==n and (a,b)!=(m,n)): continue
                S,adj=sides(N,Ed,a)
                if S is None: continue
                C=[set(adj[v]) for v in range(N) if v not in set(S)]
                p={r:sum(len(c)-1 for c in C if r in c) for r in S}
                sl=[a-(1+sum(1+p[u]-(len(c)-1) for c in C if r in c for u in c if u!=r)+p[r]) for r in S]
                todo.append((a>b,min(sl),-max(len(c) for c in C),-a,b,e,S,C,os.path.basename(f)))
        todo.sort(key=lambda t:t[:5])
        if mode=="quick": todo=[t for t in todo if t[2]<-3][:5]+[t for t in todo if t[2]>=-3][:9]
        for t in todo:
            m,n=-t[3],t[4]; u=R.ub(m,n-1); real=u is not None and t[5]-u>=2
            rep(t[8]+(" T" if t[0] else "")+(" real" if real else ""),m,n,test(m,n,t[6],t[7],real))
    if mode in("rand","quick"):
        rng=random.Random(5); N=int(sys.argv[4]) if len(sys.argv)>4 else 20
        for i in range(N):
            m=rng.randint(9,17); C=randgraph(rng,m,rng.randint(2,6)); n=len(C)
            rep("rand%d m%d n%d"%(i,m,n),m,n,test(m,n,list(range(m)),C,False))
    print("COUNTS",dict(cnt),"rows-tight graphs",tight); print("FAILURES",len(fails),fails[:12])
