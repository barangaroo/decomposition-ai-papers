#!/usr/bin/env python3
"""Enumerate column-size profiles and row-type distributions (see README, Lemmas 1-4)."""
import csv, os, sys, itertools
HERE="/home/user/decomposition.ai/research/campaign/g10-a"
B10=os.path.join(HERE,"..","..","results","bipartite-girth10-rect")

def certified():
    """{(m,n):ex}, m<=n: only cake_lpr-verified rows (base ledgers + our own certified.csv)."""
    v={}
    for p in (os.path.join(B10,"certified_upper.csv"),os.path.join(B10,"certify","aux_certified.csv"),os.path.join(HERE,"certified.csv")):
        if os.path.exists(p):
            for r in csv.DictReader(open(p)):
                if r.get("verdict",r.get("cake_lpr_verdict","")).startswith("s VERIFIED UNSAT"):
                    v[int(r["m"]),int(r["n"])]=int(r["ex"])
    return v
CERT=certified()
# Conditional runs only: values assumed from exact_table.csv, never treated as proved.  Empty unless assume_table() is called.
ASSUMED={}
def assume_table():
    for r in csv.DictReader(open(os.path.join(B10,"exact_table.csv"))):
        k=(int(r["m"]),int(r["n"]))
        if k not in CERT: ASSUMED[k]=int(r["ex"])
def known(q):
    """(value, tag) or None"""
    if q in CERT: return CERT[q],""
    if q in ASSUMED: return ASSUMED[q],"ASSUMED "
    return None
USED={}
def ub(a,b):
    """proved upper bound on ex(a,b): certified, or one min-degree deletion step; None if neither"""
    k=(min(a,b),max(a,b))
    kn=known(k)
    if kn and not kn[1]:
        USED[k]=(kn[0],"certified"); return kn[0]
    best=None; opts=[]
    if kn: opts.append((kn[0],1,"ASSUMED table value"))
    for (c,d,s) in ((k[0],k[1]-1,k[1]),(k[0]-1,k[1],k[0])):
        q=(min(c,d),max(c,d)); kq=known(q)
        if kq:
            e=kq[0]
            while (e+1)-(e+1)//s<=kq[0]: e+=1
            opts.append((e,1 if kq[1] else 0,kq[1]+"mindeg-deletion:ex(%d;%d)<=%d"%(q[0],q[1],kq[0])))
    if opts:
        o=min(opts,key=lambda t:t[:2]); best=(o[0],o[2])     # smallest bound; unconditional one on ties
    if best is None: return None
    USED[k]=best
    return best[0]

def star_ok(m,n,E,cols):
    """row whose columns have degrees cols (deg = len): star deletion bound for every sub-star"""
    deg=len(cols); cs=sorted(cols)
    for t in range(0,deg+1):
        u=ub(m-1,n-t)
        if u is not None and deg+sum(cs[:t]) < E+t-u: return False
    return True

def profiles(m,n,E):
    """multisets of big column sizes (>=3), all other columns of size exactly 2; needs colmin>=2"""
    u=ub(m,n-1); assert u is not None and E-u>=2,(E,u)
    ex=E-2*n
    out=[]
    def rec(rem,mx,cur):
        if rem==0: out.append(tuple(cur)); return
        for e in range(min(rem,mx),0,-1): rec(rem-e,e,cur+[e+2])
    rec(ex,ex,[])
    return [p for p in out if len(p)<=n]

def row_types(m,n,E,prof):
    """types (s, (b_d for d in sizes)) with weight w, w = 1+p+p^2-sum(|j|-1)^2"""
    sizes=sorted(set(prof),reverse=True)
    n2=n-len(prof)
    res=[]
    for bs in itertools.product(*[range(0,prof.count(d)+1) for d in sizes]):
        for s in range(0,n2+1):
            p=s+sum(b*(d-1) for b,d in zip(bs,sizes))
            sq=s+sum(b*(d-1)**2 for b,d in zip(bs,sizes))
            if p>m-1 : break
            cols=[2]*s+[d for b,d in zip(bs,sizes) for _ in range(b)]
            if not star_ok(m,n,E,cols): continue
            res.append(((s,)+bs,1+p+p*p-sq,p,sq))
    res.sort(key=lambda t:(-t[2],t[0])); res=res[:-1]
    return sizes,res

def local_prune(m,sizes,T):
    """Lemma 4: a row v of type t has 1+p(v)+sum_{j in v}(|j|-1)(pmin(|j|)-(|j|-1)) <= m, where pmin(d)
    is the least p over still-allowed types lying on a column of size d.  Iterate to a fixpoint."""
    ds=[2]+sizes
    while True:
        pm=[min([q[2] for q in T if q[0][i]],default=10**6) for i in range(len(ds))]
        K=[q for q in T if 1+q[2]+sum(c*(d-1)*(pm[i]-(d-1)) for i,(c,d) in enumerate(zip(q[0],ds)))<=m]
        if len(K)==len(T): return T
        T=K

def distributions(m,n,E,prof,limit=None):
    sizes,T=row_types(m,n,E,prof)
    T=local_prune(m,sizes,T)
    target=[2*(n-len(prof))]+[d*prof.count(d) for d in sizes]
    cap=m*m; out=[]
    q=len(target)
    # order types; DFS with convexity-free simple bound: Lagrangian via LP dual search is overkill, use DP bound
    from functools import lru_cache
    sys.setrecursionlimit(10000)
    N=len(T)
    @lru_cache(None)
    def best(i,rows,tg):
        """min weight to finish"""
        if rows==0: return 0 if not any(tg) else 10**9
        if i==N: return 10**9
        b=best(i+1,rows,tg)
        t=T[i][0]
        nt=tuple(a-c for a,c in zip(tg,t))
        if min(nt)>=0: b=min(b,T[i][1]+best(i,rows-1,nt))
        return b
    def rec(i,rows,tg,w,cur):
        if w+best(i,rows,tg)>cap: return
        if rows==0: out.append((w,tuple(cur))); return
        t=T[i][0]
        c=0
        while True:
            rec2=tuple(a-c*x for a,x in zip(tg,t))
            if c>rows or min(rec2)<0: break
            rec(i+1,rows-c,rec2,w+c*T[i][1],cur+([(i,c)] if c else []))
            c+=1
    mn=best(0,m,tuple(target))
    if mn<=cap: rec(0,m,tuple(target),0,[])
    return sizes,T,mn,out

def count(m,n,E,prof):
    """(number of allowed types, number of distributions with total weight <= m^2) by DP, no enumeration"""
    sizes,T=row_types(m,n,E,prof); T=local_prune(m,sizes,T)
    tg=tuple([2*(n-len(prof))]+[d*prof.count(d) for d in sizes])
    if not T: return 0,0
    lo=min(t[1] for t in T); cap=m*m-lo*m
    D={(0,)+tuple(0 for _ in tg)+(0,):1}
    for t,w,p,sq in T:
        N=dict(D)
        frontier=D
        # unbounded use of the type: process states by increasing row count
        lay=[{} for _ in range(m+1)]
        for k,v in D.items(): lay[k[0]][k]=v
        for r in range(m):
            for k,v in lay[r].items():
                nk=(r+1,)+tuple(a+b for a,b in zip(k[1:-1],t))+(k[-1]+w-lo,)
                if nk[-1]<=cap and all(a<=b for a,b in zip(nk[1:-1],tg)): lay[r+1][nk]=lay[r+1].get(nk,0)+v
        D={k:v for l in lay for k,v in l.items()}
        if len(D)>3000000: return len(T),-1
    return len(T),sum(v for k,v in D.items() if k[0]==m and k[1:-1]==tg)

if __name__=="__main__":
    m,n,E=map(int,sys.argv[1:4]); tot=0
    if "--assume" in sys.argv: assume_table()
    if "--count" in sys.argv:
        for p in profiles(m,n,E):
            a,c=count(m,n,E,p)
            if c: print(p,"types",a,"dists",c,flush=True); tot+=c
        print("TOTAL",m,n,E,tot); sys.exit()
    for p in profiles(m,n,E):
        sizes,T,mn,o=distributions(m,n,E,p)
        tot+=len(o)
        print(p,"types",len(T),"minweight",mn,"cap",m*m,"dists",len(o),flush=True)
        if o: print("   types (s,b..):",[q[0] for q in T])
    print("total",tot); 
    for k in sorted(USED): print(k,USED[k])
