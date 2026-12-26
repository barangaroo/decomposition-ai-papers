#!/usr/bin/env python3
"""Referee's second refutation.  Imports nothing from the package under review.

Variables: true incidences x[r][j] of the size-3 columns, plus e[a,b] = "{a,b} is a size-2 column".
Root = a COLUMN R of the largest size s (the size-4 column if there is one, else a size-3 column),
rows 0..s-1, sorted by (w,t) non-increasing; w = number of rows at distance 2, t = number of other
size-3 columns on it.  Rows s.. : children of row 0, of row 1, ... (disjoint: a row on two of them
would share a triangle with R), in each block the t pairs lying on a size-3 column first.  Remaining
rows sorted by their (unique) neighbour in the block of row 0, those without one last.  Remaining
size-3 columns in decreasing lex order.  One CNF per (w-tuple, t-tuple).
Own counters (sequential, weighted); no pysat.card.

usage: ref_solve.py m t2 t3 big [--all] [--limit=S] [--lrat]   stops at first SAT unless --all
"""
import itertools, os, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
CAD="/home/user/decomposition.ai/research/f42-work/bin/cadical"
CAKE="/home/user/decomposition.ai/research/f42-work/bin/cake_lpr"

class F:
    def __init__(s): s.n=0; s.c=[]
    def v(s): s.n+=1; return s.n
    def a(s,*l): s.c.append(l)
    def geq(s,items,cap):
        """items=[(lit,weight)]; returns R with R[k] <-> weighted sum >= k, k=0..cap (R[0]=True)."""
        cur=[True]+[False]*cap
        for x,w in items:
            new=[True]
            for k in range(1,cap+1):
                p=cur[k]; q=cur[max(0,k-w)]           # new <-> p | (x & q)
                if p is False and q is False: new.append(False); continue
                y=s.v(); new.append(y)
                if p is not False: s.a(-p,y)
                if q is not False: s.a(*([-x,y] if q is True else [-x,-q,y]))
                pl=[] if p is False else [p]
                if q is False: s.a(-y,*pl)
                else:
                    s.a(-y,x,*pl)
                    if q is not True: s.a(-y,q,*pl)
            cur=new
        return cur
    def lit(s,l,val):                                  # force counter entry
        if l is True or l is False:
            if l!=val: s.a()
        else: s.a(l if val else -l)
    def exactly(s,lits,k):
        R=s.geq([(l,1) for l in lits],k+1); s.lit(R[k],True); s.lit(R[k+1],False)

def par(m,t2,t3,big):
    sizes=[2]*t2+[3]*t3+([big] if big else [])
    W=sum(k*(k-1) for k in sizes); Q=sum(k*(k-1)**2 for k in sizes)
    q=W//m
    # sum_a (w-q)(w-q-1) + sum_a u_a, evaluated from sum w^2 + sum u = m^2-m-W+Q
    return W,q,(m*m-m-W+Q)-(2*q+1)*W+q*(q+1)*m

def cases(m,t2,t3,big):
    W,q,sl=par(m,t2,t3,big); s=big or 3; rest=t3-(0 if big else 1)
    C=lambda w:(w-q)*(w-q-1)
    ok=[w for w in range(s-1,m) if C(w)<=sl]
    for ws in itertools.product(ok,repeat=s):
        if any(a<b for a,b in zip(ws,ws[1:])) or sum(map(C,ws))>sl or s+sum(w-s+1 for w in ws)>m: continue
        for ts in itertools.product(*[range((w-s+1)//2+1) for w in ws]):
            if sum(ts)>rest: continue
            if any(ws[i]==ws[i+1] and ts[i]<ts[i+1] for i in range(s-1)): continue
            yield ws,ts

def build(m,t2,t3,big,ws,ts):
    f=F(); W,q,sl=par(m,t2,t3,big); s=big or 3
    rows=range(m); pairs=list(itertools.combinations(rows,2))
    P=lambda d,a,b:d[(a,b) if a<b else (b,a)]
    e={p:f.v() for p in pairs}
    fixed=[tuple(range(s))]; blocks=[]; at=s
    for i in range(s):
        k=ws[i]-s+1; bl=list(range(at,at+k)); at+=k; blocks.append(bl)
        for z in range(ts[i]): fixed.append((i,bl[2*z],bl[2*z+1]))
    free=t3-(len(fixed)-(1 if big else 0))
    x=[]
    for c in fixed:
        X=[f.v() for _ in rows]; x.append(X)
        for r in rows: f.a(X[r] if r in c else -X[r])
    for _ in range(free):
        X=[f.v() for _ in rows]; x.append(X); f.exactly(X,3)
        for r in range(s): f.a(-X[r])                  # all size-3 columns on rows of R are fixed
    # lex order of the free columns
    for A,B in zip(x[len(fixed):],x[len(fixed)+1:]):
        eq=None
        for r in rows:                                 # eq -> A[r]>=B[r]; still equal so far
            pre=[] if eq is None else [-eq]
            f.a(*pre,A[r],-B[r]); n=f.v()
            f.a(*pre,n,A[r],B[r]); f.a(*pre,n,-A[r],-B[r]); eq=n
    # p[a,b] <-> on a common column; at most one common column (no C4)
    z={}; p={}
    for a,b in pairs:
        src=[e[a,b]]
        for j,X in enumerate(x):
            y=z[a,b,j]=f.v(); src.append(y)
            f.a(-y,X[a]); f.a(-y,X[b]); f.a(y,-X[a],-X[b])
        for u,v in itertools.combinations(src,2): f.a(-u,-v)
        y=p[a,b]=f.v(); f.a(-y,*src)
        for u in src: f.a(-u,y)
    h={}
    for a,b in pairs:
        for c in rows:
            if c in (a,b): continue
            y=h[a,b,c]=f.v(); u,v=P(p,a,c),P(p,b,c)
            f.a(-y,u); f.a(-y,v); f.a(y,-u,-v)
            f.a(-e[a,b],-y)                            # no C6 through a size-2 column
            for j,X in enumerate(x): f.a(-z[a,b,j],-y,X[c])   # no C6 through column j
    for a,b in pairs:                                  # no C8
        for c,d in itertools.combinations([r for r in rows if r not in (a,b)],2):
            if big and max(a,b,c,d)<s: continue
            f.a(-h[a,b,c],-h[a,b,d])
    f.exactly([e[p_] for p_ in pairs],t2)
    items=[]
    for a in rows:
        nb=[P(p,a,b) for b in rows if b!=a]
        R=f.geq([(l,1) for l in nb],m-1)
        if a<s:
            f.lit(R[ws[a]],True)
            if ws[a]+1<=m-1: f.lit(R[ws[a]+1],False)
        cost=lambda w:(w-q)*(w-q-1)//2
        for w in range(m):                             # is_w -> pays cost(w); one selector per value
            if cost(w)==0: continue
            y=f.v(); hi=[] if w+1>m-1 else [R[w+1]]
            lo=[] if w==0 else [-R[w]]
            f.a(y,*lo,*hi)                             # w_a = w  ->  y
            if cost(w)>sl//2: f.a(-y)
            else: items.append((y,cost(w)))
    for a,b in pairs:
        y=f.v(); f.a(y,p[a,b],*[h[a,b,c] for c in rows if c not in (a,b)]); items.append((y,1))
    if sl<0: f.a()
    elif sl//2==0:
        for y,_ in items: f.a(-y)
    else: f.lit(f.geq(items,sl//2+1)[sl//2+1],False)
    # layers
    for i in range(s):
        for r in range(s,m): f.a(P(p,i,r) if r in blocks[i] else -P(p,i,r))
        prs={(blocks[i][2*k],blocks[i][2*k+1]) for k in range(ts[i])}
        for a,b in itertools.combinations(blocks[i],2): f.a(p[a,b] if (a,b) in prs else -p[a,b])
    B=blocks[0]
    for r in range(at,m-1):
        for k,b in enumerate(B):
            f.a(-p[b,r+1],*[p[c,r] for c in B[:k+1]])  # parent of r exists and is <= parent of r+1
    return f,e,x

def girth_ok(m,cols):
    adj={('r',i):set() for i in range(m)}
    for j,c in enumerate(cols):
        adj['c',j]={('r',r) for r in c}
        for r in c: adj['r',r].add(('c',j))
    def short(path,left):                              # simple path search for a cycle of length <=8
        for w in adj[path[-1]]:
            if len(path)>2 and w==path[0]: return True
            if left and w not in path and short(path+[w],left-1): return True
        return False
    return not any(short([v],7) for v in adj)

def run(m,t2,t3,big,ws,ts,limit,lrat,tmp):
    f,e,x=build(m,t2,t3,big,ws,ts); fn=os.path.join(tmp,"_".join(map(str,(m,t2,t3,big)+ws+ts)))
    with open(fn+".cnf","w") as o:
        o.write(f"p cnf {f.n} {len(f.c)}\n"); o.writelines(" ".join(map(str,c))+" 0\n" for c in f.c)
    t=time.time()
    r=subprocess.run([CAD,"-q","-t",str(limit)]+(["--lrat","--binary=false",fn+".cnf",fn+".lrat"] if lrat else [fn+".cnf"]),capture_output=True,text=True)
    dt=time.time()-t; res={10:"SAT",20:"UNSAT"}.get(r.returncode,"UNKNOWN")
    if res=="SAT":
        pos={int(k) for l in r.stdout.split("\n") if l[:1]=="v" for k in l[1:].split() if int(k)>0}
        cols=[p for p in e if e[p] in pos]+[tuple(i for i in range(m) if X[i] in pos) for X in x]
        good=sorted(map(len,cols))==sorted([2]*t2+[3]*t3+([big] if big else [])) and girth_ok(m,cols)
        res+=" graph n=%d E=%d girth>=10:%s"%(len(cols),sum(map(len,cols)),good); assert good,cols
    if lrat and res=="UNSAT":
        k=subprocess.run([CAKE,fn+".cnf",fn+".lrat"],capture_output=True,text=True,env=dict(os.environ,CML_HEAP_SIZE="2500",CML_STACK_SIZE="500"))
        res+=" cake:"+k.stdout.strip()
        os.remove(fn+".lrat")
    os.remove(fn+".cnf"); return ws,ts,res,dt

def solve(m,t2,t3,big,limit=1000,lrat=False,every=False,log=print,workers=3):
    cs=list(cases(m,t2,t3,big)); W,q,sl=par(m,t2,t3,big); cnt={}
    log("profile m=%d n=%d E=%d (2:%d 3:%d big:%d) W=%d q=%d slack=%d cases=%d"%(m,t2+t3+(big>0),2*t2+3*t3+big,t2,t3,big,W,q,sl,len(cs)))
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as tmp, ThreadPoolExecutor(workers) as ex:
        stop=[]
        go=lambda c:None if stop else run(m,t2,t3,big,*c,limit,lrat,tmp)
        for r in ex.map(go,cs):
            if r is None: continue
            k=r[2].split(" graph")[0]; cnt[k]=cnt.get(k,0)+1; log("  w=%s t=%s %s %.1fs"%r)
            if k=="SAT" and not every: stop.append(1)
    log("RESULT",(m,t2,t3,big),cnt); return cnt
if __name__=="__main__":
    a=[int(z) for z in sys.argv[1:] if z[0]!="-"]; o=[z for z in sys.argv[1:] if z[0]=="-"]
    lim=int(next((z[8:] for z in o if z.startswith("--limit=")),1000))
    def log(*z): print(*z,flush=True)
    solve(*a,limit=lim,lrat="--lrat" in o,every="--all" in o,log=log)
