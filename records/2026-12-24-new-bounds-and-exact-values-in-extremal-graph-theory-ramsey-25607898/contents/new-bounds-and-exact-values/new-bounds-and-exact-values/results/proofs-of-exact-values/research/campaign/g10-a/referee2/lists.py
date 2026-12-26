#!/usr/bin/env python3
"""Referee 2: own recomputation (no import of the thread's code) of bounds, profiles, types, p-distributions and type distributions.
usage: lists.py m n E [--fine]  compares with ../runs_m_n.csv and ../assumes_m_n.csv"""
import csv,sys,os,re
from itertools import product,combinations_with_replacement
from collections import Counter,defaultdict
H=os.path.dirname(os.path.abspath(__file__)); G=os.path.join(H,".."); B=os.path.join(H,"../../../results/bipartite-girth10-rect")
if os.environ.get("CHAIN"): DD=os.path.join(H,"../chain23")
else: DD=os.path.join(H,"..")
def ledgers():
    L={}
    for f in (B+"/certified_upper.csv",B+"/certify/aux_certified.csv",G+"/certified.csv"):
        for r in csv.reader(open(f)):
            if "s VERIFIED UNSAT" not in r: continue
            i=0 if r[0].isdigit() else 1
            L[int(r[i]),int(r[i+1])]=int(r[i+2])
    return L
def table(): return {(int(r["m"]),int(r["n"])):int(r["ex"]) for r in csv.DictReader(open(B+"/exact_table.csv"))}
def step(e,s):
    """largest E whose min-degree deletion on a side of s vertices leaves <= e edges"""
    return max(E for E in range(e,2*e+5) if E-E//s<=e)
def readassumes(m,n):
    U={};src={}
    for r in csv.DictReader(open(DD+"/assumes_%d_%d.csv"%(m,n))):
        a,b=map(int,re.match(r"ex\((\d+);(\d+)\)",r["bound"]).groups()); U[a,b]=int(r["value"]); src[a,b]=r["source"]
    return U,src
def parts(t,mx=None):
    mx=t if mx is None else mx
    if t==0: yield (); return
    for a in range(min(t,mx),0,-1):
        for r in parts(t-a,a): yield (a,)+r
def types(m,n,E,prof,U):
    """dict type (s,b...) -> p ; Lemma 2 using only bounds in U, then Lemma 4"""
    sz=sorted(set(prof))[::-1]; ds=[2]+sz; mult=[n-len(prof)]+[prof.count(d) for d in sz]
    def u(a,b): return U.get((min(a,b),max(a,b)))
    A={}
    for t in product(*[range(k+1) for k in mult]):
        p=sum(c*(d-1) for c,d in zip(t,ds))
        if p>m-1: continue
        cs=sorted(d for c,d in zip(t,ds) for _ in range(c)); D=len(cs); ok=True; acc=0
        for k in range(D+1):
            if k: acc+=cs[k-1]
            x=u(m-1,n-k)
            if x is not None and E-(D+acc-k)>x: ok=False;break
        if ok: A[t]=p
    ch=True
    while ch:
        ch=False
        for t in list(A):
            ball=1+A[t]
            for i,d in enumerate(ds):
                if t[i]: ball+=t[i]*(d-1)*(min(A[q] for q in A if q[i])-(d-1))
            if ball>m: del A[t]; ch=True
    return A
def pd(m,n,prof,A):
    """set of p-distributions via DP on (rows, sum p, sum p^2)"""
    cols=[2]*(n-len(prof))+list(prof); W=sum(d*(d-1) for d in cols); Q=sum(d*(d-1)**2 for d in cols)
    ps=sorted(set(A.values())); lim=m*m-m-W+Q; out=set()
    if not ps: return out
    st={(0,0,0):[()]}
    # unpruned forward: number of rows, sum p, sum p^2 ; only cut on obviously impossible totals
    for k,p in enumerate(ps):
        nx=defaultdict(list); rest=ps[k+1:]
        for (r,w,q),L in st.items():
            for c in range(m-r+1):
                R,X,Y=r+c,w+c*p,q+c*p*p; l=m-R
                if X>W or Y>lim: break
                if l and (not rest or X+l*max(rest)<W or X+l*min(rest)>W): continue
                if not l and X!=W: continue
                nx[R,X,Y]+=[t+((p,c),)*(c>0) for t in L]
        st=nx
    for (r,w,q),L in st.items():
        if r==m and w==W and q<=lim: out|=set(L)
    return out
def td(m,n,prof,A,dist):
    """type distributions with the given p-distribution: per p-value multisets, joined by tally vectors"""
    sz=sorted(set(prof))[::-1]; goal=(2*(n-len(prof)),)+tuple(d*prof.count(d) for d in sz)
    st={tuple(0 for _ in goal):[()]}
    for p,c in dist:
        ts=sorted(t for t in A if A[t]==p); nx=defaultdict(list)
        for ms in combinations_with_replacement(ts,c):
            v=tuple(map(sum,zip(*ms))); f=tuple(sorted(Counter(ms).items()))
            for g,L in st.items():
                h=tuple(a+b for a,b in zip(g,v))
                if all(a<=b for a,b in zip(h,goal)): nx[h]+=[x+f for x in L]
        st=nx
    return {tuple(sorted(x)) for x in st.get(goal,[])}
def ledger(m,n):
    return list(csv.DictReader(open(DD+"/runs_%d_%d.csv"%(m,n))))
def pp(s): return tuple(int(x) for x in s.split("/")) if s not in("-","") else ()
def pdp(s): return tuple(tuple(map(int,x.split("x"))) for x in s.split(";"))
def tdp(s): return tuple(sorted((tuple(map(int,x.split("x")[0].split("."))),int(x.split("x")[1])) for x in s.split(";")))
if __name__=="__main__":
    m,n,E=map(int,sys.argv[1:4]); C=ledgers(); T=table()
    if os.environ.get("CHAIN"):
        T={(int(r["m"]),int(r["n"])):int(r["ub"]) for r in csv.DictReader(open(DD+"/inputs.csv"))}
        T.update({(23,29):71,(23,30):73})
    U,src=readassumes(m,n)
    print("== assumes file, line by line"); atoms=set(); bad=0
    for k in sorted(U):
        s=src[k]; v=U[k]
        if s=="certified": ok=C.get(k)==v
        elif s=="ASSUMED table value": ok=k not in C and T[k]==v; atoms.add(k)
        else:
            ass=s.startswith("ASSUMED "); a,b,w=map(int,re.search(r"ex\((\d+);(\d+)\)<=(\d+)",s).groups()); q=(a,b)
            side=k[1] if q==(min(k[0],k[1]-1),max(k[0],k[1]-1)) else k[0]
            assert q in((min(k[0],k[1]-1),max(k[0],k[1]-1)),(min(k[0]-1,k[1]),max(k[0]-1,k[1])))
            ok=step(w,side)==v and ((q not in C and T[q]==w) if ass else C.get(q)==w)
            if ass: atoms.add(q)
        bad+=not ok; print("  ex",k,"<=",v,s,"OK" if ok else "BAD")
    print("bad lines",bad,"; ASSUMED atoms:",{a:T[a] for a in sorted(atoms)})
    uu=U[min(m,n-1),max(m,n-1)]; print("Lemma 1: ex(%d,%d)<=%d, so column size >="%(m,n-1,uu),E-uu)
    P=[tuple(a+2 for a in q) for q in parts(E-2*n)]
    R=ledger(m,n); print("profiles",len(P),"; p-cover lines",sum(r["kind"]=="p-cover" for r in R),"equal:",sorted(P)==sorted(pp(r["profile"]) for r in R if r["kind"]=="p-cover"))
    mine=set(); AT={}
    for q in P:
        AT[q]=types(m,n,E,q,U)
        for d in pd(m,n,q,AT[q]): mine.add((q,d))
    th={(pp(r["profile"]),pdp(r["pdist"])) for r in R if r["kind"]=="coarse"}
    print("nonempty type lists",sum(bool(AT[q]) for q in P),"; p-distributions mine",len(mine),"ledger",len(th),"equal:",mine==th)
    tmo=[(pp(r["profile"]),pdp(r["pdist"])) for r in R if r["kind"]=="coarse" and r["verdict"]!="s VERIFIED UNSAT"]
    for q,d in tmo:
        a=td(m,n,q,AT[q],d); L=[tdp(r["types"]) for r in R if r["kind"]=="cube" and pp(r["profile"])==q and pdp(r["pdist"])==d]
        print("split",q,d,"mine",len(a),"ledger",len(L),"equal:",a==set(L) and len(L)==len(set(L)))
    # does the case list exclude more bounds than the file: rerun with all ledger+atom bounds
    for q in P[-2:]: print(q,"types",{t:p for t,p in AT[q].items()})
