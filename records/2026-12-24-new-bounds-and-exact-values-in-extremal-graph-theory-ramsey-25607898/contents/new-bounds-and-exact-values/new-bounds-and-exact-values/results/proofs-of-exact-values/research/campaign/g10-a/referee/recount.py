#!/usr/bin/env python3
"""Referee: independent recomputation (no import of the thread's code) of bounds, profiles, types, distributions."""
import csv,sys,os,re
from collections import defaultdict,Counter
from itertools import product
H=os.path.dirname(os.path.abspath(__file__)); G=os.path.join(H,".."); L=os.path.join(G,"..","..","results","bipartite-girth10-rect")
def ledger():
    d={}
    for f in ("certified_upper.csv","certify/aux_certified.csv"):
        for r in csv.DictReader(open(os.path.join(L,f))):
            assert r["cake_lpr_verdict"]=="s VERIFIED UNSAT"
            k=(int(r["m"]),int(r["n"])); assert k not in d; d[k]=(int(r["ex"]),f)
    return d
LED=ledger()
class UB:
    def __init__(s,extra): s.extra=extra; s.used={}
    def __call__(s,a,b):
        k=(min(a,b),max(a,b)); x=LED.get(k)
        if x is None and k in s.extra: x=(s.extra[k],"own")
        if x is None:
            c=[]
            # delete a min degree vertex on the side of size z, leaving cell q
            for q,z in (((k[0],k[1]-1),k[1]),((k[0]-1,k[1]),k[0])):
                q=(min(q),max(q))
                if q in LED: c.append(max(e for e in range(0,k[0]*k[1]+1) if e-e//z<=LED[q][0]))
            if not c: return None
            x=(min(c),"derived")
        s.used[k]=x; return x[0]
def parts(n,mx):
    if n==0: yield (); return
    for k in range(min(n,mx),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def analyse(m,n,E,extra,lemma2=True,lemma4=True):
    U=UB(extra); assert U(m,n-1)==E-2
    res={}
    for q in parts(E-2*n,E-2*n):
        prof=tuple(x+2 for x in q); cnt=Counter(prof); sizes=sorted(cnt,reverse=True); alls=[2]+sizes
        ncol=[n-len(prof)]+[cnt[d] for d in sizes]
        T={}
        for t in product(*[range(c+1) for c in ncol]):
            p=sum(c*(d-1) for c,d in zip(t,alls)); sq=sum(c*(d-1)**2 for c,d in zip(t,alls))
            if p>=m: continue
            cs=sorted(d for c,d in zip(t,alls) for _ in range(c)); D=len(cs)
            good=True
            if lemma2:
                for k in range(D+1):
                    u=U(m-1,n-k)
                    if u is not None and E-(D+sum(cs[:k])-k)>u: good=False
            if good: T[t]=(p,1+p+p*p-sq)
        while lemma4:
            bad=[]
            for t,(p,w) in T.items():
                s=1+p
                for i,d in enumerate(alls):
                    if t[i]: s+=t[i]*(d-1)*(min(T[u][0] for u in T if u[i])-(d-1))
                if s>m: bad.append(t)
            if not bad: break
            for t in bad: del T[t]
        tgt=tuple(d*c for d,c in zip(alls,ncol))
        # forward DP: F[i][(rows,tally)] = min weight using types < i ; then enumerate backwards
        TL=sorted(T); F=[{(0,(0,)*len(alls)):0}]
        for t in TL:
            new={}
            for (r,ta),w in F[-1].items():
                k=0
                while r+k<=m:
                    nt=tuple(a+k*b for a,b in zip(ta,t))
                    if any(a>b for a,b in zip(nt,tgt)): break
                    z=w+k*T[t][1]
                    if z<=m*m and new.get((r+k,nt),10**9)>z: new[r+k,nt]=z
                    k+=1
            F.append(new)
        out=[]
        def back(i,r,ta,bud,cur):
            if F[i].get((r,ta),10**9)>bud: return
            if i==0: out.append(frozenset(cur)); return
            t=TL[i-1]; k=0
            while k<=r and all(a-k*b>=0 for a,b in zip(ta,t)) and k*T[t][1]<=bud:
                back(i-1,r-k,tuple(a-k*b for a,b in zip(ta,t)),bud-k*T[t][1],cur+([(t,k)] if k else [])); k+=1
        back(len(TL),m,tgt,m*m,[])
        assert len(set(out))==len(out); res[prof]=(TL,set(out))
    return res,U
def readcubes(m,n):
    c={};kinds=Counter();profs=[]
    for r in csv.DictReader(open(os.path.join(G,"cubes_%d_%d.csv"%(m,n)))):
        kinds[r["kind"]]+=1; assert r["verdict"]=="s VERIFIED UNSAT"
        if r["profile"]!="*": p=tuple(map(int,r["profile"].split("/")))
        if r["kind"]=="dist-cover": profs.append(p); assert r["dist"]=="*"
        if r["kind"]=="cube":
            d=[(tuple(map(int,x.split("x")[0].split("."))),int(x.split("x")[1])) for x in r["dist"].split(";")]
            assert len(set(t for t,_ in d))==len(d)
            key=(p,frozenset(d)); assert key not in c; c[key]=r
    return c,kinds,profs
if __name__=="__main__":
    alld={}
    for r in csv.DictReader(open(os.path.join(G,"deps.csv"))):
        a,b=map(int,re.match(r"ex\((\d+);(\d+)\)",r["bound"]).groups()); alld[int(r["m"]),int(r["n"]),a,b]=(int(r["value"]),r["source"],int(r["E"]))
    for m,n,E,extra in ((18,23,54,{}),(19,24,57,{(18,23):53})):
        res,U=analyse(m,n,E,extra)
        mine={(p,d) for p,(T,D) in res.items() for d in D}
        c,k,profs=readcubes(m,n)
        print(m,n,"profiles",len(res),"cubes mine",len(mine),"theirs",len(c),"EQUAL" if mine==set(c) else "DIFFER","kinds",dict(k),"profile lists equal",sorted(profs)==sorted(res))
        print("  types per profile:",{"/".join(map(str,p)):(len(T),len(D)) for p,(T,D) in res.items()})
        dep={(a,b):v for (x,y,a,b),v in alld.items() if (x,y)==(m,n)}
        print("  deps",len(dep),"used by mine",len(U.used),"keys equal",set(dep)==set(U.used))
        for q in sorted(dep):
            v=U.used.get(q); src=LED.get(q)
            print("   ex(%d;%d)<=%d"%(*q,dep[q][0]),dep[q][1],"| mine",v,"| ledger",src,"OK" if v and v[0]==dep[q][0] and dep[q][2]==E else "BAD")
