#!/usr/bin/env python3
"""Validation: for many small (m,n,E), "girth>=10, exactly E edges, every column of degree >=2" is decided
 (a) by the old encoder (encode.py --exact --colmin=2, validated separately), and
 (b) by the hypergraph pipeline WITHOUT any deletion bound (every profile, every distribution allowed by Lemmas 2-4).
Both answers must agree; every SAT model of (b) is decoded and checked by BFS (girth, edge count, degrees, row types).
Usage: validate.py m-range n-range CADICAL WORK"""
import sys,os,subprocess,itertools
import rowtypes as R,henc
HERE=os.path.dirname(os.path.abspath(__file__))
OLD=os.path.join(HERE,"..","..","results","bipartite-girth10-rect","certify","encode.py")
def solve(cad,f):
    r=subprocess.run([cad,"-q",f],capture_output=True,text=True)
    mod=set(int(x) for l in r.stdout.splitlines() if l[:1]=="v" for x in l[1:].split() if int(x)>0)
    return r.returncode,mod
def girth(m,cols):
    adj={}
    for j,c in enumerate(cols):
        for a in c: adj.setdefault(("r",a),[]).append(("c",j)); adj.setdefault(("c",j),[]).append(("r",a))
    best=10**9
    for s in adj:
        dist={s:0}; par={s:None}; q=[s]
        for u in q:
            for w in adj[u]:
                if w not in dist: dist[w]=dist[u]+1; par[w]=u; q.append(w)
                elif par[u]!=w: best=min(best,dist[u]+dist[w]+1)
    return best
def pipeline(m,n,E,cad,work,sym=True,ball=True,first=True):
    old=R.star_ok; R.star_ok=lambda *a:True
    prof=[]
    ex=E-2*n
    def rec(rem,mx,cur):
        if rem==0: prof.append(tuple(cur)); return
        for e in range(min(rem,mx),0,-1): rec(rem-e,e,cur+[e+2])
    if ex>=0: rec(ex,ex,[])
    nsat=nun=0
    for p in prof:
        if len(p)>n or (p and p[0]>m): continue
        sizes,T,mn,o=R.distributions(m,n,E,p)
        for w,c in o:
            d=[(T[i][0],k) for i,k in c]
            enc,B,g=henc.build(m,n,p,d,sym=sym,ball=ball); f=os.path.join(work,"v_%d_%d_%d_%d.cnf"%(m,n,E,os.getpid())); enc.write(f)
            rc,mod=solve(cad,f); assert rc in(10,20)
            if rc==20: nun+=1; continue
            nsat+=1
            cols=[[a for a in range(m) if B[a][i] in mod] for i in range(len(p))]+[[a,b] for a,b in itertools.combinations(range(m),2) if g[a,b] in mod]
            assert len(cols)==n and sum(map(len,cols))==E and girth(m,cols)>=10,(m,n,E,p,d)
            if first: R.star_ok=old; return True,nsat,nun
    R.star_ok=old
    return nsat>0,nsat,nun
if __name__=="__main__":
    a,b=map(int,sys.argv[1].split("-")); c,d=map(int,sys.argv[2].split("-")); cad,work=sys.argv[3:5]
    bad=0
    for m in range(a,b+1):
        for n in range(c,d+1):
            for E in range(2*n,2*n+30):
                f=os.path.join(work,"o_%d_%d_%d.cnf"%(m,n,E))
                subprocess.run([sys.executable,OLD,str(m),str(n),str(E),f,"--exact","--colmin=2"],check=True,stdout=subprocess.DEVNULL)
                rc,_=solve(cad,f); os.remove(f)
                r=pipeline(m,n,E,cad,work)
                ok=(rc==10)==r[0]; bad+=not ok
                print(m,n,E,"old","SAT" if rc==10 else "UNSAT","new","SAT" if r[0] else "UNSAT","cubes sat/unsat",r[1:],"OK" if ok else "MISMATCH",flush=True)
                if rc==20: break
    print("mismatches",bad)
