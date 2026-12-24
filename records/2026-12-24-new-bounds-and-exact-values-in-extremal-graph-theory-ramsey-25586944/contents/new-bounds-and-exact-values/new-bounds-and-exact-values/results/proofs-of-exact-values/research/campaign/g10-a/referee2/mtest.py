#!/usr/bin/env python3
"""Referee 2, check 5: run the tests on one module directory.  usage: mtest.py DIR WORK
 SMALL    small cells without deletion bounds: any coarse cube SAT  (and any fine cube SAT)  == old encoder; SAT models decoded, girth checked
 COVER    (22,33,76) with the assumes values: profile cover, last 8 p-covers, both type covers must be UNSAT
 LISTS    p-distributions of (22,33,76) and the two type-distribution counts equal the referee's own lists (18, 1188, 2479)
 WITNESS  witness.py quick"""
import sys,os,itertools,subprocess,json
from collections import Counter
D,W=sys.argv[1:3]; sys.path.insert(0,D)
H=os.path.dirname(os.path.abspath(__file__))
import rowtypes as R,penc,henc,pcubes,certify2 as C
from pysat.solvers import Solver
import networkx as nx
REF=json.load(open(os.path.join(H,"small_ref.json")))
def sat(cl):
    if any(len(c)==0 for c in cl): return None
    with Solver("cd15",bootstrap_with=cl) as s: return set(x for x in s.get_model() if x>0) if s.solve() else None
def bad_model(m,n,E,mod,B,g,K):
    cols=[[x for x in range(m) if B[x][i] in mod] for i in range(K)]+[[x,y] for x,y in itertools.combinations(range(m),2) if g[x,y] in mod]
    G=nx.Graph((("r",r),("c",j)) for j,c in enumerate(cols) for r in c)
    return len(cols)!=n or sum(map(len,cols))!=E or nx.girth(G)<10
def small():
    so=R.star_ok; R.star_ok=lambda *x:True; out=[]
    for m,n,E,want in REF:
        co=fi=bad=False; prof=[]
        def rec(rem,mx,cur):
            if rem==0: prof.append(tuple(cur)); return
            for e in range(min(rem,mx),0,-1): rec(rem-e,e,cur+[e+2])
        rec(E-2*n,E-2*n,[])
        for p in prof:
            if len(p)>n or (p and p[0]>m): continue
            s,T,o=pcubes.pdists(m,n,E,p)
            for d in o:
                e,B,g=penc.build(m,n,p,d,s,T); x=sat(e.cl)
                if x: co=True; bad|=bad_model(m,n,E,x,B,g,len(p))
                if not fi or not x:
                    for l in C.split(m,n,p,s,T,d):
                        e,B,g=henc.build(m,n,p,[(T[i][0],c) for i,c in sorted(l.items())]); y=sat(e.cl)
                        if y: fi=True; bad|=bad_model(m,n,E,y,B,g,len(p)); break
        if (co,fi)!=(want,want) or bad: out.append("%d,%d,%d want %s coarse %s fine %s badmodel %s"%(m,n,E,want,co,fi,bad))
    R.star_ok=so; return out
def cover():
    out=[]; lists=[]; R.ASSUMED.update({(21,32):72,(22,31):72}); PL=C.plan(22,33,76)
    if sat(C.make(("pc",22,33,76,[x[0] for x in PL])).cl): out.append("profile cover SAT")
    for p,s,T,o in PL[-8:]:
        if sat(C.make(("pv",22,33,p,sorted({t[2] for t in T}),o)).cl): out.append("p-cover SAT %s"%(p,))
    n=sum(len(x[3]) for x in PL); lists+=["pdists %d"%n]*(n!=18); p,s,T,o=PL[-1]
    for d,k in (({4:6,5:14,6:2},1188),({4:7,5:12,6:3},2479)):
        L=C.split(22,33,p,s,T,d); lists+=["split %d not %d"%(len(L),k)]*(len(L)!=k)
        if sat(C.make(("tc",22,33,p,s,T,d,L)).cl): out.append("type cover SAT")
    return out,lists
def guard(f):
    try: return f()
    except Exception as e: return ["EXC %s %s"%(type(e).__name__,str(e)[:60])]
S=guard(small); c=guard(cover); c,l=c if isinstance(c,tuple) else (c,["-"])
w=subprocess.run([sys.executable,"-B",os.path.join(H,"witness.py"),D,W,"quick","30"],capture_output=True,text=True); wt=w.stdout.strip().splitlines()[-1] if w.returncode==0 else "EXC "+w.stderr.strip().splitlines()[-1][:80]
print("SMALL  ","pass" if not S else "CAUGHT %d: %s"%(len(S),S[:2])); print("COVER  ","pass" if not c else "CAUGHT %s"%c[:3]); print("LISTS  ","pass" if not l else "CAUGHT %s"%l)
cn=[x for x in w.stdout.splitlines() if x.startswith("COUNTS")]
print("WITNESS","pass" if wt.startswith("FAILURES 0") else "CAUGHT "+(cn[0] if cn else "")+" "+wt[:160],flush=True)
