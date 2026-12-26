#!/usr/bin/env python3
"""Referee 2: tests of ownenc.py.  Small cells: own lists (no deletion bounds) + own encoder, fixed types and free types, against the
old encode.py --exact --colmin=2.  Models are decoded and checked.  usage: owntest.py WORK"""
import sys,os,subprocess,itertools
from collections import Counter
import lists as L,ownenc as O
CAD=os.path.join(L.H,"../../../f42-work/bin/cadical"); OLD=os.path.join(L.B,"certify/encode.py"); W=sys.argv[1]
def solve(txt,name,to=100):
    f=os.path.join(W,name+".cnf"); open(f,"w").write(txt)
    try: r=subprocess.run([CAD,"-q",f],capture_output=True,text=True,timeout=to)
    except subprocess.TimeoutExpired: return None,None
    finally: os.remove(f)
    return r.returncode,{int(x) for l in r.stdout.splitlines() if l[:1]=="v" for x in l[1:].split() if int(x)>0}
def girth_ok(m,cols):
    import networkx as nx
    g=nx.Graph((("r",r),("c",j)) for j,c in enumerate(cols) for r in c); return nx.girth(g)>=10
if __name__=="__main__":
    bad=n=0
    for m in range(6,11):
        for nn in range(6,12):
            for E in range(2*nn,3*nn):
                if m*nn>99: continue
                f=W+"/old.cnf"; subprocess.run([sys.executable,"-B",OLD,str(m),str(nn),str(E),f,"--exact","--colmin=2"],check=True,stdout=subprocess.DEVNULL)
                old=subprocess.run([CAD,"-q",f],capture_output=True).returncode
                gt=gf=False; k=0
                for q in L.parts(E-2*nn):
                    q=tuple(a+2 for a in q)
                    if len(q)>nn or (q and q[0]>m): continue
                    A=L.types(m,nn,E,q,{}); al={}
                    for t,p in A.items(): al.setdefault(p,set()).add(t[1:])
                    for d in sorted(L.pd(m,nn,q,A)):
                        rows=[p for p,c in d for _ in range(c)]
                        e,B,g=O.build(m,nn,q,pd=rows,allowed=al); r,mod=solve(e.text(),"t"); k+=1
                        if r==10:
                            gf=True; cols=[[x for x in range(m) if B[x][i] in mod] for i in range(len(q))]+[[x,y] for x,y in itertools.combinations(range(m),2) if g[x,y] in mod]
                            assert len(cols)==nn and sum(map(len,cols))==E and girth_ok(m,cols)
                        if not gt or r==20:
                            for D in L.td(m,nn,q,A,d) if m*nn<=72 else []:
                                r2,_=solve(O.build(m,nn,q,rows=[t for t,c in D for _ in range(c)])[0].text(),"t2")
                                if r2==10: gt=True; assert r==10
                                if gt: break
                ok=gf==(old==10) and (m*nn>72 or gt==gf); bad+=not ok; n+=1
                print(m,nn,E,"old",old,"free",gf,"typed",gt if m*nn<=72 else "-",k,"OK" if ok else "BAD",flush=True)
                if old==20: break
    print("cells",n,"bad",bad)
