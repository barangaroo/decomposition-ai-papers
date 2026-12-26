#!/usr/bin/env python3
"""Adaptive splitting of one or more coarse cubes (ADAPT.md).
adapt.py m n ex PROFILE CADICAL CAKE WORK OUT.csv [--jobs=4] [--tl=20] [--only=pdist] [--have=runs.csv]"""
import sys,os,csv,time,subprocess
from collections import Counter,defaultdict
from concurrent.futures import ProcessPoolExecutor,wait,FIRST_COMPLETED
import rowtypes as R,certify2 as c,benc,cover
from henc import Enc
def blocks_of(T,pd,fix):
    """fix {type index: count}: one block per fixed type (count>0), then one per p with the unfixed types"""
    B=[]
    for p in sorted(pd):
        idx=[i for i,t in enumerate(T) if t[2]==p]; left=pd[p]
        for i in idx:
            if fix.get(i,0): B.append(([T[i]],fix[i])); left-=fix[i]
        free=[T[i] for i in idx if i not in fix]
        assert left>=0 and (free or left==0)
        if left: B.append((free,left))
    return B
def leaf_cover(m,n,p,sizes,T,pd,leaves):
    """rows sorted by type with the tallies of the profile and p-distribution, and for no leaf do all fixed counts agree"""
    from certify import make as mk
    qs=sorted({t[2] for t in T}); E=cover.cover_cnf(m,[t[0]+tuple(int(t[2]==q) for q in qs) for t in T],
        [2*(n-len(p))]+[d*p.count(d) for d in sizes]+[pd.get(q,0) for q in qs],None,None,[])
    N=len(T); t=lambda r,i:1+r*N+i            # numbering of cover_cnf: t[r][i] come first
    ge={}
    for i in sorted({i for f in leaves for i in f}):
        g=benc.counter(E,[t(r,i) for r in range(m)],m); ge[i]=g+[False]
    for f in leaves:
        cl=[]
        for i,k in f.items():
            if k: cl.append(-ge[i][k])
            if ge[i][k+1] is not False: cl.append(ge[i][k+1])
        E.add(cl)
    return E
def solve(arg):
    key,a,cad,cake,work,tl=arg
    f=os.path.join(work,"a_%d.cnf"%os.getpid()); pr=f[:-4]+".lrat"
    (benc.build(*a[1:])[0] if a[0]=="b" else leaf_cover(*a[1:])).write(f); cs=c.sha(f); t=time.time()
    try: rc=subprocess.run([cad,"-q","--unsat","--lrat","--binary=false",f,pr],capture_output=True,timeout=tl).returncode
    except subprocess.TimeoutExpired: rc="timeout"
    dt=time.time()-t; ph,nb,v="",0,"rc=%s"%rc
    if rc==20:
        ph,nb=c.sha(pr),os.path.getsize(pr)
        k=subprocess.run([cake,"--CML_HEAP_SIZE=1500",f,pr],capture_output=True,text=True)
        L=k.stdout.strip().splitlines(); v=L[-1].strip() if L and k.returncode==0 else "cake rc=%d"%k.returncode
    for q in (f,pr):
        if os.path.exists(q): os.remove(q)
    return key,[cs,ph,nb,v,"%.2f"%dt]
def ffmt(T,f): return ";".join("%s=%d"%(".".join(map(str,T[i][0])),k) for i,k in sorted(f.items())) or "-"
def main():
    m,n,ex=map(int,sys.argv[1:4]); prof=tuple(map(int,sys.argv[4].split("/"))); cad,cake,work,out=sys.argv[5:9]
    opt=dict((o[2:]+"=1").split("=",1) for o in sys.argv[9:]); opt={k:v[:-2] if v.endswith("=1") else v for k,v in opt.items()}
    tl=float(opt.get("tl",20)); R.assume_table(); c.minimal_assumptions(m,n,ex+1)
    p,s,T,o=next(x for x in c.plan(m,n,ex+1) if x[0]==prof); pf="/".join(map(str,prof)); have=set(); done={}
    if "have" in opt:
        have={(r[1],r[2]) for r in csv.reader(open(opt["have"])) if r[0]=="coarse" and r[7]=="s VERIFIED UNSAT"}
    if os.path.exists(out):
        for r in csv.reader(open(out)): done[tuple(r[:4])]=r[4:]
    else: open(out,"w").write("kind,profile,pdist,fixed,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n")
    def rec(key,r):
        done[key]=r
        with open(out,"a") as f: f.write(",".join(map(str,list(key)+r))+"\n")
    t0=time.time(); X=ProcessPoolExecutor(int(opt.get("jobs",4)))
    for pd in o:
        ps=c.pfmt(pd)
        if ("only" in opt and opt["only"]!=ps) or (pf,ps) in have: continue
        dists=c.split(m,n,p,s,T,pd); leaves=[]; fut={}; st=Counter(); stack=[({},list(range(len(dists))))]
        print(ps,"type distributions",len(dists),flush=True)
        while stack or fut:
            while stack and len(fut)<int(opt.get("jobs",4))+2:
                fx,D=stack.pop()
                if len(D)==1: fx={i:dists[D[0]].get(i,0) for i in range(len(T)) if T[i][2] in pd}
                key=("node",pf,ps,ffmt(T,fx))
                if key in done and (done[key][3]=="s VERIFIED UNSAT" or (done[key][3]=="rc=timeout" and len(D)>1)):
                    class F: pass
                    r=(key,done[key]); fut_r=X.submit(int,0); fut[fut_r]=(fx,D,r)
                else: fut[X.submit(solve,(key,("b",m,n,p,blocks_of(T,pd,fx),s),cad,cake,work,tl if len(D)>1 else 3600))]=(fx,D,None)
            for f in wait(fut,return_when=FIRST_COMPLETED)[0]:
                fx,D,r=fut.pop(f)
                if r is None: r=f.result(); rec(*r)
                v=r[1][3]; st[v]+=1
                if v=="s VERIFIED UNSAT": leaves.append((fx,len(D))); continue
                if v!="rc=timeout" or len(D)==1: print("!!!",r,flush=True); st["FAIL"]+=1; continue
                best=None
                for i in range(len(T)):
                    if i in fx or T[i][2] not in pd: continue
                    g=Counter(dists[d].get(i,0) for d in D)
                    if len(g)<2: continue
                    sc=sum(x*x for x in g.values())/len(D)+len(g)*len(D)/50.
                    if best is None or sc<best[0]: best=(sc,i)
                i=best[1]; g=defaultdict(list)
                for d in D: g[dists[d].get(i,0)].append(d)
                stack+=[({**fx,i:k},v) for k,v in sorted(g.items())]
            if sum(st.values())%100==0: print(ps,dict(st),"covered",sum(x for _,x in leaves),"of",len(dists),"open",len(stack)+len(fut),"wall %d"%(time.time()-t0),flush=True)
        key,r=solve((("leaf-cover",pf,ps,str(len(leaves))),("l",m,n,p,s,T,pd,[f for f,_ in leaves]),cad,cake,work,3600)); rec(key,r)
        print("==",ps,dict(st),"covered",sum(x for _,x in leaves),"of",len(dists),"leaf cover",r[3],r[4],"wall %d"%(time.time()-t0),flush=True)
if __name__=="__main__": main()
