#!/usr/bin/env python3
"""Two-level certification (PLEVEL.md).  certify2.py m n ex CADICAL CAKE WORK [--jobs=4] [--coarse=300] [--fine=3600] [--plan]
Levels: profile cover; p-cover per profile; one coarse cube per (profile, p-distribution).  A coarse cube that reaches its
time limit is split into a type cover + one refereed henc.py cube per type distribution.
Bounds not yet certified are ASSUMED (table values); the assumptions really needed are listed by minimal_assumptions().
Results are appended to runs_m_n.csv as they finish, so a stopped run resumes.  Nothing here writes certified.csv."""
import sys,os,subprocess,time,csv
from concurrent.futures import ThreadPoolExecutor,ProcessPoolExecutor
import rowtypes as R,henc,penc,pcubes,cover
from certify import sha,HERE
def plan(m,n,E):
    return [(p,)+tuple(pcubes.pdists(m,n,E,p)) for p in R.profiles(m,n,E)]
def minimal_assumptions(m,n,E):
    """greedily drop assumed values as long as the plan (types and p-distributions of every profile) stays identical"""
    R.USED.clear(); ref=repr(plan(m,n,E))
    need=(min(m,n-1),max(m,n-1))
    direct=lambda:sorted({k for k in R.ASSUMED})
    for k in direct():
        v=R.ASSUMED.pop(k)
        try: same=repr(plan(m,n,E))==ref
        except AssertionError: same=False
        if not same: R.ASSUMED[k]=v
    R.USED.clear(); assert repr(plan(m,n,E))==ref
    return dict(R.ASSUMED),dict(R.USED)
def pfmt(d): return ";".join("%dx%d"%(p,d[p]) for p in sorted(d))
def split(m,n,p,sizes,T,pd):
    """type distributions refining pd (T sorted by p); returns list of {type index: count}"""
    tg=[2*(n-len(p))]+[d*p.count(d) for d in sizes]; out=[]
    groups=[(q,[i for i,t in enumerate(T) if t[2]==q]) for q in sorted(pd)]
    seq=[(q,i,gi==len(g)-1) for q,g in groups for gi,i in enumerate(g)]
    if any(not g for q,g in groups): return []
    # suffix maxima of tallies for pruning
    def rec(k,left,rem,cur):
        if k==len(seq):
            if not any(rem): out.append({i:c for i,c in cur if c})
            return
        q,i,last=seq[k]; first=k==0 or seq[k-1][0]!=q
        L=pd[q] if first else left
        for c in ([L] if last else range(L+1)):
            r=[a-c*x for a,x in zip(rem,T[i][0])]
            if min(r)<0: 
                break
            rec(k+1,L-c,r,cur+[(i,c)])
    rec(0,0,tg,[]); return out
def make(a):
    k=a[0]
    if k=="pc":
        from certify import make as mk
        return mk(a)
    if k=="pv":                       # p-cover: rows get p-values, sum p = W, sum p^2 <= cap
        _,m,n,p,ps,L=a
        W=2*(n-len(p))+sum(d*(d-1) for d in p); Q=2*(n-len(p))+sum(d*(d-1)**2 for d in p)
        return cover.cover_cnf(m,[(q,) for q in ps],[W],[q*q for q in ps],m*m-m-W+Q-40,[{ps.index(q):c for q,c in d.items()} for d in L])
    if k=="tc":                       # type cover inside one p-distribution
        _,m,n,p,sizes,T,pd,L=a; qs=sorted({t[2] for t in T})
        return cover.cover_cnf(m,[t[0]+tuple(int(t[2]==q) for q in qs) for t in T],
             [2*(n-len(p))]+[d*p.count(d) for d in sizes]+[pd.get(q,0) for q in qs],None,None,L)
    if k=="pk": _,m,n,p,sizes,T,pd=a; return penc.build(m,n,p,pd,sizes,T)[0]
    if k=="cu": _,m,n,p,d=a; return henc.build(m,n,p,d)[0]
def run(arg):
    (key,a),cad,cake,work,tl=arg
    f=os.path.join(work,"r_%d_%d_%d.cnf"%(a[1],a[2],os.getpid())); pr=f[:-4]+".lrat"
    make(a).write(f); cs=sha(f); t=time.time()
    try: rc=subprocess.run([cad,"-q","--unsat","--lrat","--binary=false",f,pr],capture_output=True,timeout=tl).returncode
    except subprocess.TimeoutExpired: rc="timeout"
    dt=time.time()-t; ph,nb,v="",0,"rc=%s"%rc
    if rc==20:
        ph,nb=sha(pr),os.path.getsize(pr)
        k=subprocess.run([cake,"--CML_HEAP_SIZE=1500",f,pr],capture_output=True,text=True)
        L=k.stdout.strip().splitlines(); v=L[-1].strip() if L and k.returncode==0 else "cake rc=%d"%k.returncode
    for q in (f,pr):
        if os.path.exists(q): os.remove(q)
    return list(key)+[cs,ph,nb,v,"%.2f"%dt]
def main():
    m,n,ex=map(int,sys.argv[1:4]); E=ex+1; cad,cake,work=sys.argv[4:7]
    opt=dict((o[2:]+"=1").split("=")[:2] for o in sys.argv[7:])
    R.assume_table(); ass,used=minimal_assumptions(m,n,E); PL=plan(m,n,E)
    print("(%d,%d) E=%d assumes:"%(m,n,E),{k:v for k,v in ass.items()},flush=True)
    with open(os.path.join(HERE,"assumes_%d_%d.csv"%(m,n)),"w") as f:
        f.write("m,n,E,bound,value,source\n")
        for (a,b),(u,why) in sorted(used.items()): f.write("%d,%d,%d,ex(%d;%d),%d,%s\n"%(m,n,E,a,b,u,why))
    ledger=os.path.join(HERE,"runs_%d_%d.csv"%(m,n)); done={}
    if os.path.exists(ledger):
        for r in csv.reader(open(ledger)):
            if r[0]!="kind": done[tuple(r[:4])]=r
    else: open(ledger,"w").write("kind,profile,pdist,types,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n")
    pf=lambda p:"/".join(map(str,p)) or "-"
    J=[(("profile-cover","*","*","*"),("pc",m,n,E,[x[0] for x in PL]))]; coarse=[]
    for p,s,T,o in PL:
        ps=sorted({t[2] for t in T})
        J.append((("p-cover",pf(p),"*","*"),("pv",m,n,p,ps,o)))
        for d in o: coarse.append((("coarse",pf(p),pfmt(d),"*"),("pk",m,n,p,s,T,d)))
    print("covers",len(J),"coarse cubes",len(coarse),flush=True)
    if "plan" in opt: return
    t0=time.time()
    def go(X,jobs,tl,name):
        todo=[j for j in jobs if j[0] not in done or (done[j[0]][7].startswith("rc=timeout") and float(done[j[0]][8])<tl-1)]
        print(name,"to run",len(todo),"of",len(jobs),flush=True); k=0
        for r in X.map(run,[(j,cad,cake,work,tl) for j in todo]):
            done[tuple(r[:4])]=list(map(str,r)); k+=1
            with open(ledger,"a") as f: f.write(",".join(map(str,r))+"\n")
            if r[7]!="s VERIFIED UNSAT" or k%200==0: print(name,k,r[1:4],r[7],r[8],"wall %d"%(time.time()-t0),flush=True)
    with ProcessPoolExecutor(int(opt.get("jobs",4))) as X:
        go(X,J,3600,"covers"); go(X,coarse,int(opt.get("coarse",300)),"coarse")
        fine=[]
        for key,a in coarse:
            if done[key][7]=="s VERIFIED UNSAT": continue
            _,_,_,p,s,T,d=a; L=split(m,n,p,s,T,d); print("split",key[1:3],len(L),flush=True)
            fine.append((("type-cover",key[1],key[2],"*"),("tc",m,n,p,s,T,d,L)))
            for l in L:
                dd=[(T[i][0],c) for i,c in sorted(l.items())]
                fine.append((("cube",key[1],key[2],henc.fmt(p,dd)[1]),("cu",m,n,p,dd)))
        go(X,fine,int(opt.get("fine",3600)),"fine")
    V=lambda k:done.get(k,[""]*9)[7]=="s VERIFIED UNSAT"
    ok=all(V(j[0]) for j in J) and all(V(k) or (("type-cover",k[1],k[2],"*") in {f[0] for f in fine} and all(V(f[0]) for f in fine if f[0][1:3]==k[1:3])) for k,_ in coarse)
    sat=[r for r in done.values() if r[7]=="rc=10"]
    print("(%d,%d)=%d %s; %d ledger lines, wall %.0fs%s"%(m,n,ex,"ALL VERIFIED (conditional on assumes)" if ok else "NOT COMPLETE",len(done),time.time()-t0," !!! SAT "+repr(sat[:2]) if sat else ""))
if __name__=="__main__": main()
