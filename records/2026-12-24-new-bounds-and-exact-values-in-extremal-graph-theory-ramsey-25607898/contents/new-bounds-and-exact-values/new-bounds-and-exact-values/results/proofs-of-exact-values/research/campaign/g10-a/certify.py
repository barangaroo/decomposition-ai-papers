#!/usr/bin/env python3
"""Certify one cell: certify.py m n ex CADICAL CAKE WORK [--jobs=4] [--timeout=3600]
Runs the profile cover, one distribution cover per profile, and one cube per (profile, distribution); every UNSAT proof
(LRAT text) is hashed and checked by cake_lpr.  Lines go to cubes_m_n.csv; certified.csv/deps.csv only if ALL verify."""
import sys,os,subprocess,hashlib,time,csv
from concurrent.futures import ProcessPoolExecutor
import rowtypes as R,henc,cover
HERE=os.path.dirname(os.path.abspath(__file__))
def sha(p):
    h=hashlib.sha256()
    with open(p,"rb") as f:
        for b in iter(lambda:f.read(1<<20),b""): h.update(b)
    return h.hexdigest()
def jobs(m,n,E):
    """list of (kind, profile string, dist string, thunk args)"""
    J=[]; P=R.profiles(m,n,E)
    J.append(("profile-cover","*","*",("pc",m,n,E,P)))
    for p in P:
        sizes,T,mn,o=R.distributions(m,n,E,p)
        J.append(("dist-cover",henc.fmt(p,[])[0],"*",("dc",m,n,E,p,sizes,T,[dict(c) for w,c in o])))
        for w,c in o:
            d=[(T[i][0],k) for i,k in c]
            J.append(("cube",)+henc.fmt(p,d)+(("cu",m,n,p,d),))
    return J
def make(a):
    if a[0]=="pc":
        _,m,n,E,P=a; e=E-2*n
        return cover.cover_cnf(n,[(k,) for k in range(e+1)],[e],None,None,
            [{**({0:n-len(p)} if n>len(p) else {}),**{k:p.count(k+2) for k in range(1,e+1) if p.count(k+2)}} for p in P])
    if a[0]=="dc":
        _,m,n,E,p,sizes,T,L=a
        return cover.cover_cnf(m,[t[0] for t in T],[2*(n-len(p))]+[d*p.count(d) for d in sizes],[t[1] for t in T],m*m,L)
    _,m,n,p,d=a; return henc.build(m,n,p,d)[0]
def run(arg):
    i,(kind,ps,ds,a),cad,cake,work,tl=arg
    f=os.path.join(work,"c%d_%d_%d.cnf"%(a[1],a[2],i)); pr=f[:-4]+".lrat"
    make(a).write(f); cs=sha(f); t=time.time()
    try: rc=subprocess.run([cad,"-q","--unsat","--lrat","--binary=false",f,pr],capture_output=True,timeout=tl).returncode
    except subprocess.TimeoutExpired: rc="timeout"
    dt=time.time()-t; ps_,nb,v=("",0,"rc=%s"%rc)
    if rc==20:
        ps_,nb=sha(pr),os.path.getsize(pr)
        k=subprocess.run([cake,"--CML_HEAP_SIZE=1500",f,pr],capture_output=True,text=True)
        L=k.stdout.strip().splitlines(); v=L[-1].strip() if L and k.returncode==0 else "cake rc=%d %s"%(k.returncode,(k.stdout+k.stderr)[-80:].replace(",",";").replace("\n"," "))
    for q in (f,pr):
        if os.path.exists(q): os.remove(q)
    return i,[kind,ps.replace(",","/"),ds,cs,ps_,nb,v,"%.2f"%dt]
def main():
    m,n,ex=map(int,sys.argv[1:4]); cad,cake,work=sys.argv[4:7]; opt=dict(o[2:].split("=") for o in sys.argv[7:])
    E=ex+1; J=jobs(m,n,E); used=dict(R.USED); t0=time.time(); res={}
    if (m,n) in R.CERT and os.path.exists(os.path.join(HERE,"certified.csv")) and ",%d,%d,%d,"%(m,n,ex) in open(os.path.join(HERE,"certified.csv")).read():
        print("(%d,%d) is already in certified.csv: remove its rows there and in deps.csv to rerun"%(m,n)); return 1
    print("%d,%d E=%d: %d runs"%(m,n,E,len(J)),flush=True)
    with ProcessPoolExecutor(int(opt.get("jobs",4))) as X:
        for i,r in X.map(run,[(i,j,cad,cake,work,int(opt.get("timeout",3600))) for i,j in enumerate(J)]):
            res[i]=r
            if r[6]!="s VERIFIED UNSAT": print("FAIL",i,r,flush=True)
            elif i%100==0: print(i,round(time.time()-t0),"s",flush=True)
    p=os.path.join(HERE,"cubes_%d_%d.csv"%(m,n))
    with open(p,"w") as f:
        f.write("kind,profile,dist,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n")
        for i in range(len(J)): f.write(",".join(map(str,res[i]))+"\n")
    ok=all(r[6]=="s VERIFIED UNSAT" for r in res.values())
    print("ALL VERIFIED" if ok else "NOT CERTIFIED",len(J),"runs, wall %.0fs"%(time.time()-t0))
    if not ok: return 1
    man=hashlib.sha256("".join(",".join((r[0],r[1],r[2],r[3]))+"\n" for _,r in sorted(res.items())).encode()).hexdigest()
    prf=hashlib.sha256("".join(r[4]+"\n" for _,r in sorted(res.items())).encode()).hexdigest()
    def app(name,head,row):
        q=os.path.join(HERE,name); new=not os.path.exists(q)
        with open(q,"a") as f:
            if new: f.write(head+"\n")
            f.write(row+"\n")
    app("certified.csv","family,m,n,ex,cnf_sha,proof_sha,proof_bytes,verdict,seconds,encode_args",
        "girth>=10,%d,%d,%d,%s,%s,%d,s VERIFIED UNSAT,%.1f,certify.py %d %d %d [%d runs; manifest hashes of cubes_%d_%d.csv]"%(m,n,ex,man,prf,sum(r[5] for r in res.values()),sum(float(r[7]) for r in res.values()),m,n,ex,len(J),m,n))
    for (a,b),(u,why) in sorted(used.items()):
        app("deps.csv","m,n,E,bound,value,source","%d,%d,%d,ex(%d;%d),%d,%s"%(m,n,E,a,b,u,why))
if __name__=="__main__": sys.exit(main())
