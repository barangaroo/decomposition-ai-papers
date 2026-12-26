#!/usr/bin/env python3
"""The 119 exact-type cubes of (23,32) at 76 edges, by index.
  run119.py list                                             writes list119.csv (index, coarse case, types)
  run119.py run FIRST LAST OUT.csv CADICAL CAKE WORK JOBS    runs indices FIRST..LAST (inclusive; FIRST > LAST runs downwards)
Needs only ../henc.py, python-sat and list119.csv.  Lines have the format of ../runs_23_32.csv; a rerun skips finished cubes."""
import sys,os,csv,hashlib,subprocess,time
D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.dirname(D))
from concurrent.futures import ProcessPoolExecutor,as_completed
import henc
P=(3,)*12; PF="/".join(map(str,P))
def sha(p):
    h=hashlib.sha256()
    with open(p,"rb") as f:
        for b in iter(lambda:f.read(1<<20),b""): h.update(b)
    return h.hexdigest()
def job(a):
    i,w,d,cad,cake,work=a; f=os.path.join(work,"q%d_%d.cnf"%(i,os.getpid())); pr=f[:-4]+".lrat"
    henc.build(23,32,P,henc.parse(",".join(map(str,P)),d)[1])[0].write(f); cs=sha(f); t=time.time()
    rc=subprocess.run([cad,"-q","--unsat","--lrat","--binary=false",f,pr],capture_output=True).returncode; dt=time.time()-t; ph,nb,v="",0,"rc=%s"%rc
    if rc==20:
        ph,nb=sha(pr),os.path.getsize(pr); k=subprocess.run([cake,"--CML_HEAP_SIZE=1500",f,pr],capture_output=True,text=True); L=k.stdout.strip().splitlines()
        v=L[-1].strip() if L and k.returncode==0 else "cake rc=%d"%k.returncode
    for q in (f,pr):
        if os.path.exists(q): os.remove(q)
    return i,["cube",PF,w,d,cs,ph,nb,v,"%.2f"%dt]
def main():
    if sys.argv[1]=="list":
        import json,rowtypes as R,certify2 as c
        need={(w,frozenset(((t.count(2),t.count(3)),k) for t,k in n)) for w,n in json.load(open(D+"/typecerts.json"))["feasible"]}
        R.assume_table(); c.minimal_assumptions(23,32,76); p,s,T,o=next(x for x in c.plan(23,32,76) if x[0]==P); k=0
        with open(D+"/list119.csv","w") as f:
            f.write("index,pdist,types\n")
            for w in ["4x3;5x20","4x4;5x18;6x1","4x5;5x16;6x2","4x6;5x14;6x3","4x7;5x12;6x4"]:
                for l in c.split(23,32,p,s,T,next(x for x in o if c.pfmt(x)==w)):
                    if (w,frozenset((T[i][0],n) for i,n in l.items())) in need: f.write("%d,%s,%s\n"%(k,w,henc.fmt(p,[(T[i][0],n) for i,n in sorted(l.items())])[1])); k+=1
        assert k==119==len(need); print(k); return
    a,b=int(sys.argv[2]),int(sys.argv[3]); out,cad,cake,work=sys.argv[4:8]; R={int(r["index"]):r for r in csv.DictReader(open(D+"/list119.csv"))}
    done={r[3] for r in csv.reader(open(out)) if r[7]=="s VERIFIED UNSAT"} if os.path.exists(out) else set(); I=range(a,b+1) if a<=b else range(a,b-1,-1)
    with ProcessPoolExecutor(int(sys.argv[8])) as X:
        F=[X.submit(job,(i,R[i]["pdist"],R[i]["types"],cad,cake,work)) for i in I if R[i]["types"] not in done]
        for x in as_completed(F):
            i,r=x.result()
            with open(out,"a") as f: f.write(",".join(map(str,r))+"\n")
            print(i,r[7],r[8],flush=True)
if __name__=="__main__": main()
