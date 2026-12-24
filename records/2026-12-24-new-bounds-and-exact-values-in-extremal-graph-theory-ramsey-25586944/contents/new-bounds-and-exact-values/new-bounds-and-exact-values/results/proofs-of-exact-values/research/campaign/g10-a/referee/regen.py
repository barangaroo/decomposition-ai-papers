#!/usr/bin/env python3
"""regen.py: their code regenerates CNFs of BOTH cells; (a) ALL cnf_sha compared with the csv; (b) every CNF (the sample sizes below exceed the
number of jobs) is re-proved with cadical and re-checked with cake_lpr; (c) manifest/proof hashes and counts of certified.csv."""
import sys,os,csv,hashlib,random,subprocess
from concurrent.futures import ProcessPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(H,".."))
import certify as C
W="/tmp/claude-0/s/351210180451/scratchpad/ref/"; BIN="/home/user/decomposition.ai/research/f42-work/bin/"
def go(a):
    m,i,j,row,prove=a
    f=W+"rg_%d_%d.cnf"%(m,i); C.make(j[3]).write(f); sh=hashlib.sha256(open(f,"rb").read()).hexdigest()
    ok=sh==row["cnf_sha"] and j[0]==row["kind"] and j[1].replace(",","/")==row["profile"] and j[2]==row["dist"]; r="-"; ph=None
    if prove:
        p=f+".lrat"; rc=subprocess.run([BIN+"cadical","-q","--unsat","--lrat","--binary=false",f,p],stdout=subprocess.DEVNULL).returncode
        k=subprocess.run([BIN+"cake_lpr","--CML_HEAP_SIZE=1500",f,p],capture_output=True,text=True)
        r="%d|%s|rc%d"%(rc,k.stdout.strip(),k.returncode); ph=hashlib.sha256(open(p,"rb").read()).hexdigest()==row["proof_sha"]; os.remove(p)
    os.remove(f); return m,i,j[0],ok,r,ph
if __name__=="__main__":
    rnd=random.Random(int(sys.argv[1])); todo=[]
    cert={(int(r["m"]),int(r["n"])):r for r in csv.DictReader(open(os.path.join(H,"..","certified.csv")))}
    assert len(cert)==2
    for m,n,ex in ((18,23,53),(19,24,56)):
        rows=list(csv.DictReader(open(os.path.join(H,"..","cubes_%d_%d.csv"%(m,n))))); J=C.jobs(m,n,ex+1)
        man=hashlib.sha256("".join(",".join((r["kind"],r["profile"],r["dist"],r["cnf_sha"]))+"\n" for r in rows).encode()).hexdigest()
        prf=hashlib.sha256("".join(r["proof_sha"]+"\n" for r in rows).encode()).hexdigest(); c=cert[m,n]
        print(m,n,"jobs",len(J),"csv lines",len(rows),"all verified",all(r["verdict"]=="s VERIFIED UNSAT" for r in rows),"manifest",man==c["cnf_sha"],"proof manifest",prf==c["proof_sha"],"bytes",sum(int(r["proof_bytes"]) for r in rows)==int(c["proof_bytes"]),"ex",c["ex"],flush=True)
        S=set(); 
        for kind,k in (("profile-cover",1),("dist-cover",99),("cube",9999)):
            I=[i for i,j in enumerate(J) if j[0]==kind]; S|=set(rnd.sample(I,min(k,len(I))))
        S|={i for i,j in enumerate(J) if j[0]=="dist-cover" and (j[3][-1])}       # every cover with a non-empty list
        S|={max((i for i,j in enumerate(J) if j[0]=="cube"),key=lambda i:float(rows[i]["seconds"]))}
        todo+=[(m,i,j,rows[i],i in S) for i,j in enumerate(J)]
    from collections import Counter
    n=Counter()
    with ProcessPoolExecutor(int(sys.argv[2])) as X:
        for m,i,kind,ok,r,ph in X.map(go,todo,chunksize=4):
            n[m,kind,"sha ok" if ok else "SHA BAD"]+=1
            if r!="-": n[m,kind,"proof",r,"same proof sha" if ph else "different proof sha"]+=1
            if not ok or (r!="-" and r!="20|s VERIFIED UNSAT|rc0"): print("BAD",m,i,kind,ok,r,flush=True)
    for k in sorted(n): print(k,n[k])
