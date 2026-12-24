#!/usr/bin/env python3
"""Referee: regenerate all CNFs with encode_col.py (command line), compare sha256 with certified.csv, compare the
case list with one derived here from Lemma 4, and re-run cadical + cake_lpr.  usage: ref_recheck.py WORK [k=all]"""
import csv,hashlib,os,subprocess,sys,math
from concurrent.futures import ThreadPoolExecutor
G="/home/user/decomposition.ai/research/campaign/g10-c"; B="/home/user/decomposition.ai/research/f42-work/bin/"
work=sys.argv[1]; rows=list(csv.DictReader(open(G+"/certified.csv")))
want=set()
for m,n,E,t2,t3,b in ((19,28,63,21,7,0),(19,28,63,22,5,4),(20,28,65,19,9,0),(20,28,65,20,7,4),(20,30,68,22,8,0)):
    assert 2*t2+3*t3+b==E and t2+t3+(b>0)==n
    S=[2]*t2+[3]*t3+[4]*(b>0); W=sum(k*(k-1) for k in S); Q=sum(k*(k-1)**2 for k in S); sl=m*m-m-W+Q-9*W+20*m   # q=4
    for w in range(m):
        if (w-4)*(w-5)>sl: continue
        if w<(3 if b else math.ceil(W/m)): continue
        room=w-3 if b else w                    # neighbours of row 0 outside L
        for t in range(min(t3,room//2)+1): want.add((m,n,E,b,w,t))
have=set()
for r in rows:
    a=r["encode_args"].split(); have.add((*map(int,a[:4]),int(a[4][5:]),int(a[5][5:])))
    assert int(r["ex"])+1==int(a[2]) and r["verdict"]=="s VERIFIED UNSAT"
print("rows",len(rows),"distinct cases",len(have),"case list equals mine:",have==want,flush=True)
sha=lambda f:hashlib.sha256(open(f,"rb").read()).hexdigest()
def one(i):
    r=rows[i]; a=r["encode_args"].split(); f=f"{work}/{i}"
    subprocess.run([sys.executable,"-B",G+"/encode_col.py",*a[:4],f+".cnf",*a[4:]],check=True,capture_output=True)
    same=sha(f+".cnf")==r["cnf_sha"]
    s=subprocess.run([B+"cadical","-q","--unsat","--lrat","--binary=false",f+".cnf",f+".lrat"],capture_output=True)
    c=subprocess.run([B+"cake_lpr",f+".cnf",f+".lrat"],capture_output=True,text=True,env=dict(os.environ,CML_HEAP_SIZE="2500",CML_STACK_SIZE="500"))
    out=(i,r["encode_args"],"cnf_sha",same,"cadical rc",s.returncode,"proof_sha",sha(f+".lrat")==r["proof_sha"],"cake:",c.stdout.strip(),"rc",c.returncode)
    os.remove(f+".cnf");os.remove(f+".lrat"); print(*out,flush=True); return same and s.returncode==20 and c.stdout.strip()=="s VERIFIED UNSAT" and c.returncode==0
with ThreadPoolExecutor(2) as ex: res=list(ex.map(one,range(len(rows))))
print("ALL OK" if all(res) else "PROBLEM",sum(res),"of",len(res))
