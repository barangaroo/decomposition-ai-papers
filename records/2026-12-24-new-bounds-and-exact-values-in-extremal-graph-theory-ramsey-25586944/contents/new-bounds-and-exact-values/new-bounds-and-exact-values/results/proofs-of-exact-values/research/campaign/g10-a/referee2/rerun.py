#!/usr/bin/env python3
"""Referee 2: regenerate CNF, compare cnf_sha, solve with cadical, check with cake_lpr, compare proof_sha.
usage: rerun.py WORK SEL m n E   SEL = covers | coarse | fine:N   (env CHAIN=1: the ledgers of ../chain23)"""
import sys,os,subprocess,hashlib,random,collections,time,csv
import regen as G,certify2 as C
R=G.R; W,sel,m,n,E=sys.argv[1],sys.argv[2],*map(int,sys.argv[3:6]); BIN=os.path.join(G.C.HERE,"../../f42-work/bin")
if os.environ.get("CHAIN"):
    C.HERE=os.path.join(C.HERE,"chain23"); base={(int(r["m"]),int(r["n"])):int(r["ub"]) for r in csv.DictReader(open(C.HERE+"/inputs.csv"))}
    if (m,n)!=(23,29): base[23,29]=71
    if (m,n)==(23,31): base[23,30]=73
    # only the atoms named in the assumes file
    keep={(23,29):[(22,25),(22,27),(22,29),(23,28)],(23,30):[(22,27),(22,29)],(23,31):[(22,27),(22,29),(22,31),(23,30)]}[m,n]
    G.ATOMS[m,n]={k:base[k] for k in keep}
J,led=G.alljobs(m,n,E); print(m,n,sel,"planned",len(J),"ledger",len(led),"missing",len(set(J)-set(led)),"extra",len(set(led)-set(J)),"all verified or split:",all(led[k][7]=="s VERIFIED UNSAT" or k[0]=="coarse" for k in J if k in led),flush=True)
K=[k for k in J if k[0] in("profile-cover","p-cover","type-cover")] if sel=="covers" else [k for k in J if k[0]=="coarse" and led[k][7]=="s VERIFIED UNSAT"] if sel=="coarse" else random.Random(2).sample([k for k in J if k[0]=="cube"],int(sel[5:]))
c=collections.Counter(); t=time.time()
for k in K:
    f=W+"/rr%d.cnf"%os.getpid(); p=f[:-3]+"lrat"; b=G.text(C.make(J[k])); open(f,"wb").write(b); r=led[k]
    rc=subprocess.run([BIN+"/cadical","-q","--unsat","--lrat","--binary=false",f,p],capture_output=True).returncode
    h=hashlib.sha256()
    with open(p,"rb") as q:
        for x in iter(lambda:q.read(1<<20),b""): h.update(x)
    o=subprocess.run([BIN+"/cake_lpr","--CML_HEAP_SIZE=1500",f,p],capture_output=True,text=True).stdout.strip()
    res=(k[0],"cnf ok" if hashlib.sha256(b).hexdigest()==r[4] else "CNF DIFF","rc%d"%rc,o.splitlines()[-1] if o else "none","proof same" if h.hexdigest()==r[5] else "proof differs"); c[res]+=1
    if res[1:]!=("cnf ok","rc20","s VERIFIED UNSAT","proof same"): print(k,res,flush=True)
    os.remove(f); os.remove(p)
for q,v in c.items(): print(m,n,v,*q)
print("done",m,n,sel,len(K),"%.0fs"%(time.time()-t),flush=True)
