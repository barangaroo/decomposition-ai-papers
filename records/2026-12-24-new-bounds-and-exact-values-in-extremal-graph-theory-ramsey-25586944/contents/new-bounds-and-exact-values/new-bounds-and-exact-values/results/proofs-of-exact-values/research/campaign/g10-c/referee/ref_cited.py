#!/usr/bin/env python3
"""Referee: rows for the three cited cells, and sha256 of the regenerated CNF for (19,27),(20,27)."""
import csv,hashlib,subprocess,sys
R="/home/user/decomposition.ai/research/results/bipartite-girth10-rect/"
args={(int(r[0]),int(r[1])):r[3].split() for r in csv.reader(open(R+"certify/degree_bounds.csv")) if r[0].isdigit()}
for d in csv.DictReader(open("/home/user/decomposition.ai/research/campaign/g10-c/deps.csv")):
    m,n=map(int,d["follows_from"].split("(")[1].split(")")[0].split(",")); v=int(d["follows_from"].split("=")[1])
    f=d["verified_in"].replace("research/results/bipartite-girth10-rect/",R)
    r=[r for r in csv.reader(open(f)) if r[:2]==[str(m),str(n)]]; assert len(r)==1; r=r[0]
    print((m,n),"cited",v,"file says ex",r[2],r[6],"OK" if int(r[2])==v and r[6]=="s VERIFIED UNSAT" else "BAD","| slack to E:",int(d["ex"])+1-v,flush=True)
    if (m,n)==(20,29): continue
    subprocess.run([sys.executable,"-B",R+"certify/encode.py",str(m),str(n),str(v+1),"cited.cnf",*args[m,n]],check=True,capture_output=True)
    h=hashlib.sha256()
    with open("cited.cnf","rb") as g:
        while b:=g.read(1<<20): h.update(b)
    print("   regenerated CNF sha matches:",h.hexdigest()==r[3],flush=True)
