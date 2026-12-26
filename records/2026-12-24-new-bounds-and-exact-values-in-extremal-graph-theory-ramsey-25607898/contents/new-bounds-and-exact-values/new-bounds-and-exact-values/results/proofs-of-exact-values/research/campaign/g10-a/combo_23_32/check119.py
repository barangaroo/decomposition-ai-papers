#!/usr/bin/env python3
"""Closes the gap the referee found in check.py: (1) every one of the 127 cases has a coarse line and every cover is present and verified;
(2) for each of the 119 cubes a verified line exists and its cnf_sha equals that of a CNF regenerated here.  check119.py WORK"""
import sys,os,csv,hashlib
D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.dirname(D))
import henc,rowtypes as R,certify2 as c
OKV="s VERIFIED UNSAT"; rows=list(csv.reader(open(os.path.dirname(D)+"/runs_23_32.csv")))[1:]
R.assume_table(); c.minimal_assumptions(23,32,76); PL=c.plan(23,32,76); pf=lambda p:"/".join(map(str,p)) or "-"
cov={(r[0],r[1]) for r in rows if r[7]==OKV and r[0] in("profile-cover","p-cover")}; assert ("profile-cover","*") in cov and all(("p-cover",pf(x[0])) in cov for x in PL)
want={(pf(x[0]),c.pfmt(d)) for x in PL for d in x[3]}; have={(r[1],r[2]) for r in rows if r[0]=="coarse"}; good={(r[1],r[2]) for r in rows if r[0]=="coarse" and r[7]==OKV}
assert want==have; print("covers",1+len(PL),"cases",len(want),"verified",len(good),"open",len(want-good))
P=(3,)*12; L={(r["pdist"],r["types"]):int(r["index"]) for r in csv.DictReader(open(D+"/list119.csv"))}; got={}
for f in ("runs119_a.csv","runs119_b.csv"):
    for r in csv.reader(open(D+"/"+f)):
        assert r[7]==OKV; i=L[r[2],r[3]]; assert got.setdefault(i,r[4])==r[4],"hash conflict"
bad=0; f=os.path.join(sys.argv[1],"c119.cnf")
for (w,d),i in sorted(L.items(),key=lambda x:x[1]):
    if i in got:
        henc.build(23,32,P,henc.parse(",".join(map(str,P)),d)[1])[0].write(f); bad+=hashlib.sha256(open(f,"rb").read()).hexdigest()!=got[i]
os.remove(f); print("cubes with a verified line",len(got),"of",len(L),"hash mismatches",bad,"missing",[i for i in range(119) if i not in got])
