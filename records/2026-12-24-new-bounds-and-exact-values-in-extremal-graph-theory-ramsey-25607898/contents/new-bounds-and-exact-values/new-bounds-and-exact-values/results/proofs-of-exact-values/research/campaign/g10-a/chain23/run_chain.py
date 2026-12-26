#!/usr/bin/env python3
"""(23,29)<=71, (23,30)<=73, (23,31)<=74 by certify2.py covers, WITHOUT ex(23,30)=72.
Assumed inputs come only from inputs.csv (cells g10-theory lists as complete), plus the earlier steps of this chain.
certify2.py is used unchanged: only its source of assumed values and its output folder are replaced here.
Usage: run_chain.py CADICAL CAKE WORK"""
import sys,os,csv
D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.dirname(D))
import rowtypes as R,certify2 as c
c.HERE=D; TOOLS=sys.argv[1:4]
base={(int(r["m"]),int(r["n"])):int(r["ub"]) for r in csv.DictReader(open(os.path.join(D,"inputs.csv")))}
for m,n,ub in ((23,29,71),(23,30,73),(23,31,74)):
    def assume(b=dict(base)):
        R.ASSUMED.clear(); R.ASSUMED.update({k:v for k,v in b.items() if k not in R.CERT})
    R.assume_table=assume
    sys.argv=["certify2.py",str(m),str(n),str(ub)]+TOOLS+["--jobs=2"]
    c.main(); base[m,n]=ub
