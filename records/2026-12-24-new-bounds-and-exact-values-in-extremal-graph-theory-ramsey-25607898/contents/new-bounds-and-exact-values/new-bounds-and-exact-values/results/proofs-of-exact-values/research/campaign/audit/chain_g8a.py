"""Chain requested by the coordinator (claude/exact-g8-a): bounds from our own ledger, witnesses, and a second refutation with the path encoding."""
import csv,sys
import drive
from aenc import *; from bounds import Table; from acheck import *; from cells import witness
T=Table('g8')
for r in csv.DictReader(open('cert_g8.csv')):
    if r['status']=='UNSAT': T.setcert(int(r['m']),int(r['n']),int(r['E'])-1)
for m,n,c in((13,17,42),(14,16,43),(14,17,44),(14,18,46),(14,19,48)):
    f=witness('g8',m,n); L=check_matrix(matrix(g6(open(f).read()),m),'g8') if f else None
    F,X=encode('g8',n,m,c+1,T.U,cyc='paths'); r=drive.solve(F,55)
    print((m,n),'claimed',c,'our proved U',T.U(m,n),'direct refutation rows',(m,n) in T.cert,'witness',L,'| second encoding at',c+1,r['status'],r.get('verdict'),r['solve_s'],r['cnf_sha'][:16],flush=True)
