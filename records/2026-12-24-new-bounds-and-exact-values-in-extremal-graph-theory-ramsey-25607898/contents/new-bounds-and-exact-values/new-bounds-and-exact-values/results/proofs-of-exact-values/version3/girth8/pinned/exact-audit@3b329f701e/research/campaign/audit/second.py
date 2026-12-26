#!/usr/bin/env python3
"""second.py: refute ex+1 again for each claimed cell with the path-counting cycle encoding and the sides exchanged (root = a column of maximum
degree), using the finished bound table of the first run.  Verified by cake_lpr.  Output second_run.csv."""
import csv,sys,os
import drive
from aenc import *; from bounds import Table; from cells import *
from concurrent.futures import ThreadPoolExecutor
have={(r[0],int(r[1]),int(r[2])) for r in csv.reader(open('second_run.csv'))} if os.path.exists('second_run.csv') else set()
jobs=[]
for fam,C in(('g8',G8),('g10',G10)):
    T=Table(fam)
    for r in csv.DictReader(open(f'cert_{fam}.csv')):
        if r['status']=='UNSAT': T.setcert(int(r['m']),int(r['n']),int(r['E'])-1)
    for (m,n),e in sorted(C.items(),key=lambda x:sum(x[0])):
        if T.U(m,n)==e and (fam,m,n) not in have: jobs.append((fam,m,n,e,T))
def go(j):
    fam,m,n,e,T=j; E=e+1; lim=int(sys.argv[1])
    F,X=encode(fam,n,m,E,T.U,cyc='paths')          # T.U never returns the claimed cell itself: encode asks only for smaller cells
    r=drive.solve(F,lim)
    row=[fam,m,n,E,r['status'],r.get('verdict',''),r['cnf_sha'],r.get('proof_sha',''),r.get('proof_bytes',''),r.get('solve_s','')]
    with drive.CL:
        if r['status']=='UNSAT': open('second_run.csv','a').write(','.join(map(str,row))+'\n')
        print(*row[:5],row[-1],flush=True)
with ThreadPoolExecutor(int(sys.argv[2])) as ex: list(ex.map(go,jobs))
