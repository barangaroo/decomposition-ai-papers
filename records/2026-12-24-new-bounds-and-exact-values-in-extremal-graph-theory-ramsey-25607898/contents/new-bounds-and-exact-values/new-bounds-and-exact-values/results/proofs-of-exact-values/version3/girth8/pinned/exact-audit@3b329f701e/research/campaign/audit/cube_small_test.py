"""cubes() on small cells with known (exhaustively checked) values: must say UNSAT at ex+1 and SAT at ex."""
import os,sys
import drive,csv
from bounds import Table
from cells import *
for fam,L in(('g8',[(6,7,14),(7,8,17),(8,9,20),(8,11,23)]),('g10',[(8,9,18),(9,11,22),(10,13,26)])):
    T=Table(fam)
    for r in csv.DictReader(open(f'cert_{fam}.csv')):
        if r['status']=='UNSAT': T.setcert(int(r['m']),int(r['n']),int(r['E'])-1)
    for m,n,e in L: print(fam,m,n,[drive.cubes(fam,m,n,x,T.U,60)['status'] for x in(e,e+1)],flush=True)
