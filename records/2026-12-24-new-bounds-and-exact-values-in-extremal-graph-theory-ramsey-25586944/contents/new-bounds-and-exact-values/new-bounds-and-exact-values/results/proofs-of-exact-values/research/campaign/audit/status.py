import csv
from bounds import Table
from cells import *
for fam,C in(('g8',G8),('g10',G10)):
    T=Table(fam)
    for r in csv.DictReader(open(f'cert_{fam}.csv')):
        if r['status']=='UNSAT': T.setcert(int(r['m']),int(r['n']),int(r['E'])-1)
    print(fam,'done',sum(T.U(*k)==C[k] for k in C),'of',len(C),'open',[(k,C[k],T.U(*k)) for k in sorted(C,key=sum) if T.U(*k)!=C[k]])
