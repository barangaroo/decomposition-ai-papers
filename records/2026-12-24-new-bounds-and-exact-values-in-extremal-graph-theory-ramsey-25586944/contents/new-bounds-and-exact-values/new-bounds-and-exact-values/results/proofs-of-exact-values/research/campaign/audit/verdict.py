"""verdict.py : table of the 41 values from the ledgers of this folder -> VERDICT.md"""
import csv,glob,acheck
from bounds import Table
from cells import *
out=[]; bad=0
for fam,C,pre in (('g8',G8,'bipartite-girth8-rect/certs/b46'),('g10',G10,'bipartite-girth10-rect/certs/b468')):
    T=Table(fam); row={}; lp={}; sec=set()
    for r in csv.DictReader(open(f'cert_{fam}.csv')):
        if r['status']=='UNSAT': k=(int(r['m']),int(r['n'])); T.setcert(*k,int(r['E'])-1); row[k,int(r['E'])]=r['verdict']
    if fam=='g10':
        for r in csv.DictReader(open('g10-referee/ownlp.csv')): k=(int(r['m']),int(r['n'])); T.setcert(*k,int(r['e'])-1) if int(r['e'])-1<T.U(*k) else None; lp[k,int(r['e'])]=1
    for l in csv.reader(open('second_run.csv')):
        if l[0]==fam and l[4]=='UNSAT' and l[5]=='s VERIFIED UNSAT': sec.add((int(l[1]),int(l[2]),int(l[3])))
    for k in sorted(C,key=lambda k:(sum(k),k)):
        v=C[k]; m,n=k; f=glob.glob(f'../../results/{pre}_m{m}_n{n}_e{v}.g6'); w=bool(f) and acheck.check_matrix(acheck.matrix(acheck.g6(open(f[0]).read()),m),fam)==v
        if (k,v+1) in row: how='own CNF, '+('case split, ' if 'x' in row[k,v+1] else '')+'cake_lpr'
        elif (k,v+1) in lp: how='own exact LP certificate, no SAT' if k!=(20,29) else 'deletion of a column from (20,28) <= 64, which has an own LP certificate'
        else: how='deletion from own bounds'
        ok=w and T.U(*k)==v; bad+=not ok; out.append((fam,m,n,v,'yes' if w else 'NO',how,'yes' if (m,n,v+1) in sec else 'no','PASS' if ok else 'OPEN'))
s='| family | m | n | value | graph checked | upper bound re-proved by | second own encoding | verdict |\n|---|---|---|---|---|---|---|---|\n'+''.join('| '+' | '.join(map(str,r))+' |\n' for r in out)
open('verdict_table.txt','w').write(s); print(s); print('not passed',bad,'; rows',len(out))
from collections import Counter; print(Counter((r[0],r[5]) for r in out)); print(Counter((r[0],r[6]) for r in out))
