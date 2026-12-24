"""recube.py FAM m n E LIMIT : finish the cube cover of one cell; cubes already verified are reused by CNF hash (drive.load_old), only missing ones are solved.  Appends the cell row to cert_FAM.csv if complete."""
import sys,csv,drive
from aenc import *; from bounds import Table
fam=sys.argv[1]; m,n,E,to=map(int,sys.argv[2:6]); drive.load_old(f'cubes_{fam}.csv'); T=Table(fam); used=set()
for r in csv.DictReader(open(f'cert_{fam}.csv')):
    k=(int(r['m']),int(r['n']))
    if r['status']=='UNSAT' and k!=(m,n) and k[0]<=m and k[1]<=n: T.setcert(*k,int(r['E'])-1)
def U(a,b):
    assert (a,b)!=(m,n); v=T.U(a,b); used.add((a,b,v)); return v
assert T.U(m,n)>=E; r=drive.cubes(fam,m,n,E,U,to); print(m,n,E,r['status'],r['verdict'],r['solve_s'],r['total_s'],flush=True)
if r['status']=='UNSAT':
    FN=['fam','m','n','E','status','verdict','cnf_sha','proof_sha','proof_bytes','solve_s','total_s','bounds_used']; row=dict(fam=fam,m=m,n=n,E=E,**{k:r.get(k,'') for k in FN[4:-1]},bounds_used=' '.join('%d:%d:%d'%u for u in sorted(used)))
    with open(f'cert_{fam}.csv','a') as f: csv.DictWriter(f,FN).writerow(row)
