import sys,time,os,subprocess,csv
from aenc import *; from bounds import Table; from drive import B,TMP
fam,m,n,E=sys.argv[1],*map(int,sys.argv[2:5]); mode=sys.argv[5]; lim=sys.argv[6]; D=int(sys.argv[7])
T=Table(fam)
for r in csv.DictReader(open(f'cert_{fam}.csv')):
    if r['status']=='UNSAT': T.setcert(int(r['m']),int(r['n']),int(r['E'])-1)
if 'T' in mode: m,n=n,m
F,X=encode(fam,m,n,E,T.U,dual='d' in mode,stars=8 if 's' in mode else 0,cyc='paths' if 'p' in mode else 'rowgraph')
for j in range(n): F.add(X[0][j] if j<D else -X[0][j])
p=f'{TMP}/tc_{m}_{n}_{mode}_{D}.cnf'; open(p,'w').write(F.text()); t=time.time()
r=subprocess.run([B+'/cadical','-q','-n','-t',lim,p],stdout=subprocess.DEVNULL); print(m,n,E,mode,'D',D,F.nv,r.returncode,round(time.time()-t,1),flush=True); os.remove(p)
