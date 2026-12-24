import sys,time,os,subprocess
from aenc import *; from bounds import Table; from drive import B,TMP
import csv
fam,m,n,E=sys.argv[1],*map(int,sys.argv[2:5]); mode=sys.argv[5]; lim=sys.argv[6]
T=Table(fam)
for r in csv.DictReader(open(f'cert_{fam}.csv')):
    if r['status']=='UNSAT': T.setcert(int(r['m']),int(r['n']),int(r['E'])-1)
U=T.U
if 'T' in mode: F,X=encode(fam,n,m,E,lambda a,b:U(a,b),dual='d' in mode,stars=8 if 's' in mode else 0,cyc='paths' if 'p' in mode else 'rowgraph')
else: F,X=encode(fam,m,n,E,U,dual='d' in mode,stars=8 if 's' in mode else 0,cyc='paths' if 'p' in mode else 'rowgraph')
p=f'{TMP}/tune_{m}_{n}_{E}_{mode}.cnf'; open(p,'w').write(F.text()); t=time.time()
r=subprocess.run([B+'/cadical','-q','-n','-t',lim,p]); print(m,n,E,mode,F.nv,len(F.cl),r.returncode,round(time.time()-t,1),'U',T.U(m,n)); os.remove(p)
