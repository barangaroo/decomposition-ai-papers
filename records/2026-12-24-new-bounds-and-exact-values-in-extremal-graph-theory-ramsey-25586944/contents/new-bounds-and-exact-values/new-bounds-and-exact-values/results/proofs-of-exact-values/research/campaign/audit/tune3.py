import sys,time,os,subprocess,csv
from aenc import *; from bounds import Table; from drive import B,TMP
fam,m,n,E=sys.argv[1],*map(int,sys.argv[2:5]); cube=tuple(map(int,sys.argv[5].split('-'))); a0,a1=map(int,sys.argv[6].split('-')); lim=sys.argv[7]; st=int(sys.argv[8]) if len(sys.argv)>8 else 0
T=Table(fam)
for r in csv.DictReader(open(f'cert_{fam}.csv')):
    if r['status']=='UNSAT': T.setcert(int(r['m']),int(r['n']),int(r['E'])-1)
F,X=encode(fam,m,n,E,T.U,stars=st); apply_cube(F,X,cube); root_choice(F,X,cube); D=cube[0]
c=count_bits(F,[F.rows[r].ge(D) for r in range(m)],a0,a1)
p=f'{TMP}/t3_{m}_{n}_{sys.argv[5]}_{sys.argv[6]}_{st}.cnf'; open(p,'w').write(F.text()); t=time.time()
r=subprocess.run([B+'/cadical','-q','-n','-t',lim,p],stdout=subprocess.DEVNULL); print(m,n,E,cube,'a',a0,a1,'stars',st,r.returncode,round(time.time()-t,1),flush=True); os.remove(p)
