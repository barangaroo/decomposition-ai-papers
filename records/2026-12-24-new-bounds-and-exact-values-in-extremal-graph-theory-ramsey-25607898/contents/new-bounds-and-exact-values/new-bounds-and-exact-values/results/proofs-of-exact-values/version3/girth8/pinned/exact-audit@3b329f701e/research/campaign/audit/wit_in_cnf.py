"""Soundness test of every symmetry/deletion clause: each checked witness, relabelled by canonical(), must satisfy the CNF built at
its own edge count with the final proved table U (all its X-variables are fixed by units; the CNF must stay SAT)."""
import csv,glob,re,sys,subprocess,os
from aenc import *; from bounds import Table; from acheck import *; from cells import *; from drive import B,TMP
fam=sys.argv[1]; T=Table(fam); bad=n_=0
for r in csv.DictReader(open(f'cert_{fam}.csv')):
    if r['status']=='UNSAT': T.setcert(int(r['m']),int(r['n']),int(r['E'])-1)
import glob
for f in sorted(glob.glob(os.path.dirname(witness(fam,12,15))+'/*.g6')):
    m,n,e=map(int,re.search(r'_m(\d+)_n(\d+)_e(\d+)',f).groups())
    if m+n>int(sys.argv[2]): continue
    if e>T.U(m,n): print('CONTRADICTION: witness above proved bound',f); bad+=1; continue
    for tr in (0,1):
        M=matrix(g6(open(f).read()),m)
        if tr: M=[list(c) for c in zip(*M)]
        M=canonical(M); F,X=encode(fam,len(M),len(M[0]),e,T.U)
        for i,row in enumerate(M):
            for j,v in enumerate(row): F.add(X[i][j] if v else -X[i][j])
        p=f'{TMP}/w_{fam}.cnf'; open(p,'w').write(F.text())
        rc=subprocess.run([B+'/cadical','-q','-n',p],stdout=subprocess.DEVNULL).returncode; n_+=1
        if rc!=10: bad+=1; print('FAIL',f,tr,rc)
print(fam,'witness-in-CNF tests',n_,'bad',bad)
