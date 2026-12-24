import csv,glob,re,os,subprocess,sys
from aenc import *; from bounds import Table; from acheck import *; from cells import *; from drive import B,TMP
fam=sys.argv[1]; T=Table(fam); n_=bad=0
for r in csv.DictReader(open(f'cert_{fam}.csv')):
    if r['status']=='UNSAT': T.setcert(int(r['m']),int(r['n']),int(r['E'])-1)
for f in sorted(glob.glob(os.path.dirname(witness(fam,12,15))+'/*.g6')):
    m,n,e=map(int,re.search(r'_m(\d+)_n(\d+)_e(\d+)',f).groups())
    if m+n>30: continue
    M=canonical(matrix(g6(open(f).read()),m)); D=sum(M[0]); c=(D,)+tuple(sum(r[j] for r in M) for j in range(D))
    ok=cube_list(m,n,e,T.U).count(c)==1 and counting_feasible(m,n,e,T.U,c); F,X=encode(fam,m,n,e,T.U); apply_cube(F,X,c); root_choice(F,X,c)
    for i,row in enumerate(M):
        for j,v in enumerate(row): F.add(X[i][j] if v else -X[i][j])
    p=f'{TMP}/ct_{fam}.cnf'; open(p,'w').write(F.text()); rc=subprocess.run([B+'/cadical','-q','-n',p],stdout=subprocess.DEVNULL).returncode
    n_+=1
    if not ok or rc!=10: bad+=1; print('FAIL',f,c,ok,rc)
print(fam,'cube tests',n_,'bad',bad)
