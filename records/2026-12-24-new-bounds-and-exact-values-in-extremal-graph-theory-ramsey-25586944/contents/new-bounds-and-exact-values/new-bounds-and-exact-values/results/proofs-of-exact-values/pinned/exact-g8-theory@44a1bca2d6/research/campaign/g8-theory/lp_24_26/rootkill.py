"""rootkill.py m n e line side D budget jobs [rev]: refute the live root types of one degree class (that class is non-empty, so this refutes the pair)."""
import sys,os,csv,tempfile,bounds,nbhd_lp as L
from multiprocessing import Pool
from run_rooted import pairs,fmt,run
from adaptive import append
m,n,e,line=map(int,sys.argv[1:5]); side=sys.argv[5]; D,B,J=map(int,sys.argv[6:9]); live=[l.split()[2:] for l in open(sys.argv[9]) if l.startswith('%s %d '%(side,D))]; live={' '.join(x) for x in live}
R,C=pairs(m,n,e)[line]; V,*_=L.model(R,C,m,n,e); rq=bounds.table(m,n,e); rt=[list(x) for x in zip(*rq)]; s=0 if side=='row' else 1
led='ad_%d_%d_%d.csv'%(m,n,e); T=[v[2] for v in V if v[0]==s and v[1]==D and fmt(v[2]) in live]; assert len(T)==len(live)
T.sort(key=lambda ty: -sum(k-1 for k,_ in ty))
def go(ty):
    q=(line,'row',D,R,C,ty,rq) if s==0 else (line,'col',D,C,R,ty,rt); r=run((q,os.environ['SCR'],B,'b'))
    if r[7]=='s VERIFIED UNSAT': append(led,','.join(map(str,r)))
    print(line,r[2],fmt(ty),r[7],r[8],flush=True)
with Pool(J) as p: list(p.imap_unordered(go,T,chunksize=1))
print('end')
