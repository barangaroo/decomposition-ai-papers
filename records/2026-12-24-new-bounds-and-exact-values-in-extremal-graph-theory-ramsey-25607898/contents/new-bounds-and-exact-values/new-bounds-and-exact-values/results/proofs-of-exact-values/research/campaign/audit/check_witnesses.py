import glob,re,os
from acheck import *; from cells import *
for fam,C in(('g8',G8),('g10',G10)):
    print(fam,len(C))
    for (m,n),ex in sorted(C.items()):
        f=witness(fam,m,n); A=g6(open(f).read()); e=sum(map(len,A))//2; g=girth(A); M=matrix(A,m)
        ok=len(A)==m+n and e==ex and g>=(8 if fam=='g8' else 10) and M is not None and len(M)==m and check_matrix(M,fam)==ex
        print(fam,m,n,ex,'girth',g,'OK' if ok else 'FAIL')
    bad=0;fs=[]
    for f in glob.glob(os.path.dirname(witness(fam,*next(iter(C))))+'/*.g6'):
        q=re.search(r'_m(\d+)_n(\d+)_e(\d+)',f)
        if not q: print('unparsed name',f); continue
        m,n,e=map(int,q.groups()); A=g6(open(f).read()); M=matrix(A,m); fs.append(f)
        if not(len(A)==m+n and M and check_matrix(M,fam)==e): bad+=1; print('BAD',f)
    print(fam,'all certs',len(fs),'bad',bad)
# R(C4,K1,102)
L=open(R+'/exact-c4-star-102/witness_N112_delta10.txt').read().split('\n'); print(L[:3])
