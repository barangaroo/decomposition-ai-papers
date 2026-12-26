import sys,csv,bounds,nbhd_lp as L
from run_rooted import pairs,fmt
m,n,e,line=map(int,sys.argv[1:5]); R,C=pairs(m,n,e)[line]; V,K,h,A=L.model(R,C,m,n,e)
nm={(('row','col')[v[0]],v[1],fmt(v[2])):i for i,v in enumerate(V) if v[0]!='slack'}; A=A.tocsc(); zero=set()
for r in csv.DictReader(open('ad_%d_%d_%d.csv'%(m,n,e))):
    if int(r['pair'])==line and r['verdict']=='s VERIFIED UNSAT': zero.add(nm[r['side'],int(r['D']),r['type']])
s=len(zero); ch=True
while ch:
    ch=False
    for q,i in nm.items():
        if i in zero: continue
        if L.farkas(V,K,h-A[:,[i]].toarray().ravel(),A,zero) is not None: zero.add(i); ch=True
print('line',line,'types',len(nm),'SAT-refuted',s,'with LP',len(zero),'live',len(nm)-len(zero))
from collections import Counter
print(Counter(q[:2] for q,i in nm.items() if i not in zero))
for q,i in sorted(nm.items()):
    if i not in zero: print(*q)
