# live26.py line : zar's LP for pair `line` of (26,30)@96, with types already refuted by SAT (zar ledger + enc4 rows) set to 0, then LP steps to a fixed point
import sys,csv,time; sys.path.insert(0,'.'); import bounds,nbhd_lp as L
from collections import Counter
from run_rooted import pairs,fmt
line=int(sys.argv[1]); m,n,e=26,30,96; R,C=pairs(m,n,e)[line]; V,K,h,A=L.model(R,C,m,n,e)
nm={(('row','col')[v[0]],v[1],fmt(v[2])):i for i,v in enumerate(V) if v[0]!='slack'}; A=A.tocsc(); zero=set()
for r in csv.DictReader(open('ad_26_30_96.csv')):
    if int(r['pair'])==line and r['verdict']=='s VERIFIED UNSAT': zero.add(nm[r['side'],int(r['D']),r['type']])
a=len(zero); c=Counter(R); name=','.join('%dx%d'%(d,c[d]) for d in sorted(c,reverse=True))+'@6'; b=0; lost=0
for r in csv.DictReader(open('/home/user/decomposition.ai/research/campaign/g8-e/col4/run_26_30.csv')):
    if r['pair']!=name or r['verdict']!='s VERIFIED UNSAT': continue
    ty=sorted((int(x.split('.')[0]),tuple([3]*(int(x.split('.')[0])-1-int(x.split('.')[1]))+[4]*int(x.split('.')[1]))) for x in r['type'].split()); k=('col',4,fmt(ty))
    if k in nm: b+=nm[k] not in zero; zero.add(nm[k])
    else: lost+=1
t=time.time(); ch=True
while ch:
    ch=False
    for q,i in nm.items():
        if i in zero: continue
        if L.farkas(V,K,h-A[:,[i]].toarray().ravel(),A,zero) is not None: zero.add(i); ch=True
    if time.time()-t>80: print('time limit, not a fixed point'); break
print('pair',line,name,'types',len(nm),'zar-SAT',a,'enc4 new',b,'not in LP list',lost,'live',len(nm)-len(zero),dict(Counter(q[:2] for q,i in nm.items() if i not in zero)),round(time.time()-t),'s')
with open('/tmp/claude-0/s/346483691501/scratchpad/live_%d.txt'%line,'w') as f:
    for q,i in sorted(nm.items()):
        if i not in zero: f.write('%s %d %s\n'%q)
