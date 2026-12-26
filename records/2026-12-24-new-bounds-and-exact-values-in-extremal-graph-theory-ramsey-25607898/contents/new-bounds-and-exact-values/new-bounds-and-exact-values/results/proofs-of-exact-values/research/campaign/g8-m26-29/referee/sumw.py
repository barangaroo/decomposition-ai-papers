"""Lemma 4(c) checked numerically: lower <= true sum of w <= upper on real graphs; and with the degree-2 losses removed"""
import sys, random
sys.argv=['x','0','0']
import graphs as g, shapes as sh
rng=random.Random(77); n=0; bad=0; noloss_r=noloss_c=0; tight=[]; d2=0
while n<3000:
    rows,N=g.sample(rng,rng.random()<.4); M=len(rows)
    if M<12 or N<12: continue
    cols=[{a for a in range(M) if j in rows[a]} for j in range(N)]
    r2=sum(len(r)==2 for r in rows); c2=sum(len(c)==2 for c in cols); E=sum(map(len,rows)); n+=1; d2+=r2+c2>0
    s,q,*_=g.canon(rows,N,rng,order=False)
    true=sum((len(cols[j])-1)*(len(rows[a])-1) for j in range(N) for a in cols[j])
    base=sh.shape_base(M,N,E,r2,c2,s); 
    if base is None: bad+=1; continue
    lo,up=sh.sum_bounds(M,N,r2,c2,s,base,q); bad+=not lo<=true<=up; tight.append(true-lo)
    kc,kr=sh.max_degree(M,r2,c2),sh.max_degree(N,c2,r2)
    z2=[k for t in s for k in t].count(2)+q.count(2)+(len(s)==2); z=r2-sum(len(t)==1 for t in s)
    noloss_c+=lo+2*z2*(kr-3)>true; noloss_r+=z and lo+2*z*(kc-3)>true
print(n,'graphs,',d2,'with a degree-2 row or column; violations',bad,'; min slack',min(tight),'; would be violated without column loss',noloss_c,', without row loss',noloss_r)
