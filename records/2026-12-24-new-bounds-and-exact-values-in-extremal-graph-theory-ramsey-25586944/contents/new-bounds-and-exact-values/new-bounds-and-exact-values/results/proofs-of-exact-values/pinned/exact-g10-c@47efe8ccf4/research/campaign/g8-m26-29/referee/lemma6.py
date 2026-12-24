"""uncommitted Lemma 6 split: in the referee's maximal labelling the first leaf row must match exactly one listed count vector"""
import sys, random
sys.argv=['x','0','0']
import graphs as g, ref_enum as R
er=g.er; rng=random.Random(6); n=0; bad=0
while n<1500:
    rows,N=g.sample(rng,rng.random()<.5); M=len(rows)
    if M<12 or N<12: continue
    r2=sum(len(r)==2 for r in rows); c2=sum(sum(j in r for r in rows)==2 for j in range(N)); n+=1
    s,q,ro,co,_=g.canon(rows,N,rng); free=co[N-len(q):]; leaf=rows[ro[len(s)]]; bits=[j in leaf for j in free]
    hits=0
    for t in er.split_rows(N,r2,c2,s,q):
        want=[]
        for k,u in zip(sorted(set(q),reverse=True),t): want+=[True]*u+[False]*(q.count(k)-u)
        hits+=want==bits
    bad+=hits!=1
print(n,'graphs, not in exactly one sub-case:',bad)
