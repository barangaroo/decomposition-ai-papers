# sanity of local identities + step(2) counts on random linear systems with 26 points, 32 blocks, sizes<=6
import random
from itertools import combinations
random.seed(1);C2=lambda a:a*(a-1)//2
for _ in range(300):
    cov=set();bl=[]
    for i in range(32):
        k=random.choice([0,1,2,3,4,5,6,6,6]);b=[];P=list(range(26));random.shuffle(P)
        for p in P:
            if len(b)<k and all(frozenset((p,q)) not in cov for q in b): b.append(p)
        bl.append(set(b));cov|={frozenset(c) for c in combinations(b,2)}
    e=sum(map(len,bl));D=325-len(cov);d=[sum(p in b for b in bl) for p in range(26)]
    u=[sum(p!=q and frozenset((p,q)) not in cov for q in range(26)) for p in range(26)]
    H=sum((len(b)-4)*(len(b)-5)//2 for b in bl)
    assert 4*e-320+H+D==325
    for p in range(26):
        t=sum(p in b and len(b)==6 for b in bl);w=sum(5-len(b) for b in bl if p in b and len(b)<5)
        assert w==4*d[p]-25+u[p]+t
    for i,B in enumerate(bl):
        if len(B)!=6: continue
        for p in set(range(26))-B:
            miss=sum(p in K and not K&B for K in bl); ub=sum(frozenset((p,q)) not in cov for q in B)
            assert miss==d[p]-6+ub
print("identities ok")
