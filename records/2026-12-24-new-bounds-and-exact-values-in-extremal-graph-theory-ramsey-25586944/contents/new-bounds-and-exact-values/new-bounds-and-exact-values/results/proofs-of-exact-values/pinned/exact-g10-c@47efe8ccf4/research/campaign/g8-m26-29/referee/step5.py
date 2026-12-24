"""graphs near the step-5 cell: r2=0, c2=1, M in 24..28, N in 27..32, half with a real degree-2 column"""
import sys, random, collections
sys.argv=['x','0','0']
import graphs as g, ref_enum as R
rng=random.Random(5); st=collections.Counter(); two=0; n=0; mx=collections.defaultdict(int)
while n<60:
    rows,N=g.sample(rng,True); M=len(rows)
    if not(24<=M<=28 and 27<=N<=32): continue
    cols=[{a for a in range(M) if j in rows[a]} for j in range(N)]
    if min(map(len,rows))<3 or sum(len(c)==2 for c in cols)>1: continue
    lc=sum(len(c)==2 for c in cols)
    if not lc and n-two>=30: continue
    E=sum(map(len,rows)); job=(M,N,E,0,1); c=g.canon(rows,N,rng); n+=1; two+=lc; mx[M,N]=max(mx[M,N],E)
    b=g.sh.shape_base(M,N,E,0,1,c[0])
    ok=(R.in_list(*job,*c[:2]), b is not None and g.sh.sizes_ok(M,N,0,1,c[0],b,c[1]) and c[0] in g.shapeset(M,N,0,1), g.accepts(rows,N,job,*c[:4],True))
    st[ok]+=1
print(n,'graphs',two,'with a degree-2 column; (referee list, their list, CNF):',dict(st)); print(dict(mx))
