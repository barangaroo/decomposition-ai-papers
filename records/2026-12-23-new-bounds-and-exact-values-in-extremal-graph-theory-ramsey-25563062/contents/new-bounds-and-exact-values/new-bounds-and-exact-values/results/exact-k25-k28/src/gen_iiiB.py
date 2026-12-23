# case iii-B: degrees in {9,10}, max 10, no blue edge joins two degree-10 vertices. vertex 0 degree 10 (max).
import gen4
from pysat.card import CardEnc, EncType
n=22; D=10
e=gen4.build(n,D,(9,10),lexN=True)
for u in range(n):
    for v in range(u+1,n):
        e.cls.append([-e.ge(u,10),-e.ge(v,10),e.x(u,v)])
N=range(1,D+1); M=range(D+1,n)
e.cls+=CardEnc.atleast([-e.x(y,x) for y in M for x in N],40,vpool=e.pool,encoding=EncType.totalizer).clauses
e.cls+=CardEnc.atleast([-e.x(a,b) for a in N for b in N if a<b],18,vpool=e.pool,encoding=EncType.totalizer).clauses
e.cls+=CardEnc.atmost([e.ge(v,10) for v in range(n)],6,vpool=e.pool,encoding=EncType.totalizer).clauses
e.write('/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/cnf/iiiB.cnf'); print(e.pool.top,len(e.cls))
