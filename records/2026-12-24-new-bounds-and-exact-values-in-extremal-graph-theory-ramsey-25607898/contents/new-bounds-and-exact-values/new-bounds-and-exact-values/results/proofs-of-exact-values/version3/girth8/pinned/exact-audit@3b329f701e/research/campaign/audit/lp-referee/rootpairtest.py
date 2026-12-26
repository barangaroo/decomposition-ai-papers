"""rootpairtest.py DIR SEED COUNT : more controls for g10-c's rootpair.py (47efe8c).  Real graphs in the labelling of Lemma 5 (their canonical/improve).
Accepted: whole case and, at every split level, the graph's own sub-case.  Rejected, for every graph with a row of degree 4 or more: the same CNF when the degree list allows one row of degree >= t fewer
(t = largest degree with a non-root row), unsplit and at the deepest level; and every other sub-case tried at each level.  Also: own count of the sub-cases at each level by brute force over row patterns."""
import sys,random,itertools,tempfile
sys.path.insert(0,sys.argv[1]); seed,cnt=int(sys.argv[2]),int(sys.argv[3]); sys.argv=sys.argv[:1]
import rootpair as RP, validate as V
from pysat.formula import CNF
from pysat.solvers import Cadical153
rng=random.Random(seed); st=dict(graphs=0,case_listed=0,accepted=0,controls=0,controls_rejected=0,levels=0,wrong_subcases=0,wrong_rejected=0,counts_equal=0)
while st['graphs']<cnt:
    m,n,cols,lr,lc=V.random_graph(rng)
    if lr or lc or min(m,n)<14 or m>24: continue
    e=sum(map(len,cols)); deg=[sum(a in c for c in cols) for a in range(m)]; R=sorted(deg); C=sorted(map(len,cols)); s,q,ro,co=V.canonical(m,n,cols); st['graphs']+=1; st['case_listed']+=(s,q) in RP.case_list(m,n,e,R,C)
    ro,co=V.improve(m,n,cols,s,q,ro,co); ass=[(i*n+j+1)*(1 if ro[i] in cols[co[j]] else -1) for i in range(m) for j in range(n)]
    def sat(R,sp=()):
        with tempfile.NamedTemporaryFile(suffix='.cnf') as f:
            RP.write(m,n,e,R,(s,q),f.name,sp)
            with Cadical153(bootstrap_with=CNF(from_file=f.name).clauses) as Z: return Z.solve(assumptions=ass)
    st['accepted']+=sat(R); outer=[deg[a] for a in ro[len(s):]]; t=max(outer); low=None
    if t>=4: low=sorted([t-1 if i==R.index(t) else d for i,d in enumerate(R)]); st['controls']+=1; st['controls_rejected']+=not sat(low)
    free=RP.er.layout(s)[3]; sp=()
    while (ch:=RP.children(R,(s,q),sp)) is not None:
        a=ro[len(s)+len(sp)]; j=free; v=[]; cl=RP.classes(q)
        for _,k in cl: v.append(sum(a in cols[co[i]] for i in range(j,j+k))); j+=k
        left=[k-sum(u[i] for u in sp) for i,(_,k) in enumerate(cl)]; own={w for w in itertools.product(*[range(x+1) for x in left]) if 3<=sum(w)+1<=max(R)}; st['counts_equal']+=own=={c[-1] for c in ch} and len(own)==len(ch); st['levels']+=1
        for w in rng.sample(ch,min(3,len(ch))):
            if w[-1]!=tuple(v): st['wrong_subcases']+=1; st['wrong_rejected']+=not sat(R,w)
        assert sp+(tuple(v),) in ch; sp+=(tuple(v),); st['accepted']+=sat(R,sp)
    if low and sp and max(low)>=max(R)-0: st['controls']+=1; st['controls_rejected']+=not sat(low,sp)
print('seed',seed,st,'expected accepted',st['graphs']+st['levels'])
