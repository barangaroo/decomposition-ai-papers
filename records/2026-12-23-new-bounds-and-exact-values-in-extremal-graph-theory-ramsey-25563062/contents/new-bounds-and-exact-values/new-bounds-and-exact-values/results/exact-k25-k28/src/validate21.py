import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
# Validate encodings (Lemma B, Lemma D, lex in M, fixed G[N]) on n=21 where solutions exist.
import subprocess, itertools, networkx as nx, random
from enc import check
import gen_max, gen3
CAD='/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/tools/cadical/build/cadical'
n=21
def solve(e, extra=[] , fn='/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/cnf/v21.cnf', seed=0):
    e.write(fn,extra)
    out=subprocess.run([CAD,'-q','--seed=%d'%seed,fn],capture_output=True,text=True,timeout=600).stdout
    if 's SATISFIABLE' not in out: return None
    vals=set(int(x) for l in out.splitlines() if l.startswith('v') for x in l.split()[1:])
    return {uv for uv in e.E if e.X[uv] in vals}
sols=[]
for D in (8,9):
  for seed in range(3):
    e=gen_max.build(n,D)
    red=solve(e,seed=seed)
    if red is None: print('D',D,'seed',seed,'no sol'); continue
    assert check(n,red,7,4)
    sols.append((D,red)); print('D',D,'found sol, degrees',sorted(20-sum(1 for w in range(n) if w!=v and (min(v,w),max(v,w)) in red) for v in range(n)))
for D,red in sols:
    # G[N(0)]
    N=list(range(1,D+1))
    Es=[(i-1,j-1) for i in N for j in N if i<j and (i,j) not in red]
    degs=[20-sum(1 for w in range(n) if w!=v and (min(v,w),max(v,w)) in red) for v in range(n)]
    e=gen3.build(n,D,degrange=(min(degs),max(degs)),lexN=False,lemE=False)
    units=[]
    for i in range(D):
        for j in range(i+1,D):
            units.append([-e.x(i+1,j+1)] if (i,j) in Es else [e.x(i+1,j+1)])
    r=solve(e,units)
    print('D',D,'pipeline with fixed G[N], lex on M, lemmas B,D ->', 'SAT' if r else 'UNSAT', (check(n,r,7,4) if r else ''))
