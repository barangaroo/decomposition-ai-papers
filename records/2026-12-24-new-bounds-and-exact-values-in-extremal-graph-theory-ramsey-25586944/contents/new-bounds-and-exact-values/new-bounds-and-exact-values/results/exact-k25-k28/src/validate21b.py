import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
# Validate encodings on n=21 (solutions exist): pipelines gen3 / gen4 with G[N(0)] fixed, lex on M,
# Lemma B, Lemma D(exact caps) -> must be SAT.
import subprocess, sys
from enc import check
import gen_max, gen3, gen4
CAD='/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/tools/cadical/build/cadical'
n=21
def solve(e, extra=[], fn='/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/cnf/v21b.cnf', seed=0, tl=300):
    e.write(fn,extra)
    try: out=subprocess.run(['nice','-n','10',CAD,'-q','--seed=%d'%seed,fn],capture_output=True,text=True,timeout=tl).stdout
    except subprocess.TimeoutExpired: return 'TO'
    if 's SATISFIABLE' not in out: return None
    vals=set(int(x) for l in out.splitlines() if l.startswith('v') for x in l.split()[1:])
    return {uv for uv in e.E if e.X[uv] in vals}
def degs(red): return [20-sum(1 for w in range(n) if w!=v and (min(v,w),max(v,w)) in red) for v in range(n)]
sols=[]
S={1,3,4,5,6,9,12,15,16,17,18,20}
isr=lambda u,v:((v-u)%n in S)
N=[w for w in range(1,n) if not isr(0,w)]; M=[w for w in range(1,n) if isr(0,w)]; perm=[0]+N+M
sols.append((8,{(i,j) for i in range(n) for j in range(i+1,n) if isr(perm[i],perm[j])}))
r=solve(gen_max.build(n,9),tl=200)
if r and r!='TO': sols.append((9,r))
print('have',len(sols),'solutions',flush=True)
for D,red in sols:
    assert check(n,red,7,4)
    dg=degs(red); assert dg[0]==D==max(dg) and all((0,w) not in red for w in range(1,D+1))
    Es=[(i-1,j-1) for i in range(1,D+1) for j in range(i+1,D+1) if (i,j) not in red]
    for name,mod in (('gen3',gen3),('gen4',gen4)):
        if name=='gen3': e=gen3.build(n,D,degrange=(min(dg),max(dg)),lexN=False,lemE=False)
        else: e=gen4.build(n,D,degrange=(min(dg),max(dg)),lexN=False,lemE=False)
        units=[[-e.x(i+1,j+1)] if (i,j) in Es else [e.x(i+1,j+1)] for i in range(D) for j in range(i+1,D)]
        r=solve(e,units)
        print('D',D,'degs',sorted(dg),name,'->', 'TIMEOUT' if r=='TO' else ('SAT check=%s'%check(n,r,7,4) if r else 'UNSAT'),flush=True)
        # also the unrestricted-lex variant with N lex on (no fixed N)
        e=(gen4.build(n,D,degrange=(min(dg),max(dg)),lexN=True,lemE=False))
        if name=='gen4':
            r=solve(e)
            print('   gen4 lexN no-fixed ->','TIMEOUT' if r=='TO' else ('SAT' if r else 'UNSAT'),flush=True)
