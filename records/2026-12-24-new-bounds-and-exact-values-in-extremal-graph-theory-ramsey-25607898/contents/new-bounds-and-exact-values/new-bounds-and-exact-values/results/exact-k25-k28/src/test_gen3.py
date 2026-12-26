import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import gen3, subprocess
from enc import check
n=21; S={1,3,4,5,6,9,12,15,16,17,18,20}
redc={(u,v) for u in range(n) for v in range(u+1,n) if (v-u)%n in S}
isred=lambda u,v: (min(u,v),max(u,v)) in redc
N=[w for w in range(1,n) if not isred(0,w)]; M=[w for w in range(1,n) if isred(0,w)]
perm=[0]+N+M   # new label i -> old perm[i]
red={(i,j) for i in range(n) for j in range(i+1,n) if isred(perm[i],perm[j])}
assert check(n,red,7,4)
e=gen3.build(n,len(N),degrange=(8,8),lex=False,lemE=False)
units=[[e.X[uv] if uv in red else -e.X[uv]] for uv in e.E]
fn='/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/cnf/t21g3.cnf'
e.write(fn,units)
r=subprocess.run(['/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/tools/cadical/build/cadical','-q',fn],capture_output=True,text=True)
print(r.stdout.splitlines()[0])
