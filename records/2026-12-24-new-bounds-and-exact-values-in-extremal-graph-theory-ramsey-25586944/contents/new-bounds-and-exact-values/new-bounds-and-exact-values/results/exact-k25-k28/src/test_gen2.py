import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
# validate gen2 encoding on n=21 with the circulant solution: CNF + unit clauses fixing x must be SAT
import gen2, subprocess
from enc import check
n=21; S={1,3,4,5,6,9,12,15,16,17,18,20}  # red connection set (red codeg<=7)
red={(u,v) for u in range(n) for v in range(u+1,n) if (v-u)%n in S}
assert check(n,red,7,4)
e=gen2.build(n,None,lex=False,lemB=True,lemE=False,degrange=(8,8))
units=[[e.X[uv] if uv in red else -e.X[uv]] for uv in e.E]
e.write('/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/cnf/t21.cnf',units)
r=subprocess.run(['/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/tools/cadical/build/cadical','-q','/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/cnf/t21.cnf'],capture_output=True,text=True)
print(r.stdout.splitlines()[0])
