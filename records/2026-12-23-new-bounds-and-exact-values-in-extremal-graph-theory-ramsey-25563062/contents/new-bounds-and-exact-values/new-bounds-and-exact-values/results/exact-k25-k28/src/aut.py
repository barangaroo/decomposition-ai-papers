# constructive search: 22-vertex colourings invariant under a permutation with given cycle type
import sys, subprocess, itertools, os, time, random
from enc import Enc, check
CAD='/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/tools/cadical/build/cadical'
n=22
def perm_from_type(cyc):
    # cyc: list of cycle lengths summing to <= n ; rest fixed
    p=list(range(n)); i=0
    for L in cyc:
        for j in range(L): p[i+j]=i+(j+1)%L
        i+=L
    return p
def run(cyc, tl, seed=0, degs=(7,11)):
    p=perm_from_type(cyc)
    import gen2
    e=gen2.build(n,None,lex=False,lemB=(n==22),lemE=(n==22),degrange=degs) if n==22 else Enc(n)
    if n!=22: e.codeg()
    for (u,v) in e.E:
        a,b=p[u],p[v]
        e.cls.append([-e.x(u,v),e.x(a,b)]); e.cls.append([e.x(u,v),-e.x(a,b)])
    if n!=22:
     for v in range(n):  # blue degree in [lo,hi] <=> red degree in [21-hi, 21-lo]
        e.atleast(e.red_nbrs(v),n-1-degs[1]); e.atmost(e.red_nbrs(v),n-1-degs[0])
    fn='/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/cnf/aut%d_%s_s%d.cnf'%(n,'-'.join(map(str,cyc)) or 'id',seed)
    e.write(fn)
    t=time.time()
    try:
        r=subprocess.run(['nice','-n','10',CAD,'-q','--seed=%d'%seed,fn],capture_output=True,text=True,timeout=tl)
        out=r.stdout
    except subprocess.TimeoutExpired:
        return 'TIMEOUT',time.time()-t
    os.remove(fn)
    if 's SATISFIABLE' in out:
        vals=set(int(x) for l in out.splitlines() if l.startswith('v') for x in l.split()[1:])
        red={uv for uv in e.E if e.X[uv] in vals}
        ok=check(n,red,7,4)
        with open('/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/FOUND_%s.txt'%('-'.join(map(str,cyc))),'w') as f:
            f.write('cyc %s ok %s\nred edges %s\n'%(cyc,ok,sorted(red)))
        return 'SAT ok=%s'%ok, time.time()-t
    if 's UNSATISFIABLE' in out: return 'UNSAT', time.time()-t
    return 'UNK', time.time()-t
if __name__=='__main__':
    tl=float(sys.argv[1]); types=[eval(a) for a in sys.argv[2:]]
    for c in types:
        res,t=run(c,tl)
        print(c,res,'%.1f'%t,flush=True)
