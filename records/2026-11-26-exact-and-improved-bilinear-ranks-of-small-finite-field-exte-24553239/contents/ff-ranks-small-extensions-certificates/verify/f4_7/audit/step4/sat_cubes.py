# [package copy] Edited: the drat-trim binary is taken from env DRAT_TRIM (default: drat-trim on PATH).
# Requires PySAT (python-sat, CaDiCaL 1.9.5 backend "cadical195") and drat-trim.
# Certified SAT method (definitional encoding, no symmetry breaking, no lemma).
# The search space S_n is split into the n(n-1) disjoint cubes {pi(0)=r, pi(1)=s}, r != s, which cover S_n.
# Per cube: CNF = base MI/permutation CNF + units x(0,r), x(1,s); enumerate all models (blocking clause
# per model), then the final UNSAT is logged as a DRAT proof and checked with drat-trim against the cube CNF
# that includes the blocking clauses. Result: certified exact list of MI permutations of the pair.
# Usage: sat_cubes.py classes.txt k a b outdir [stride offset]
import sys, os, subprocess, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from expand_verify import load_codes, supports
codes=load_codes(sys.argv[1],int(sys.argv[2])); a=int(sys.argv[3]); b=int(sys.argv[4]); out=sys.argv[5]
stride=int(sys.argv[6]) if len(sys.argv)>6 else 1; off=int(sys.argv[7]) if len(sys.argv)>7 else 0
DRAT=os.environ.get('DRAT_TRIM','drat-trim')   # [package edit] was a hard-coded absolute path to drat-trim
os.makedirs(out,exist_ok=True)
n=len(codes[0][0]); Sa=supports(codes[a]); Sb=supports(codes[b])
x=lambda i,j: i*n+j+1
base=[]
for i in range(n):
    for lits in ([x(i,j) for j in range(n)], [x(j,i) for j in range(n)]):
        base+=CardEnc.equals(lits=lits,bound=1,top_id=n*n,encoding=EncType.pairwise).clauses
for A in Sa:
    Ael=[j for j in range(n) if A>>j&1]
    for B in Sb:
        if len(Ael)+bin(B).count('1')<=n:   # only weight pairs that can be disjoint
            base.append([x(i,j) for i in range(n) if B>>i&1 for j in Ael])
cubes=[(r,s) for r in range(n) for s in range(n) if r!=s][off::stride]
tot=0; log=open(f"{out}/cubes_{a}{b}_{off}.log",'w'); solf=open(f"{out}/sol_{a}{b}_{off}.txt",'w')
for (r,s) in cubes:
    t=time.time()
    cnf=base+[[x(0,r)],[x(1,s)]]
    S=Solver(name='cadical195',bootstrap_with=cnf,with_proof=True); found=[]
    while S.solve():
        m=S.get_model(); pi=[next(j for j in range(n) if m[x(i,j)-1]>0) for i in range(n)]
        found.append(pi); bl=[-x(i,pi[i]) for i in range(n)]; S.add_clause(bl); cnf.append(bl)
    pf=f"{out}/c_{a}{b}_{r}_{s}"
    with open(pf+'.cnf','w') as f:
        f.write(f"p cnf {n*n} {len(cnf)}\n"); f.writelines(' '.join(map(str,c))+' 0\n' for c in cnf)
    with open(pf+'.drat','w') as f: f.writelines(l+'\n' for l in S.get_proof())
    S.delete()
    res=subprocess.run([DRAT,pf+'.cnf',pf+'.drat'],capture_output=True,text=True,timeout=3600).stdout
    ver='s VERIFIED' in res
    if ver: os.remove(pf+'.cnf'); os.remove(pf+'.drat')   # keep artefacts only on failure (size)
    for pi in found: solf.write(' '.join(map(str,pi))+'\n')
    tot+=len(found)
    log.write(f"cube pi(0)={r} pi(1)={s}: solutions={len(found)} drat={'VERIFIED' if ver else 'FAILED'} time={time.time()-t:.1f}s\n"); log.flush()
print(f"pair ({a},{b}) cubes={len(cubes)} solutions={tot}")
