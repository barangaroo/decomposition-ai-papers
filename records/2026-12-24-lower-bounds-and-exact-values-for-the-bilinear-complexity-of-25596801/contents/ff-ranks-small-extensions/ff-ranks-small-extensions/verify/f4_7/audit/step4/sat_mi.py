# Second, independent method: SAT encoding of the 2-mode MI question, DEFINITIONAL form
# (does NOT use the k-set/NI lemma). x[i][j] <=> pi(i)=j  (i: coordinate of C_b, j: coordinate of C_a).
# Non-MI needs nonzero u in C_a, v in C_b with supp(u) ∩ pi(supp v) = ∅; since d=7 both weights >=7,
# and 15 coordinates force wt(u)+wt(v)<=15, i.e. weights (7,7),(7,8),(8,7). For each such support pair
# (A,B) add clause OR_{i in B, j in A} x[i][j]  ("pi(B) meets A").
# Usage: sat_mi.py classes.txt k a b out_solutions [proof_file]
import sys, time, itertools
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from expand_verify import load_codes, supports
codes=load_codes(sys.argv[1],int(sys.argv[2])); a=int(sys.argv[3]); b=int(sys.argv[4])
n=len(codes[0][0]); Sa=supports(codes[a]); Sb=supports(codes[b])
d=min(bin(s).count('1') for s in Sa+Sb)
x=lambda i,j: i*n+j+1
cls=[]
top=n*n
for i in range(n):
    for lits in ([x(i,j) for j in range(n)], [x(j,i) for j in range(n)]):
        enc=CardEnc.equals(lits=lits,bound=1,top_id=top,encoding=EncType.pairwise); cls+=enc.clauses
SA=[s for s in Sa if bin(s).count('1')<=n-d]; SB=[s for s in Sb if bin(s).count('1')<=n-d]
nmi=0
for A in SA:
    wa=bin(A).count('1'); Ael=[j for j in range(n) if A>>j&1]
    for B in SB:
        if wa+bin(B).count('1')>n: continue
        cls.append([x(i,j) for i in range(n) if B>>i&1 for j in Ael]); nmi+=1
proof=len(sys.argv)>6
s=Solver(name='cadical153',bootstrap_with=cls,with_proof=proof)
t=time.time(); sols=[]
while s.solve():
    m=s.get_model(); pi=[next(j for j in range(n) if m[x(i,j)-1]>0) for i in range(n)]
    sols.append(pi); s.add_clause([-x(i,pi[i]) for i in range(n)])
    if proof: proof=False  # proof only meaningful for UNSAT-from-start instances
with open(sys.argv[5],'w') as f:
    for pi in sorted(sols): f.write(' '.join(map(str,pi))+'\n')
if len(sys.argv)>6 and not sols:
    with open(sys.argv[6],'w') as f:
        for l in s.get_proof(): f.write(l+'\n')
    # also write the CNF for later independent DRAT checking
    with open(sys.argv[6]+'.cnf','w') as f:
        f.write(f"p cnf {n*n} {len(cls)}\n")
        for c in cls: f.write(' '.join(map(str,c))+' 0\n')
print(f"SAT pair ({a},{b}): |S_a(w<={n-d})|={len(SA)} |S_b|={len(SB)} MI clauses={nmi} solutions={len(sols)} time={time.time()-t:.1f}s")
