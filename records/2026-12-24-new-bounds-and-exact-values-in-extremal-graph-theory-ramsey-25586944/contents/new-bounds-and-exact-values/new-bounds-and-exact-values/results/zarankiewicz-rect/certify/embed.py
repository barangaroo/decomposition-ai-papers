import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
# Validation (a'): take the explicit lower-bound certificate (graph6), check C4-freeness
# independently, put its biadjacency matrix into doubly-lexical form, and check that the
# encoder's CNF at K=ex plus unit clauses fixing x to that matrix is SAT (cadical).
import sys, subprocess, os
from itertools import combinations
sys.path.insert(0,'/home/user/decomposition.ai/research/results/zarankiewicz-rect/certify')
from encode import encode
CAD='/tmp/claude-0/s/621433997555/scratchpad/exact/c4-star/tools/cadical/build/cadical'
def g6(s):
    s=s.strip(); d=[ord(c)-63 for c in s]; n=d[0]; bits=[]
    for v in d[1:]:
        for k in range(5,-1,-1): bits.append((v>>k)&1)
    adj=[set() for _ in range(n)]; t=0
    for j in range(1,n):
        for i in range(j):
            if bits[t]: adj[i].add(j); adj[j].add(i)
            t+=1
    return n,adj
M,N,K,path=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]
n,adj=g6(open(path).read().split()[0])
col=[-1]*n
for s in range(n):
    if col[s]<0:
        col[s]=0; st=[s]
        while st:
            u=st.pop()
            for w in adj[u]:
                if col[w]<0: col[w]=1-col[u]; st.append(w)
                assert col[w]!=col[u]
A=[v for v in range(n) if col[v]==0]; B=[v for v in range(n) if col[v]==1]
if len(A)>len(B): A,B=B,A
assert (len(A),len(B))==(M,N),(len(A),len(B))
X=[[1 if b in adj[a] else 0 for b in B] for a in A]
E=sum(map(sum,X)); assert E==K,(E,K)
for r1,r2 in combinations(range(M),2): assert sum(x&y for x,y in zip(X[r1],X[r2]))<=1
while True:
    Y=sorted(X,reverse=True); Yt=sorted(zip(*Y),reverse=True); Z=[list(r) for r in zip(*Yt)]
    if Z==X: break
    X=Z
nv,cls=encode(M,N,K)
cnf=f'emb_{M}_{N}.cnf'
with open(cnf,'w') as f:
    f.write(f'p cnf {nv} {len(cls)+M*N}\n')
    for c in cls: f.write(' '.join(map(str,c))+' 0\n')
    for i in range(M):
        for j in range(N): f.write(f'{(1 if X[i][j] else -1)*(i*N+j+1)} 0\n')
r=subprocess.run([CAD,'-q','-n',cnf],capture_output=True)
os.remove(cnf)
print(M,N,K,'cert C4-free edges',E,'dlex-embedded CNF:',{10:'SAT',20:'UNSAT'}.get(r.returncode,r.returncode))
