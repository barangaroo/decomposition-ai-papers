"""Fuzz of items 6-8: random graphs of girth >= 8 / 10 (greedy, and witnesses with random edges removed) must never be excluded by counting_feasible."""
import random,csv,glob,os,re,time,sys
from aenc import *; from bounds import Table; from acheck import *; from cells import witness
fam=sys.argv[1]; g=8 if fam=='g8' else 10; T=Table(fam); rnd=random.Random(int(sys.argv[2])); t0=time.time(); n_=bad=tight=0
for r in csv.DictReader(open(f'cert_{fam}.csv')):
    if r['status']=='UNSAT': T.setcert(int(r['m']),int(r['n']),int(r['E'])-1)
W=[(int(a),f) for f in glob.glob(os.path.dirname(witness(fam,12,15))+'/*.g6') for a in re.findall(r'_m(\d+)_',f)]
def dist_ok(A,u,v,lim):      # adding uv closes no cycle shorter than g
    seen={u}; fr=[u]
    for _ in range(lim):
        fr=[y for x in fr for y in A[x] if y not in seen and not seen.add(y)]
        if v in seen: return False
    return True
while time.time()-t0<50:
    if rnd.random()<.5:
        m,n=rnd.randint(3,12),rnd.randint(3,14); A=[set() for _ in range(m+n)]; P=[(i,m+j) for i in range(m) for j in range(n)]; rnd.shuffle(P)
        for u,v in P:
            if dist_ok(A,u,v,g-2): A[u].add(v); A[v].add(u)
        M=[[int(m+j in A[i]) for j in range(n)] for i in range(m)]
    else:
        m,f=rnd.choice(W); M=matrix(g6(open(f).read()),m)
        if rnd.random()<.5: M=[list(c) for c in zip(*M)]
        ones=[(i,j) for i,r in enumerate(M) for j,x in enumerate(r) if x]
        for i,j in rnd.sample(ones,rnd.randint(0,4)): M[i][j]=0
    m,n,e=len(M),len(M[0]),sum(map(sum,M))
    if min(m,n)<2: continue
    M=canonical(M); D=sum(M[0]); c=(D,)+tuple(sum(r[j] for r in M) for j in range(D)); n_+=1; tight+=e==T.U(m,n)
    if not counting_feasible(m,n,e,T.U,c) or c not in cube_list(m,n,e,T.U): bad+=1; print('FAIL',m,n,e,c)
print(fam,'graphs',n_,'at the proved bound',tight,'bad',bad)
