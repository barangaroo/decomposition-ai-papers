# Find a rank-5 decomposition of F3[y]/(y^3-2) (= F3[t]/(t^3), t=y+1) and verify it. Independent audit code.
import itertools
p=3;n=3
def rank_mod(rows,p):
    rows=[r[:] for r in rows];rk=0;m=len(rows[0]) if rows else 0
    for c in range(m):
        piv=next((i for i in range(rk,len(rows)) if rows[i][c]%p),None)
        if piv is None: continue
        rows[rk],rows[piv]=rows[piv],rows[rk]; inv=pow(rows[rk][c],p-2,p)
        rows[rk]=[x*inv%p for x in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]%p:
                f=rows[i][c]; rows[i]=[(x-f*y)%p for x,y in zip(rows[i],rows[rk])]
        rk+=1
    return rk
def red(e):  # y^e mod y^3-2
    v=[0]*5; v[e]=1
    for d in (4,3):
        if v[d]: c=v[d]; v[d]=0; v[d-3]+=2*c
    return [x%p for x in v[:3]]
T=[[red(i+j) for j in range(3)] for i in range(3)]
W=[[T[i][j][k] for i in range(3) for j in range(3)] for k in range(3)]
vecs=[v for v in itertools.product(range(p),repeat=3) if any(v) and next(x for x in v if x)==1]
R1=[(a,b,[a[i]*b[j]%p for i in range(3) for j in range(3)]) for a in vecs for b in vecs]
rW=rank_mod(W,p)
found=None
for i,j in itertools.combinations(range(len(R1)),2):
    base=W+[R1[i][2],R1[j][2]]
    if rank_mod(base,p)<5: continue
    cand=[k for k in range(len(R1)) if k not in (i,j) and rank_mod(base+[R1[k][2]],p)==5]
    for rest in itertools.combinations(cand,3):
        S=(i,j)+rest; M=[R1[s][2] for s in S]
        if rank_mod(M,p)==5 and rank_mod(M+W,p)==5: found=S;break
    if found: break
print("found",found)
S=found; M=[R1[s][2] for s in S]
# solve coefficients c_r[k]: W_k = sum_r c_r[k] M_r
import itertools as it
C=[[None]*3 for _ in range(5)]
for k in range(3):
    for coeffs in it.product(range(p),repeat=5):
        if all((sum(coeffs[r]*M[r][e] for r in range(5))-W[k][e])%p==0 for e in range(9)):
            for r in range(5): C[r][k]=coeffs[r]
            break
for r in range(5): print("a",R1[S[r]][0],"b",R1[S[r]][1],"c",C[r])
ok=all((sum(R1[S[r]][0][i]*R1[S[r]][1][j]*C[r][k] for r in range(5))-T[i][j][k])%p==0 for i in range(3) for j in range(3) for k in range(3))
print("verified rank-5 decomposition of F3[y]/(y^3-2):",ok)
