"""Independent exact Z/4 lifting test (written for this audit).
For each F2 decomposition (set of rank-1 a b^T), solve for c_r, then test whether
some lift (a+2a', b+2b', c+2c') is a decomposition of T mod 4. This is linear over F2:
lift exists  <=>  E := (T - sum a(x)b(x)c)/2 mod 2  lies in the F2-span of the Jacobian columns."""
import sys, itertools
def rank1_list(n):
    L=[]
    for a in range(1,1<<n):
        for b in range(1,1<<n):
            L.append(([ (a>>i)&1 for i in range(n)], [(b>>j)&1 for j in range(n)]))
    return L
def f2_insert(piv, v):
    while v:
        h=v.bit_length()-1
        if h in piv: v^=piv[h]
        else: piv[h]=v; return True
    return False
def in_span(piv,v):
    while v:
        h=v.bit_length()-1
        if h in piv: v^=piv[h]
        else: return False
    return True
def solve_c(n, nc, T, AB):
    # find c_r (vectors in F2^nc) with sum_r a_r b_r^T c_r[k] = T[:,:,k] mod 2; basis unique since independent
    K=len(AB)
    cols=[]
    for (a,b) in AB:
        cols.append([a[i]*b[j]%2 for i in range(n) for j in range(n)])
    C=[[0]*nc for _ in range(K)]
    for k in range(nc):
        target=[T[i][j][k]%2 for i in range(n) for j in range(n)]
        # brute solve via gaussian elim on augmented system (n*n eqs, K unknowns)
        rows=[ [cols[r][e] for r in range(K)]+[target[e]] for e in range(n*n)]
        piv_cols=[];ri=0
        for cidx in range(K):
            p=next((r for r in range(ri,len(rows)) if rows[r][cidx]),None)
            if p is None: continue
            rows[ri],rows[p]=rows[p],rows[ri]
            for r in range(len(rows)):
                if r!=ri and rows[r][cidx]: rows[r]=[x^y for x,y in zip(rows[r],rows[ri])]
            piv_cols.append(cidx); ri+=1
        assert all(not row[K] for row in rows[ri:]), "inconsistent"
        assert len(piv_cols)==K
        for t,cidx in enumerate(piv_cols): C[cidx][k]=rows[t][K]
    return C
def lift_exists(n,nc,T,AB,C):
    idx=lambda i,j,k: (i*n+j)*nc+k
    E=0
    for i in range(n):
        for j in range(n):
            for k in range(nc):
                s=T[i][j][k]-sum(a[i]*b[j]*c[k] for (a,b),c in zip(AB,C))
                assert s%2==0
                if (s//2)%2: E|=1<<idx(i,j,k)
    piv={}
    for (a,b),c in zip(AB,C):
        for t in range(n):
            v=0
            for i in range(n):
                for j in range(n):
                    for k in range(nc):
                        if (i==t and b[j]*c[k]) : v^=1<<idx(i,j,k)
            f2_insert(piv,v)
            v=0
            for i in range(n):
                for j in range(n):
                    for k in range(nc):
                        if (j==t and a[i]*c[k]): v^=1<<idx(i,j,k)
            f2_insert(piv,v)
        for t in range(nc):
            v=0
            for i in range(n):
                for j in range(n):
                    if a[i]*b[j]: v^=1<<idx(i,j,t)
            f2_insert(piv,v)
    return in_span(piv,E), len(piv)
def poly_tensor(n, red):
    """T for Z[y]/(y^n - sum red[k] y^k): y^n = sum red[k] y^k."""
    def reduce(e):
        v=[0]*(2*n); v[e]=1
        for d in range(2*n-1,n-1,-1):
            if v[d]:
                c=v[d]; v[d]=0
                for k in range(n): v[d-n+k]+=c*red[k]
        return v[:n]
    return [[reduce(i+j) for j in range(n)] for i in range(n)]
if __name__=="__main__":
    n=int(sys.argv[1]); fn=sys.argv[2]; red=[int(x) for x in sys.argv[3].split(',')]
    T=poly_tensor(n,red); R1=rank1_list(n)
    decs=[[int(x) for x in l.split()] for l in open(fn) if l.strip()]
    spaces=set(); nlift=0
    for d in decs:
        AB=[R1[i] for i in d]
        sp={}
        for (a,b) in AB: f2_insert(sp,sum(1<<(i*n+j) for i in range(n) for j in range(n) if a[i]*b[j]))
        # canonical reduced basis for subspace id
        keys=sorted(sp,reverse=True); B=dict(sp)
        for h in keys:
            for h2 in keys:
                if h2!=h and (B[h2]>>h)&1: B[h2]^=B[h]
        spaces.add(tuple(sorted(B.values())))
        C=solve_c(n,n,T,AB)
        ok,_=lift_exists(n,n,T,AB,C)
        nlift+=ok
    print(f"poly y^{n} = {red}: decomps={len(decs)} distinct_subspaces={len(spaces)} liftable_to_Z4={nlift}")
