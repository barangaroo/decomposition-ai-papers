"""Independent audit verifier (rows 25, 48). Exact F2 / Z arithmetic, Python ints as bitsets.
Convention (checked against data): sum_r a_r[i][j] b_r[k][l] c_r[q][s] = delta_jk delta_lq delta_si
(a: n x m, b: m x p, c: p x n), i.e. sum_r Tr-form = Tr(ABC).
Computes: validity mod 2; s = (F(X0))/2 mod 2; rank_F2(J); kernel basis; rank of gauge tangent
(GL_n x GL_m x GL_p x scalings) and inclusion in ker J; whether s in colspace(J) (Z/4 liftability of the
fixed scheme); if a dual witness file is given: check w^T J = 0, w^T s = 1, and the quadratic form
q_w on ker J (all diagonal values and polar values)."""
import json, sys, time
import numpy as np
def load(fn):
    d=json.load(open(fn)); n,m,p=d['format']; return n,m,p,d['terms']
def main(fn, witness=None):
    t0=time.time()
    n,m,p,terms=load(fn); R=len(terms)
    A=[np.array(t['a'],dtype=np.int64) for t in terms]
    B=[np.array(t['b'],dtype=np.int64) for t in terms]
    C=[np.array(t['c'],dtype=np.int64) for t in terms]
    na,nb,nc=n*m,m*p,p*n
    # integer F(X0) = sum a(x)b(x)c - T
    S=np.zeros((na,nb,nc),dtype=np.int64)
    for a,b,c in zip(A,B,C): S+=np.einsum('i,j,k->ijk',a.ravel(),b.ravel(),c.ravel())
    T=np.zeros_like(S)
    for i in range(n):
        for j in range(m):
            for l in range(p):
                T[i*m+j, j*p+l, l*n+i]=1
    F=S-T
    assert (F%2==0).all(), "not a valid scheme mod 2"
    s=(F//2)%2
    Neq=na*nb*nc
    def tobits(arr):  # arr 0/1 (na,nb,nc) -> int
        flat=np.packbits(arr.ravel().astype(np.uint8)[::-1]); return int.from_bytes(flat.tobytes(),'big')
    sbits=tobits(s)
    # Jacobian columns over F2 and variable indexing
    cols=[]; var=[]
    for r in range(R):
        a,b,c=A[r].ravel()%2,B[r].ravel()%2,C[r].ravel()%2
        for x in range(na):
            e=np.zeros(na,dtype=np.int64);e[x]=1; cols.append(tobits(np.einsum('i,j,k->ijk',e,b,c)%2)); var.append(('a',r,x))
        for x in range(nb):
            e=np.zeros(nb,dtype=np.int64);e[x]=1; cols.append(tobits(np.einsum('i,j,k->ijk',a,e,c)%2)); var.append(('b',r,x))
        for x in range(nc):
            e=np.zeros(nc,dtype=np.int64);e[x]=1; cols.append(tobits(np.einsum('i,j,k->ijk',a,b,e)%2)); var.append(('c',r,x))
    Nvar=len(cols)
    # elimination tracking combinations -> kernel
    piv={}; kernel=[]
    for idx,v in enumerate(cols):
        comb=1<<idx
        while v:
            h=v.bit_length()-1
            if h in piv: pv,pc=piv[h]; v^=pv; comb^=pc
            else: piv[h]=(v,comb); break
        if not v: kernel.append(comb)
    rankJ=len(piv)
    def reduce(v):
        while v:
            h=v.bit_length()-1
            if h in piv: v^=piv[h][0]
            else: return v
        return 0
    s_in_colspace = reduce(sbits)==0
    # gauge tangent vectors (mod 2, signs irrelevant)
    vidx={v:i for i,v in enumerate(var)}
    gens=[]
    def vec_from(da,db,dc):
        bits=0
        for r in range(R):
            for x,val in enumerate(da[r].ravel()%2 if da[r] is not None else []):
                if val: bits|=1<<vidx[('a',r,x)]
            for x,val in enumerate(db[r].ravel()%2 if db[r] is not None else []):
                if val: bits|=1<<vidx[('b',r,x)]
            for x,val in enumerate(dc[r].ravel()%2 if dc[r] is not None else []):
                if val: bits|=1<<vidx[('c',r,x)]
        return bits
    def E(k,i,j):
        M=np.zeros((k,k),dtype=np.int64);M[i,j]=1;return M
    N=[None]*R
    for i in range(n):
        for j in range(n): # U: a->U a, c-> c U^{-1}
            gens.append(vec_from([E(n,i,j)@A[r] for r in range(R)],N,[C[r]@E(n,i,j) for r in range(R)]))
    for i in range(m):
        for j in range(m): # V: a -> a V^{-1}, b -> V b
            gens.append(vec_from([A[r]@E(m,i,j) for r in range(R)],[E(m,i,j)@B[r] for r in range(R)],N))
    for i in range(p):
        for j in range(p): # W: b -> b W^{-1}, c -> W c
            gens.append(vec_from(N,[B[r]@E(p,i,j) for r in range(R)],[E(p,i,j)@C[r] for r in range(R)]))
    for r in range(R):
        z=[None]*R; za=list(z); zc=list(z); za[r]=A[r]; zc[r]=C[r]; gens.append(vec_from(za,N,zc))
        zb=list(z); zc=list(z); zb[r]=B[r]; zc[r]=C[r]; gens.append(vec_from(N,zb,zc))
    # J * gen == 0 ?
    def Jmul(bits):
        acc=0;x=bits
        while x:
            l=x&-x; i=l.bit_length()-1; acc^=cols[i]; x^=l
        return acc
    gauge_in_ker=all(Jmul(g)==0 for g in gens)
    gp={}
    for g in gens:
        v=g
        while v:
            h=v.bit_length()-1
            if h in gp: v^=gp[h]
            else: gp[h]=v; break
    rank_gauge=len(gp)
    out=dict(file=fn.split('/')[-1],format=[n,m,p],R=R,Nvar=Nvar,Neq=Neq,rank_J=rankJ,dim_ker_J=len(kernel),
             rank_gauge=rank_gauge,gauge_in_kerJ=gauge_in_ker,excess=len(kernel)-rank_gauge,
             s_in_colspace_J=s_in_colspace, Z4_lift_of_this_scheme_exists=s_in_colspace)
    if witness:
        wl=json.load(open(witness))['dual_certificate']
        W=np.zeros((na,nb,nc),dtype=np.int64)
        for e in wl:
            i,j,k,l,q,ss,val=e
            W[i*m+j, k*p+l, q*n+ss]=val%2
        wbits=tobits(W)
        wJ=all(bin(c & wbits).count('1')%2==0 for c in cols)
        ws=bin(sbits & wbits).count('1')%2
        out.update(witness_weight=int(W.sum()), wT_J_zero=wJ, wT_s=ws)
        # quadratic form on kernel
        d=len(kernel)
        K=np.zeros((d,Nvar),dtype=np.int64)
        for t,kb in enumerate(kernel):
            x=kb
            while x:
                l=x&-x; K[t,l.bit_length()-1]=1; x^=l
        Bm=np.zeros((d,d),dtype=np.int64); diag=np.zeros(d,dtype=np.int64)
        off=0
        for r in range(R):
            Ka=K[:,off:off+na]; Kb=K[:,off+na:off+na+nb]; Kc=K[:,off+na+nb:off+na+nb+nc]; off+=na+nb+nc
            a,b,c=A[r].ravel()%2,B[r].ravel()%2,C[r].ravel()%2
            M1=np.einsum('ijk,i->jk',W,a)%2  # a0 fixed: pairs (b,c)
            M2=np.einsum('ijk,j->ik',W,b)%2
            M3=np.einsum('ijk,k->ij',W,c)%2
            X1=(Kb@M1@Kc.T); X2=(Ka@M2@Kc.T); X3=(Ka@M3@Kb.T)
            diag+=np.diag(X1)+np.diag(X2)+np.diag(X3)
            Bm+=X1+X1.T+X2+X2.T+X3+X3.T
        diag%=2; Bm%=2
        out.update(qw_diag_all_zero=bool((diag==0).all()), qw_polar_all_zero=bool((Bm==0).all()))
    out['seconds']=round(time.time()-t0,1)
    print(json.dumps(out)); sys.stdout.flush()
if __name__=="__main__":
    main(sys.argv[1], sys.argv[2] if len(sys.argv)>2 else None)
