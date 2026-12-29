"""Second verifier for Theorem 1: one stored point per schedule (Corollary 5), own enumeration of the best trees in ball arithmetic, own multipliers.  No solver.
   second.py           all best schedules with 1..25 steps; needs ../data/points.json"""
import json, os, sys
import numpy as np, scipy.linalg as sl
from flint import arb, arb_mat, ctx
ctx.dps=80
if not __debug__: sys.exit("refusing to run with -O: the checks need assertions")
one=arb(1)
def C(A,B): return (A+B+(A*A+6*A*B+B*B).sqrt())/2      # s-join on 1/rate
def G(B,A): return 2*A+(B+(B*B+8*A*B).sqrt())/2        # g-join on 1/rate
E=()
def best(n):
    S={0:(one,[E])}; H={0:(one,[E])}
    def step(F,X,Y,k,tag):
        c=[(F(X[i][0],Y[k-1-i][0]),i) for i in range(k)]
        m=max(c,key=lambda t:float(t[0].mid()))[0]
        keep=[(v,i) for v,i in c if v.overlaps(m) or v>m]
        for v,i in c:
            if (v,i) not in keep: assert v<m
        v=keep[0][0]
        for w,_ in keep[1:]: v=v.union(w)
        assert float(v.rad())<1e-50
        return v,[(tag,a,b) for _,i in keep for a in X[i][1] for b in Y[k-1-i][1]]
    for k in range(1,n): S[k]=step(C,S,S,k,'s')
    for k in range(1,n+1): H[k]=step(G,H,S,k,'g')
    return H[n][1]
def srec(t):
    """steps, 1/rate, weights w with S=sum w Q"""
    if t==E: return [],one,{}
    _,a,b=t; ha,A,wa=srec(a); hb,B,wb=srec(b); al,be=1/A,1/B
    mu=1+((al*al+6*al*be+be*be).sqrt()-al-be)/(2*al*be)
    sg=(be+al*be*(mu-1))/(al-al*be*(mu-1)); e=len(ha); o=e+1; N=o+len(hb)
    w=dict(wa)
    def ad(p,v): w[p]=w.get(p,arb(0))+v
    for (i,j),v in wb.items(): ad((i+o,j+o),(1+2*sg)*v)
    for i,x in enumerate(hb): ad((e,o+i),sg*x); ad((N,o+i),sg*x)
    ad((e,N),sg); ad((N,e),sg*(mu-1))
    h=ha+[mu]+hb
    return h,1+sum(h,arb(0)),w
def grec(t):
    if t==E: return [],one,{}
    _,b,a=t; hb,B,wb=grec(b); ha,A,wa=srec(a); al,be=1/A,1/B
    mu=1+((al*al+8*al*be).sqrt()-al)/(4*al*be)
    h=hb+[mu]+ha; V=1+2*sum(h,arb(0)); eta=1/V
    e=len(hb); o=e+1; N=o+len(ha); w={}
    def ad(p,v): w[p]=w.get(p,arb(0))+v
    for p,v in wb.items(): ad(p,eta/be*v)
    for (i,j),v in wa.items(): ad((i+o,j+o),al*al*v)
    for i,x in enumerate(ha): ad((e,o+i),al*al*x/2); ad((N,o+i),al*al*x/2)
    ad((e,N),al*al/2); ad((N,e),al/2-eta)
    return h,V,w
def setup(t):
    h,V,w=grec(t); N=len(h); eta=1/V
    pr=arb(1)
    for x in h: pr*= (x-1)**2
    assert pr.overlaps(eta)
    w[(N,'*')]=eta
    assert all(v>0 for v in w.values())
    M=N+1; ix={}
    for i in range(M):
        for j in range(i,M): ix[i,j]=len(ix)
    nP=len(ix); nv=nP+M; I=lambda i,j: ix[min(i,j),max(i,j)]
    half=arb(1)/2
    def s(p):
        r={}
        def ad(k,v): r[k]=r.get(k,arb(0))+v
        i,j=p
        if j=='*': ad(nP+i,one); ad(I(i,i),-half); return r
        ad(nP+i,one); ad(nP+j,-one)
        for m in range(min(i,j),max(i,j)): ad(I(j,m),-h[m] if i<j else h[m])
        ad(I(i,i),-half); ad(I(j,j),-half); ad(I(i,j),one)
        return r
    # identity of Lemma 3, every coefficient
    tot=[arb(0)]*nv
    for p,l in w.items():
        for k,v in s(p).items(): tot[k]+=l*v
    tot[nP]-=eta; tot[I(N,N)]+=half
    assert all(x.contains(0) and float(x.rad())<1e-40 and float(abs(x.mid()))<1e-40 for x in tot), 'identity'
    J=list(w); off=[(i,j) for i in range(M) for j in range(M) if i!=j and (i,j) not in w]+[(i,'*') for i in range(N)]
    rows=[s(p) for p in J]+[{nP:one}]; rhs=[0]*len(J)+[1]
    for m in range(N):
        r={}
        for (i,j),l in w.items():
            if j=='*' or not (min(i,j)<=m<max(i,j)): continue
            k=I(j,m); r[k]=r.get(k,arb(0))+(-l if i<j else l)/eta
        rows.append(r); rhs.append(0)
    R=len(rows)
    fl=lambda x: float(x.mid())
    A=np.zeros((R,nv)); 
    for a,r in enumerate(rows):
        for k,v in r.items(): A[a,k]=fl(v)
    B=np.zeros((len(off),nv))
    for a,p in enumerate(off):
        for k,v in s(p).items(): B[a,k]=fl(v)
    return h,w,M,nv,nP,I,s,off,rows,rhs,A,B
def check(t,x):
    h,w,M,nv,nP,I,s,off,rows,rhs,As,_=setup(t); R=len(rows); fl=lambda y: float(y.mid()); info=dict(N=len(h),J=len(w))
    # pivots
    _,_,pv=sl.qr(As/np.abs(As).max(1)[:,None],pivoting=True); pv=[int(c) for c in pv[:R]]; ps=set(pv)
    z=[None]*nv
    for c in range(nv):
        if c not in ps: z[c]=arb(float(x[c]))
    Am=arb_mat(R,R); bm=arb_mat(R,1); pos={c:k for k,c in enumerate(pv)}
    for a,r in enumerate(rows):
        t0=arb(rhs[a])
        for k,v in r.items():
            if k in pos: Am[a,pos[k]]=v
            else: t0-=v*z[k]
        bm[a,0]=t0
    try: X=Am.solve(bm)      # raises unless Am proved invertible
    except ZeroDivisionError: return False,info
    for c in pv: z[c]=X[pos[c],0]
    ev=lambda r: sum((v*z[k] for k,v in r.items()),arb(0))
    mn=min(fl(ev(s(p))) for p in off)
    if not all(ev(s(p))>0 for p in off): return False,info
    # Cholesky by hand
    L=[[z[I(i,j)] for j in range(M)] for i in range(M)]
    for k in range(M):
        if not L[k][k]>0: return False,info
        for i in range(k+1,M):
            f=L[i][k]/L[k][k]
            for j in range(k,M): L[i][j]=L[i][j]-f*L[k][j]
    info['minslack']=mn
    return True,info
def word(t): return "[]" if t==E else "("+word(t[1])+t[0]+word(t[2])+")"
if __name__=='__main__':
    D=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","data","points.json"))); used=set()
    for n in range(1,26):
        T=best(n); W=[word(t) for t in T]; assert len(set(W))==len(W); J=[]; V=[]; hs=[]
        for t,k in zip(T,W):
            assert k in D, ('no stored point',k); ok,i=check(t,D[k]); assert ok,(k,i); used.add(k); J.append(i['J']); h,v,_=grec(t); V.append(v); hs.append(h)
        assert all(any(not x.overlaps(y) for x,y in zip(p,q)) for i,p in enumerate(hs) for q in hs[:i])      # pairwise different schedules
        print(f"N={n}: {len(T)} best schedules, all pass; active forms {min(J)}-{max(J)}; worst case {float((1/V[0]).mid()):.10f}")
    assert used==set(D); print(f"SECOND VERIFIER: all {len(used)} schedules pass")
