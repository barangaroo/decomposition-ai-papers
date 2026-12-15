import numpy as np, sys, time
from fractions import Fraction as Fr

def weil(g,p):
    a,b,c,d=[x%p for x in g]; m=(p-1)//2; w=np.exp(2j*np.pi/p)
    M=np.zeros((m,m),complex)
    if b:
        i2b=pow(2*b,p-2,p)
        x=np.arange(1,m+1)[:,None]; y=np.arange(1,m+1)[None,:]
        M=w**(((-d*x*x+2*x*y-a*y*y)*i2b)%p)-w**(((-d*x*x-2*x*y-a*y*y)*i2b)%p)
        return M/np.sqrt(p)
    ia=pow(a,p-2,p); i2a=pow(2*a,p-2,p)
    for x in range(1,m+1):
        y=(ia*x)%p; ph=w**((-c*x*x*i2a)%p)
        if y<=m: M[x-1,y-1]=ph
        else: M[x-1,p-y-1]=-ph
    return M
def families(p):
    m=(p-1)//2; sq={x*x%p for x in range(1,p)}; fam={'s':[],'n':[],'0':[]}
    classes=[(1,s,t) for s in range(p) for t in range(p)]+[(0,1,t) for t in range(p)]+[(0,0,1)]
    rng=np.random.default_rng(0)
    for (r,s,t) in classes:
        D=(r*r+s*t)%p
        el=[((a+b*r)%p,(b*s)%p,(b*t)%p,(a-b*r)%p) for a in range(p) for b in range(p) if (a*a-D*b*b)%p==1]
        Us=[weil(g,p) for g in el]
        H=sum(rng.normal()*(U+U.conj().T)+rng.normal()*1j*(U-U.conj().T) for U in Us)
        ev,B=np.linalg.eigh(H); assert np.min(np.diff(ev))>1e-7
        fam['0' if D==0 else ('s' if D in sq else 'n')].append(B)
    return fam
def build(p,split,h7N,h8N):
    fam=families(p); pts=[]
    def add(B,h,N):
        ph=np.exp(2j*np.pi*np.arange(N)/N)
        for j in range(B.shape[1]):
            w=np.sqrt(1-h)*ph[:,None]*B[:,j][None,:]
            pts.append(np.concatenate([w.real,w.imag,np.full((N,1),np.sqrt(h))],axis=1))
    for B in fam['s']:
        for h,N in split: add(B,h,N)
    for B in fam['n']: add(B,*h7N)
    for B in fam['0']: add(B,*h8N)
    X=np.concatenate(pts); return np.concatenate([X,-X])
def refine(p,split,h7N,h8N,free):
    # Newton on the free split heights so that moments of x_p^2 (k=1,2,3) match the sphere
    m=(p-1)//2; bs,bn,b0=p*(p+1)//2,p*(p-1)//2,p+1
    tgt=[1/p,3/(p*(p+2)),15/(p*(p+2)*(p+4))]
    def F(v):
        sp=list(split)
        for i,k in enumerate(free): sp[k]=(v[i],sp[k][1])
        tot=m*(bs*sum(N for _,N in sp)+bn*h7N[1]+b0*h8N[1])
        return np.array([(m*(bs*sum(N*h**k for h,N in sp)+bn*h7N[1]*h7N[0]**k+b0*h8N[1]*h8N[0]**k))/tot-tgt[k-1] for k in (1,2,3)]),sp
    v=np.array([split[k][0] for k in free],float)
    for _ in range(30):
        f,_=F(v); J=np.zeros((3,3))
        for i in range(3):
            e=np.zeros(3); e[i]=1e-7; J[:,i]=(F(v+e)[0]-F(v-e)[0])/2e-7
        v=v-np.linalg.solve(J,f)
    f,sp=F(v); return sp,np.abs(f).max()
def potential(X):
    n=len(X); tot=0.0
    for i in range(0,n,4000):
        G=X[i:i+4000]@X.T; tot+=float((G**6).sum())
    return tot/n/n
def randdir(X,k=300):
    rng=np.random.default_rng(5); Y=rng.normal(size=(k,X.shape[1])); Y/=np.linalg.norm(Y,axis=1)[:,None]
    return ((X@Y.T)**6).mean(axis=0)
cb=lambda fr: 1-float(Fr(fr))**(1/3)
cases=[
 ("p=5 compact 2868",5,[(0.2388572693,7),(0.2941322327,7),(0.6586494446,7)],(cb("3824/4375"),15),(cb("1912/2205"),42),[0,1,2],2868),
 ("p=7 compact 8310",7,[(0.1537132263,7),(0.1837806702,7),(0.5227851868,7)],(cb("177280/192423"),17),(cb("2216/2541"),55),[0,1,2],8310),
 ("p=7 u=9/256",7,[(9/256,21),(0.4483375549,7),(0.4920310974,7),(0.5391349792,7)],(cb("3456/3773"),42),(cb("54/77"),168),[1,2,3],20412),
 ("p=11 u=1/44",11,[(1/44,21),(0.1883964539,7),(0.2723808289,7),(0.4282035828,7)],(cb("1248/1331"),42),(cb("26/33"),168),[1,2,3],70980),
 ("p=13 u=1/26",13,[(1/26,21),(0.0502,7),(0.2865,7),(0.3482,7)],(cb("35280/37349"),42),(cb("180/221"),168),[1,2,3],113400),
 ("p=17 u=1/34",17,[(1/34,21),(0.0406455994,7),(0.1844520569,7),(0.290309906,7)],(cb("32832/34391"),42),(cb("304/357"),168),[1,2,3],242592),
 ("p=23 u=1/46",23,[(1/46,21),(0.0342826843,7),(0.1181373596,7),(0.2241859436,7)],(cb("35200/36501"),42),(cb("550/621"),168),[1,2,3],577500),
]
def h78(p):  # BM formula for 1:1:4, for p=19
    B=(p-1)*(p+2)/(p*(p+4)); return 1-(B*(1+1/p)**2)**(1/3),1-B**(1/3)
h7,h8=h78(19)
cases.insert(6,("p=19 u=1/38",19,[(1/38,21),(0.04,7),(0.15,7),(0.26,7)],(h7,42),(h8,168),[1,2,3],42*18*21*21))
for name,p,split,a,b,free,size in cases:
    t=time.time(); sp,res=refine(p,split,a,b,free)
    hs=[h for h,_ in sp]+[a[0],b[0]]
    ok=all(0<h<1 for h in hs) and len(set(np.round(hs,9)))==len(hs)
    X=build(p,sp,a,b); tgt=15/(p*(p+2)*(p+4))
    norm=np.abs(np.linalg.norm(X,axis=1)-1).max()
    line=f"{name}: |X|={len(X)} (claimed {size}) heights={np.round(hs,6).tolist()} in(0,1)&distinct={ok} moment-residual={res:.1e} "
    if len(X)<=120000:
        uniq=len(np.unique(np.round(X,7),axis=0)) if len(X)<=25000 else -1
        line+=f"frame-potential/target-1={potential(X)/tgt-1:+.2e} unique={uniq}"
    r=randdir(X); line+=f" | random-dir max|ratio-1|={np.abs(r/tgt-1).max():.2e}"
    print(line,f"[{time.time()-t:.0f}s]",flush=True)
