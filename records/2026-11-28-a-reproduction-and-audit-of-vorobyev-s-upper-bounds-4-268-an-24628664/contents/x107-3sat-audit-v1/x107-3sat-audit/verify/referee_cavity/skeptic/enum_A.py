"""Skeptic, independent route to mu_k = E(1-A)^k for a FINITE law of R:
enumerate the law of A = prod_b (1 - R_b R_b') directly (compound Poisson over the finitely
many eta values), so mu_k = sum_A P(A) (1-A)^k is a sum of POSITIVE terms: no binomial transform,
no cancellation. NON-RIGOROUS (float, pruning). usage: enum_A.py alpha prune K r1 p1 r2 p2 ..."""
import sys, math
alpha=float(eval(sys.argv[1])); prune=float(sys.argv[2]); K=int(sys.argv[3])
v=[float(eval(x)) for x in sys.argv[4:]]
rs=v[0::2]; ps=v[1::2]
eta={}
for i in range(len(rs)):
    for j in range(len(rs)):
        e=rs[i]*rs[j]; eta[e]=eta.get(e,0)+ps[i]*ps[j]
lam=1.5*alpha
dist={0.0:1.0}   # key: -log A
for e,q in eta.items():
    mean=lam*q; w=-math.log1p(-e)
    pois=[]; n=0; pr=math.exp(-mean)
    while True:
        pois.append(pr); n+=1; pr*=mean/n
        if n>mean and pr<prune*1e-3: break
    nd={}
    for x,px in dist.items():
        for n,pn in enumerate(pois):
            pp=px*pn
            if pp<prune: 
                if n>mean: break
                continue
            key=round(x+n*w,13)
            nd[key]=nd.get(key,0.0)+pp
    dist=nd
mass=math.fsum(dist.values())
print('states',len(dist),'captured mass',repr(mass),'omitted',1-mass,file=sys.stderr)
items=sorted(dist.items())
As=[math.exp(-x) for x,_ in items]; Ps=[p for _,p in items]
# mu_k by iterating powers
pw=[1.0]*len(As); base=[1-a for a in As]
mu=[]
for k in range(1,K+1):
    s=0.0
    for i in range(len(pw)):
        pw[i]*=base[i]
    mu.append(math.fsum(p*w for p,w in zip(Ps,pw)))
# correction term -2 alpha E log(1-R1R2R3) exactly enumerated (float)
c=-2*alpha*math.fsum(ps[i]*ps[j]*ps[l]*math.log1p(-rs[i]*rs[j]*rs[l]) for i in range(len(rs)) for j in range(len(rs)) for l in range(len(rs)))
S=0.0; out={}
for k in range(1,K+1):
    S-=mu[k-1]**2/k
    if k in (64,128,256,384,512,640,768,1024,2048,4096,8192,16384) or k==K: out[k]=S+c
print('corr',repr(c))
for k in sorted(out): print(k, '%.10e'%out[k], 'mu_k=%.3e'%mu[k-1])
