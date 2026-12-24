"""prof.joint against brute force over all (d_c, L_c), and Lemma 3 part 3 (old and joint form) against the exact weighted sums of real graphs"""
from rlib import *
import itertools
P,E=load(); n=bad=0
for N,b,Cm,t,g in itertools.product((1,2,3),(1,2),(1,2,3),(1,2,3),(0,1,2)):
    for y in range(0,4):
        smax=6; best=[10**9]*(smax+1)
        for d in itertools.product(range(b,Cm+1),repeat=N):
            if sum(d)!=b*N+y: continue
            for L in itertools.product(*(range(g*x+1) for x in d)):
                s=sum(L)
                if s<=smax: best[s]=min(best[s],sum((t-1)*l*(x-1)+l*l for l,x in zip(L,d)))
        n+=1; bad+=P.joint(N,b,Cm,t,smax,y,g)!=best
print('joint vs brute force: parameter sets',n,'mismatches',bad)
rng=random.Random(3); k=viol=tight=0
for m,q,K in ((8,10,21),(8,10,22),(9,10,24),(7,11,21),(9,12,27),(8,12,25),(10,10,25),(7,12,24)):
    g=plain_sat(m,q,K)
    for h in itertools.chain([g],walk(g,q,rng,40,K)):
        for G,N in ((h,q),(transpose(h,q),m)):
            M=len(G); co=cols_of(G,N); dr=[bin(x).count('1') for x in G]; dc=[bin(x).count('1') for x in co]; a,b=min(dr),min(dc)
            D=max(dr); Cm=max(dc); y=K-b*N; w=[wval(G,co,i) for i in range(M)]
            for t in range(a,D):
                mu=[max(d-t,0) for d in dr]; s=sum(u*d for u,d in zip(mu,dr)); J=P.joint(N,b,Cm,t,s,y,D-t)[s]
                v=s+J-sum(u*u*d for u,d in zip(mu,dr))-sum(mu)*sum(max(t-d,0) for d in dr); k+=1; lhs=sum(u*x for u,x in zip(mu,w)); viol+=v>lhs; tight+=v==lhs
print('real graphs: inequalities',k,'violations',viol,'attained with equality',tight)
