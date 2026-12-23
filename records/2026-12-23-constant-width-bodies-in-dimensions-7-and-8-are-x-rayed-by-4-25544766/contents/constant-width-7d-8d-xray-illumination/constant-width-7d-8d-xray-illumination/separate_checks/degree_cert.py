"""Independent lower bound for s0(L) = min_u max_l <u,n_l>^2.
Z = conv(+-n_l). Given simplices (index tuples into the 2k points +-n_l), check rigorously (arb balls):
 (1) each simplex has det(p_i1..p_id) != 0 (orient it so det > 0),
 (2) the oriented simplices form a cycle (every oriented ridge cancels exactly; pure combinatorics),
then the radial projections cover S^{d-1} (degree >= 1 since all local degrees are +1), and for every unit u
the ray hits some simplex at t*u with t >= dist(0, aff simplex); t*u in Z gives h_Z(u) >= t.
Hence s0 >= min_simplex dist^2 = min 1/|a|^2 with a = A^{-1} 1 (A rows = p_i).  Prints a rational lower bound."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import sys, itertools, numpy as np
from fractions import Fraction
from collections import Counter
import flint
from flint import arb, arb_mat, ctx
ctx.prec = 200
t=open(sys.argv[1]).read().split(); d,k=int(t[0]),int(t[1])
Z=[list(map(int,t[2+d*i:2+d*i+d])) for i in range(k)]
from scipy.spatial import ConvexHull
Zn=np.array(Z,float); Nf=Zn/np.linalg.norm(Zn,axis=1)[:,None]; Pf=np.vstack([Nf,-Nf])
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 1)
Pj=Pf+1e-7*rng.standard_normal(Pf.shape)
H=ConvexHull(Pj,qhull_options='Qt')
S=[]
for simp in H.simplices:
    simp=list(map(int,simp))
    if np.linalg.det(Pj[simp])<0: simp=[simp[1],simp[0]]+simp[2:]
    S.append(simp)
print('joggled hull simplices',len(S))
def pt(i):
    z = Z[i % k]; sg = 1 if i < k else -1
    nn = arb(sum(x*x for x in z)).sqrt()
    return [arb(sg*x)/nn for x in z]
P=[pt(i) for i in range(2*k)]
def perm_sign(seq):
    seq=list(seq); s=1
    for i in range(len(seq)):
        for j in range(i+1,len(seq)):
            if seq[i]>seq[j]: s=-s
    return s
ridges=Counter()
mind2=None; neg=0; degen=0
for simp in S:
    from flint import fmpz_mat
    Di=fmpz_mat([[ (1 if i<k else -1)*x for x in Z[i%k]] for i in simp]).det()   # exact integer; det(p) = Di / prod|z_i|
    A=arb_mat([P[i] for i in simp])
    if Di > 0:
        a=A.solve(arb_mat([[1]]*d))
        n2=sum(a[i,0]*a[i,0] for i in range(d))
        lo=(1/n2).lower()
        assert lo.is_finite() and lo > 0.4, (simp, lo)
        mind2=lo if mind2 is None or lo<mind2 else mind2
    elif Di < 0: neg+=1
    else: degen+=1   # exactly degenerate (det ball contains 0): zero-area image
    for j in range(d):
        r=simp[:j]+simp[j+1:]
        sgn=(-1)**j*perm_sign(r)
        ridges[tuple(sorted(r))]+=sgn
print("simplices",len(S),"negative true det",neg,"exactly degenerate (integer det 0)",degen)
nz=[r for r,v in ridges.items() if v!=0]
print("ridges",len(ridges),"non-cancelling ridges",len(nz))
print("min dist^2 lower end",mind2)
ok = neg==0 and not nz
print("CYCLE+ORIENTATION OK" if ok else "CERTIFICATE FAILS")
