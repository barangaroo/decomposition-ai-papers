"""Second check, different algebra. Coverage by recursive descent of the dyadic tree. Width bounds by building the 5x5 matrix of
the quadratic t - w.u - sum mult*constraint and testing positive semidefiniteness by exact elimination, all in integers/rationals.
The multipliers are read from the certificate; no bound formula is shared with check.py."""
import sys, json
from fractions import Fraction as Q
if not __debug__: raise RuntimeError("Verification requires assertions. Disable Python optimization.")
C=json.load(open(sys.argv[1])); zn,zd=C['zeta']; W=C['walls']; S=C['mult_scale']; T=C['wall_scale']; B={tuple(b[:5]):b[5] for b in C['boxes']}
assert len(B)==len(C['boxes'])
assert all(type(t) is int for b in B for t in b) and all(0<=b[0]<4 and b[4]>=1 for b in B),'malformed box label'
ints=lambda a,n:len(a)==n and all(type(t) is int for t in a)
assert ints(C['zeta'],2) and min(C['zeta'])>0 and ints([S,T],2) and min(S,T)>0 and len(W)==5 and all(ints(r,5) for r in W), 'malformed header'
assert all(len(b)==6 and len(b[5])==5 and all(len(t)==2 and all(ints(m,8) and min(m)>=0 for m in t) for t in b[5]) for b in C['boxes']), 'malformed record'
def poly_ball(px,py):  # 1-|x-p|^2 as symmetric matrix on (1,u0,u1,z1,z2)
    m=[[Q(0)]*5 for _ in range(5)]; m[0][0]=1-Q(px*px)/3-Q(py*py); m[0][1]=m[1][0]=Q(px)/3; m[0][2]=m[2][0]=Q(py)
    m[1][1]=Q(-1,3); m[2][2]=m[3][3]=m[4][4]=Q(-1); return m
def lin(b,l):
    m=[[Q(0)]*5 for _ in range(5)]; m[0][0]=Q(b)
    for i in range(4): m[0][i+1]=m[i+1][0]=Q(l[i])/2
    return m
cyl=[[Q(0)]*5 for _ in range(5)]; cyl[0][0]=Q(zn*zn,zd*zd); cyl[3][3]=cyl[4][4]=Q(-1)
balls=[poly_ball(Q(1),Q(0)),poly_ball(Q(-1,2),Q(1,2)),poly_ball(Q(-1,2),Q(-1,2))]
def psd(m):
    m=[r[:] for r in m]; idx=[1,2,3,4,0]
    for a,k in enumerate(idx):
        d=m[k][k]
        if d<0: return False
        if d==0:
            if any(m[k][j]!=0 for j in idx[a+1:]): return False
            continue
        for i in idx[a+1:]:
            for j in idx[a+1:]: m[i][j]-=m[i][k]*m[k][j]/d
    return True
def shadow(w,c,mult):
    """matrix of -(w.u) - sum mult*constraint ; adding t in the corner makes it t - w.u - (nonnegative on the cell)"""
    assert min(mult)>=0; cons=balls+[cyl]+[lin(W[c][0]-W[k][0],[W[c][i]-W[k][i] for i in range(1,5)]) for k in range(5) if k!=c]
    mm=[Q(t,S) for t in mult[:4]]+[Q(t,S*T) for t in mult[4:]]; mm[0]+=Q(1,10**6); L=lin(0,w)
    return [[-L[i][j]-sum(a*g[i][j] for a,g in zip(mm,cons)) for j in range(5)] for i in range(5)]
def corner(m):  # least t making it PSD, by elimination of the 4x4 block
    m=[r[:] for r in m]
    for k in (4,3,2,1):
        d=m[k][k]; assert d>0
        for i in range(k):
            for j in range(k): m[i][j]-=m[i][k]*m[k][j]/d
    return -m[0][0]
used=0
def visit(f,i,j,k,n):
    global used
    if (f,i,j,k,n) in B: used+=1; box(f,i,j,k,n,B[f,i,j,k,n]); return
    assert n<=4096,'uncovered directions'
    for a in (0,1):
        for b in (0,1):
            for c in (0,1): visit(f,2*i+a,2*j+b,2*k+c,2*n)
def box(f,i,j,k,n,rec):
    lo=[Q(2*t,n)-1 for t in (i,j,k)]; mid=[t+Q(1,n) for t in lo]; w=mid[:]; w.insert(f,Q(1)); nw=3*w[0]**2+w[1]**2+w[2]**2+w[3]**2
    for c in range(5):
        M1=shadow(w,c,rec[c][0]); M2=shadow([-t for t in w],c,rec[c][1]); t1,t2=(Q(int(corner(M)*10**9)+1,10**9) for M in (M1,M2))
        M1[0][0]+=t1; M2[0][0]+=t2; assert psd(M1) and psd(M2); h=max(t1+t2,Q(0))
        # need h|e| < w.e for every direction e in the box: true at the 8 corners, and {e: w.e >= h'|e|} is a convex cone
        for a in (0,1):
            for b in (0,1):
                for d in (0,1):
                    e=[lo[0]+Q(2*a,n),lo[1]+Q(2*b,n),lo[2]+Q(2*d,n)]; e.insert(f,Q(1)); ip=3*w[0]*e[0]+sum(w[m]*e[m] for m in (1,2,3))
                    assert ip>0 and h*h*(3*e[0]**2+e[1]**2+e[2]**2+e[3]**2)<ip*ip,'too wide'
sys.setrecursionlimit(10000)
for f in range(4): visit(f,0,0,0,1)
assert used==len(B); print('PASS2 zeta %d/%d boxes %d'%(zn,zd,used))
