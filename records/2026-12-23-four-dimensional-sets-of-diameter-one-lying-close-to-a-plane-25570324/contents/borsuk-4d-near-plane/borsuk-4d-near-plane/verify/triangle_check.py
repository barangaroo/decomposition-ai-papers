"""Exact check (Fractions only). Verifies: the direction boxes tile the four cube faces, and for every box and every closed cell
the width bound gives squared diameter < 1."""
import sys, json
from fractions import Fraction as F
if not __debug__: raise RuntimeError("Verification requires assertions. Disable Python optimization.")
C=json.load(open(sys.argv[1])); mut=sys.argv[2] if len(sys.argv)>2 else ''
ze=F(*C['zeta'])+(F(1,10) if mut=='--thick' else 0); W=C['walls']; S=C['mult_scale']; T=C['wall_scale']
if mut=='--drop': C['boxes'].pop()
if mut=='--wall': W[0][3]+=150
ints=lambda a,n:len(a)==n and all(type(t) is int for t in a)
assert ints(C['zeta'],2) and min(C['zeta'])>0 and ints([S,T],2) and min(S,T)>0 and len(W)==5 and all(ints(r,5) for r in W), 'malformed header'
assert all(len(b)==6 and len(b[5])==5 and all(len(t)==2 and all(ints(m,8) and min(m)>=0 for m in t) for t in b[5]) for b in C['boxes']), 'malformed record'
p=[(F(1),F(0)),(F(-1,2),F(1,2)),(F(-1,2),F(-1,2))]; D=(3,1,1,1)
def bound(w,c,m):
    m=[F(t,S) for t in m]; assert all(t>=0 for t in m); mu,mc,nu=m[:3],m[3],m[4:]; mu=[mu[0]+F(1,10**6),*mu[1:]]
    A=[[F(a-b,T) for a,b in zip(W[c],W[k])] for k in range(5) if k!=c]; M=sum(mu)
    l=[w[i]+sum(n*a[1+i] for n,a in zip(nu,A)) for i in range(4)]
    l[0]+=2*sum(t*q[0]/3 for t,q in zip(mu,p)); l[1]+=2*sum(t*q[1] for t,q in zip(mu,p))
    const=sum(t*(1-q[0]**2/3-q[1]**2) for t,q in zip(mu,p))+mc*ze*ze+sum(n*a[0] for n,a in zip(nu,A))
    return const+(3*l[0]**2+l[1]**2)/(4*M)+(l[2]**2+l[3]**2)/(4*(M+mc))
# tiling: dyadic boxes, pairwise disjoint, total volume 1 on each face
seen=set(); vol=[F(0)]*4
if mut=='--neg-face':  # face 3 left out, face 2 repeated under the label -1
    C['boxes']=[b for b in C['boxes'] if b[0]!=3]+[[-1]+b[1:] for b in C['boxes'] if b[0]==2]
for f,i,j,k,n,_ in C['boxes']:
    assert all(type(t) is int for t in (f,i,j,k,n)) and 0<=f<4 and n>=1, 'malformed box label'
    assert n&(n-1)==0 and all(0<=t<n for t in (i,j,k)); assert (f,i,j,k,n) not in seen; seen.add((f,i,j,k,n)); vol[f]+=F(1,n**3)
for f,i,j,k,n in seen:
    while n>1:
        i,j,k,n=i//2,j//2,k//2,n//2; assert (f,i,j,k,n) not in seen
assert vol==[1]*4, 'directions not covered'
worst=F(0)
for f,i,j,k,n,rec in C['boxes']:
    c=[F(2*t+1,n)-1 for t in (i,j,k)]; w=c[:f]+[F(1)]+c[f:]; nw=sum(d*t*t for d,t in zip(D,w)); lim=None
    for s in range(8):
        e=[c[m]+F(1 if s>>m&1 else -1,n) for m in range(3)]; e=e[:f]+[F(1)]+e[f:]; ip=sum(d*a*b for d,a,b in zip(D,w,e)); assert ip>0
        v=ip*ip/sum(d*a*a for d,a in zip(D,e)); lim=v if lim is None else min(lim,v)
    assert len(rec)==5
    for c_,(a,b) in enumerate(rec):
        h=bound(w,c_,a)+bound([-t for t in w],c_,b); q=(h*h if h>0 else F(0))/lim; assert q<1,('cell too wide',f,i,j,k,n,c_,float(q)); worst=max(worst,q)
up=F(-((-worst.numerator*10**6)//worst.denominator),10**6); assert worst<=up
print('PASS zeta',ze,'boxes',len(seen),'every squared diameter <= %.6f (rounded up)'%float(up))
