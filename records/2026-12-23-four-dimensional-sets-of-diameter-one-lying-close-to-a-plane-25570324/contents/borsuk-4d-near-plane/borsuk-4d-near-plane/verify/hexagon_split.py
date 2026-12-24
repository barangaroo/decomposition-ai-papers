"""Exact check of Proposition 3 (hexagon times disc). Five pieces of the regular hexagon of width 1, u=(sqrt3 x0,x1), |x|^2=u0^2/3+u1^2.
A: clip each piece as a polygon.  B: solve every pair of boundary lines.  Squared diameter in 4D = planar + 4 zeta^2.
--base: the planar theorem (zeta=0, three pieces).  --mutate/--wall: one wall moved.  --thick: zeta=392/1000."""
import sys,json,os
from fractions import Fraction as F
from itertools import combinations
if not __debug__: raise RuntimeError("Verification requires assertions. Disable Python optimization.")
os.chdir(os.path.dirname(os.path.abspath(__file__))); mut=sys.argv[1] if len(sys.argv)>1 else ''
assert mut in ('','--base','--mutate','--wall','--thick'),'unknown option'
C=json.load(open('data/hexagon_walls.json')); W=C['walls']
assert set(C)=={'zeta','walls'} and len(W)==5 and all(len(r)==5 and all(type(t) is int for t in r) and r[3:]==[0,0] for r in W) and len({tuple(r) for r in W})==5,'malformed walls'
W=[r[:3] for r in W]; ze=F(391,1000)
if mut=='--thick': ze=F(392,1000)
if mut in('--wall','--mutate'): W[0][2]+=1500
if mut=='--base': ze=F(0); W=[[0,0,2],[0,1,-1],[0,-1,-1]]        # three pieces, cuts through midpoints of alternate sides
HEX=[(F(1),F(0)),(F(1,2),F(1,2)),(F(-1,2),F(1,2)),(F(-1),F(0)),(F(-1,2),F(-1,2)),(F(1,2),F(-1,2))]
FACE=[(0,1,F(1,2)),(0,-1,F(1,2))]+[(F(a,2),F(b,2),F(1,2)) for a in (1,-1) for b in (1,-1)]
assert all(a*x+b*y<=c for a,b,c in FACE for x,y in HEX)
d2=lambda p,q:(p[0]-q[0])**2/3+(p[1]-q[1])**2
def clip(P,a,b,c):
    out=[]
    for p,q in zip(P,P[1:]+P[:1]):
        s,t=a*p[0]+b*p[1]-c,a*q[0]+b*q[1]-c
        if s<=0: out.append(p)
        if s*t<0: l=s/(s-t); out.append((p[0]+l*(q[0]-p[0]),p[1]+l*(q[1]-p[1])))
    return out
worst=F(0); n=len(W)
for c in range(n):
    L=[(W[k][1]-W[c][1],W[k][2]-W[c][2],W[c][0]-W[k][0]) for k in range(n) if k!=c]; P=HEX
    for l in L: P=clip(P,*l)
    H=FACE+L; V=set()
    for (a,b,e),(f,g,h) in combinations(H,2):
        D=a*g-b*f
        if D:
            v=(F(e*g-b*h)/D,F(a*h-e*f)/D)
            if all(x*v[0]+y*v[1]<=z for x,y,z in H): V.add(v)
    assert V==set(P),'the two vertex lists differ'; m=max(d2(p,q) for p,q in combinations(V,2)); worst=max(worst,m); print('piece',c,'vertices',len(V),m)
total=worst+4*ze*ze; assert total<1,('cell too wide',float(total))
if mut=='': assert worst==F(225523632237427,582116479702572)
print('PASS zeta',ze,'planar maximum',worst,'squared diameter',total,'= %.6f'%float(total))
