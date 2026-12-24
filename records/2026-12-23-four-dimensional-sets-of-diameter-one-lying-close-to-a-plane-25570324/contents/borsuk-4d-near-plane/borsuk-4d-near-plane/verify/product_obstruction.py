"""Exact: twelve points of hexagon x disc(t), t^2>=1/6, no five sets of diameter < 1 cover them. Points (i,s): hexagon vertex i, height s*t.
Planar squared distance by index gap: 0, 1/3, 1, 4/3."""
import sys
from fractions import Fraction as F
from itertools import combinations
if not __debug__: raise RuntimeError("Verification requires assertions. Disable Python optimization.")
t2=F(39,100)**2 if '--mutate' in sys.argv else F(1,6); G=[F(0),F(1,3),F(1),F(4,3)]
P=[(i,s) for i in range(6) for s in (1,-1)]; d=lambda p,q:G[min((p[0]-q[0])%6,(q[0]-p[0])%6)]+(4*t2 if p[1]!=q[1] else 0)
big=[T for T in combinations(P,3) if all(d(p,q)<1 for p,q in combinations(T,2))]
print('t^2',t2,'triples with all distances below 1:',len(big)); assert not big,'some set holds three points'
print('PASS: a set of diameter < 1 holds at most two of the twelve points, five hold at most ten')
