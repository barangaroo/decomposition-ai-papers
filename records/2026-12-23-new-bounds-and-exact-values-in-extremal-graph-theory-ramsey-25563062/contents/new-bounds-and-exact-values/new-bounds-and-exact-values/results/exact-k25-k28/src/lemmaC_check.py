import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
from math import comb
for d in range(12,22):
    L=d*comb(d-5,2)+(21-d)*comb(d-4,2); R=7*comb(d,2); assert L>R,(d,L,R); print('d',d,L,'>',R)
for r in range(15,22):
    d=21-r; L=r*comb(r-8,2)+d*comb(r-7,2); R=4*comb(r,2); assert L>R,(r,L,R); print('r',r,L,'>',R)
