#!/usr/bin/env python3
"""Standalone: every matrix in witnesses.txt has the stated shape and number of ones, and no two rows share two columns."""
import itertools,os
L=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'witnesses.txt')).read().split('\n'); i=k=0
while i<len(L) and L[i]:
    m,n,e=map(int,L[i].split()[:3]); M=L[i+1:i+1+m]; i+=1+m; k+=1
    ok=len(M)==m and all(len(r)==n and set(r)<={'0','1'} for r in M) and sum(r.count('1') for r in M)==e
    ok=ok and not any(sum(a=='1'==b for a,b in zip(x,y))>1 for x,y in itertools.combinations(M,2))
    if not ok: raise SystemExit(f'FAIL {m} {n} {e}')
    print(f'z({m},{n}) >= {e} ok')
print(k,'witnesses PASS')
