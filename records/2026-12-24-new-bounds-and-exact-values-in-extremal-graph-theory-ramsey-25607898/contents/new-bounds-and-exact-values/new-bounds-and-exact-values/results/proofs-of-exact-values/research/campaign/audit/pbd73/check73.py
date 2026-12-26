#!/usr/bin/env python3
"""check73.py FILE.json : separate check, no code shared with the search or the construction.  Every one of the 2628 pairs of 0..72 must lie in exactly one block."""
import sys,json
z=json.load(open(sys.argv[1])); q,t=z['quadruples'],z['triples']; M=[[0]*73 for _ in range(73)]; ok=all(len(b)==4 for b in q) and all(len(b)==3 for b in t)
for b in q+t:
    ok&=all(type(x) is int and 0<=x<73 for x in b) and len(set(b))==len(b)
    for x in b:
        for y in b:
            if x!=y: M[x][y]+=1
once=sum(M[x][y]==1 for x in range(73) for y in range(x)); bad=[(x,y,M[x][y]) for x in range(73) for y in range(x) if M[x][y]!=1]
P=sorted({x for b in t for x in b}); deg=[sum(x in b for b in t) for x in P]; miss=[(x,y) for x in P for y in P if x<y and not any(x in b and y in b for b in t)]
print('quadruples',len(q),'triples',len(t),'; pairs covered exactly once',once,'of',73*72//2,'; wrong',len(bad)); print('triples lie on',len(P),'points, each in',sorted(set(deg)),'; pairs of these points in no triple',miss)
print('PASS' if ok and once==2628 and not bad and len(q)==434 and len(t)==8 and len(P)==8 and set(deg)=={3} and len(miss)==4 and len({x for p in miss for x in p})==8 else 'FAIL')
