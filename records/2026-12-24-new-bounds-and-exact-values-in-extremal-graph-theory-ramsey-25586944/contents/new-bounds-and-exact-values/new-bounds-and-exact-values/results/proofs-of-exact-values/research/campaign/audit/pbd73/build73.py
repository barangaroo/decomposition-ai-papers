#!/usr/bin/env python3
"""build73.py ITD.json OUT.json : PBD(73,{3,4}) with exactly 8 triples from a TD(4,17) - 2 TD(4,2).
Points 17*i+x (group i, x = 0..16) and 68..72 (five common points Q).  Hole 1: x in {0,1}; hole 2: x in {2,3}.
1. the 281 blocks of the incomplete TD;  2. for each group a (22,7;{4})-design with a hole on its 17 points + Q, hole = {x=2,3} + Q, made from a Kirkman system on 15 points: 7 parallel classes, one hole point added to each class: 35 blocks;
3. PG(2,3), 13 blocks, on hole 2 + Q;  4. the 8 triples on hole 1: the 24 pairs of hole 1 from different groups are K_{2,2,2,2} = 8 triangles (parity classes)."""
import sys,json,itertools
itd=json.load(open(sys.argv[1])); pt=lambda i,x:17*i+x; Q=list(range(68,73)); B=[[pt(i,x) for i,x in enumerate(b)] for b in itd]
L=[(a,b,a^b) for a,b in itertools.combinations(range(1,16),2) if b<a^b]                      # 35 lines of PG(3,2) on 1..15
def spreads(left,cur):
    if not left: yield tuple(cur); return
    a=min(left)
    for l in L:
        if l[0]==a and set(l)<=left: yield from spreads(left-set(l),cur+[l])
S=list(spreads(frozenset(range(1,16)),[]))
def pack(used,cur):
    if len(cur)==7: return cur
    a=next(l for l in L if l not in used)
    for s in S:
        if a in s and not used&set(s):
            r=pack(used|set(s),cur+[s])
            if r: return r
K=pack(frozenset(),[]); assert K
for i in range(4):
    pts=[pt(i,x) for x in range(17) if x not in (2,3)]; hole=[pt(i,2),pt(i,3)]+Q; assert len(pts)==15 and len(hole)==7
    for h,cl in zip(hole,K): B+=[[pts[a-1] for a in l]+[h] for l in cl]
P13=[pt(i,x) for i in range(4) for x in (2,3)]+Q; B+=[[P13[(d+t)%13] for d in (0,1,3,9)] for t in range(13)]
T=[[pt(i,(c>>k)&1) for k,i in enumerate(g)] for g,par in (((0,1,2),0),((0,1,3),1),((0,2,3),1),((1,2,3),1)) for c in range(8) if bin(c).count('1')%2==par]
best=None                                                                # triples: 2 on each set of 3 groups; choose by trying all, so that all 24 pairs are covered once
C=[[pt(i,a),pt(j,b),pt(k,c)] for i,j,k in itertools.combinations(range(4),3) for a in (0,1) for b in (0,1) for c in (0,1)]
def tr(cur,cov,s):
    if len(cur)==8: return cur
    for z in range(s,len(C)):
        p={frozenset(q) for q in itertools.combinations(C[z],2)}
        if not p&cov:
            r=tr(cur+[C[z]],cov|p,z+1)
            if r: return r
T=tr([],set(),0); assert T; json.dump(dict(v=73,quadruples=[sorted(b) for b in B],triples=[sorted(t) for t in T]),open(sys.argv[2],'w')); print('quadruples',len(B),'triples',len(T))
