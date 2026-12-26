"""Lemma D6 (runW) or D7 (argument V: runV).  Run in g8-e/col4: PYTHONPATH=. python3 .../refereeU_d6.py [V]"""
# own enumeration for Lemma D6: orbits of (root line, degrees of its 4 points) under all line renamings fixing the pattern, 5<=score<=6
import itertools,sys
from collections import Counter
V = "V" in sys.argv[1:]; sys.argv=['runW.py','x','1','1']
runW = __import__("runV" if V else "runW")
W=runW.pats(); C=runW.allcases(); tot=0; bad=0
for w in W:
    P=frozenset(frozenset(map(int,s)) for s in w.split()); deg=[sum(l in s for s in P) for l in range(8)]
    A=[]
    def ext(m):
        i=len(m)
        if i==8: A.append(tuple(m)) if {frozenset(m[l] for l in s) for s in P}==P else None; return
        for x in range(8):
            if x in m or deg[x]!=deg[i]: continue
            if all((frozenset(m[l] if l<i else x for l in s) in P) for s in P if max(s)==i): ext(m+[x])
    ext([]); orb=set()
    def key(r,d,o): return min((p[r],tuple(sorted((tuple(sorted(p[l] for l in s)),k) for s,k in d)),o) for p in A)
    for r in range(8):
        at=[s for s in P if r in s]; f=sum(len(s)-1 for s in at)
        if len(at)>4: continue
        for a in itertools.product((3,4,5),repeat=len(at)):
            if any(k<len(s) for k,s in zip(a,at)): continue
            for o in itertools.combinations_with_replacement((3,4,5),4-len(at)):
                if 5<=f+sum(2*(k-3) for k in a+o)<=6: orb.add(key(r,list(zip(at,a)),o))
    mine=set(); n=0
    for S_,r,rd in C:
        if frozenset(map(frozenset,S_))!=P: continue
        n+=1; at=[s for s in S_ if r in s]; mine.add(key(r,[(frozenset(s),k) for s,k in zip(at,rd)],tuple(sorted(rd[len(at):]))))
    ok=mine==orb; bad+=not ok; tot+=len(orb); print(w,'auts',len(A),'orbits',len(orb),'cases',n,'distinct',len(mine),'equal',ok)
print('total',tot,'bad',bad,'listed',len(C))
