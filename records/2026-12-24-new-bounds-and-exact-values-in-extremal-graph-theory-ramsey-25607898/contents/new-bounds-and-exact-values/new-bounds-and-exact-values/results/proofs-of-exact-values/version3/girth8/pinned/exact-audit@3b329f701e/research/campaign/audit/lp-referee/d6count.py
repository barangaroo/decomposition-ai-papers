import sys,itertools; sys.path.insert(0,sys.argv[1]); W=sys.argv[1]; sys.argv=['x']
import runW,confU
from collections import Counter
C=runW.allcases(); P=runW.pats(); print('patterns',len(P),'cases',len(C),'distinct',len({runW.name(c) for c in C}))
M={' '.join(''.join(map(str,s)) for s in p):p for p in confU.meets(8,5,6)}; tot=0; same=True
for w in P:                                             # own: every root, every degree vector, classes under ALL renamings of the 8 lines that fix the pattern
    S=M[w]; aut=[q for q in itertools.permutations(range(8)) if tuple(sorted(tuple(sorted(q[l] for l in s)) for s in S))==S]; cl=set()
    for r in range(8):
        at=[s for s in S if r in s]; f=sum(len(s)-1 for s in at)
        for a in itertools.product((3,4,5),repeat=len(at)):
            if any(d<len(s) for d,s in zip(a,at)): continue
            for b in itertools.combinations_with_replacement((3,4,5),4-len(at)):
                if 5<=f+sum(2*(d-3) for d in a+b)<=6: cl.add(min((q[r],tuple(sorted((tuple(sorted(q[l] for l in s)),d) for s,d in zip(at,a))),b) for q in aut))
    mine={min((q[c[1]],tuple(sorted((tuple(sorted(q[l] for l in s)),d) for s,d in zip([s for s in S if c[1] in s],c[2]))),tuple(c[2][len([s for s in S if c[1] in s]):])) for q in aut) for c in C if c[0]==S}; tot+=len(cl); same&=mine==cl
print('own classes',tot,'equal',same)
