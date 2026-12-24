# Equivalence invariants for the 13 codes: cov2/cov3 (number of 2-/3-subsets of coordinates covered by
# weight-8 supports), and sorted multiset of per-coordinate weight-8 degrees; plus triple-intersection profile.
import sys, itertools, collections
L=open(sys.argv[1]).read().split(); m=int(L[0]); rows=[[int(x) for x in L[1+8*i:9+8*i]] for i in range(m)]
for i,r in enumerate(rows):
    W=[]
    for mask in range(1,256):
        x=0
        for j in range(8):
            if mask>>j&1: x^=r[j]
        W.append(x)
    W8=[w for w in W if bin(w).count('1')==8]
    c2=set(); c3=set()
    for w in W8:
        S=[p for p in range(21) if w>>p&1]
        c2.update(itertools.combinations(S,2)); c3.update(itertools.combinations(S,3))
    deg=sorted(sum(1 for w in W8 if w>>p&1) for p in range(21))
    inter=collections.Counter(bin(a&b).count('1') for a,b in itertools.combinations(W8,2))
    print(i,len(W8),'cov2',len(c2),'cov3',len(c3),'deg',deg,'pairint',sorted(inter.items()))
