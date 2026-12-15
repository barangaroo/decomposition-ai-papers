from itertools import permutations, product
from math import factorial
from fractions import Fraction
n=3
clauses=[(v,s) for v in permutations(range(n),3) for s in product([False,True],repeat=3)]
assigns=list(product([False,True],repeat=n))
viol=lambda sig,c: all(sig[c[0][j]]==c[1][j] for j in range(3))  # author's Violates
forb=[[a for a in assigns if viol(a,c)] for c in clauses]
assert len(clauses)==48 and all(len(f)==1 for f in forb)
from collections import Counter
cnt=Counter(f[0] for f in forb); assert set(cnt.values())=={6}
unsat=factorial(8)*6**8; tot=48**8
print("clauses",len(clauses),"each forbids 1; each assignment forbidden by",set(cnt.values()))
print("n=3,M=8 unsat fraction =",Fraction(unsat,tot), "=", unsat,"/",tot)
# M=1,2 brute force
for M in (1,2):
    s=sum(1 for F in product(clauses,repeat=M) if any(all(not viol(a,c) for c in F) for a in assigns))
    print("n=3 M=%d sat %d / %d"%(M,s,48**M))
print("853357*1000//200000 =",853357*1000//200000, " 1067*1000//250 =",1067*1000//250)
