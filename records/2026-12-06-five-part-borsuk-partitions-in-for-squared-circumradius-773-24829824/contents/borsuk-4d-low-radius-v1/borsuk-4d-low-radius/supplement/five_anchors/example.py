from fractions import Fraction as F
from itertools import combinations

def norm2(p): return sum(x*x for x in p)
def dist2(p,q): return norm2([x-y for x,y in zip(p,q)])

p = [[F(k,1000)*(F(i==j)-F(1,5)) for j in range(5)]
     for i,k in enumerate([662,660,658,656,654])]
s = [[F(995,1000)*x for x in a] for a in p]
v = [F(i,4) for i in [1,1,-1,-1,0]]
K = p+s+[v,[-x for x in v]]
edges = sorted(dist2(a,b) for a,b in combinations(K,2))
assert edges[-2] < edges[-1] == 1
anchor = sorted(dist2(a,b) for a,b in combinations(s,2))
assert F(9216,10000)**2 < anchor[0] and anchor[-1] < F(9302,10000)**2
assert sum(dist2(a,b) for a,b in combinations(p,2))/25 == F(346376,10**6)
assert max(map(norm2,K)) == F(3505952,10**7)
print('Exact anchor distances, unit diameter and radius bounds hold.')
