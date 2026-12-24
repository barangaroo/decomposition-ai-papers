# all size/degree data, step (1), own model
from itertools import product
from math import comb
sol=[]
def rec(k,left,ones,pairs,acc):
    if ones>k*left and k>=0: return
    if left:
        q,r=divmod(ones,left)
        if (left-r)*comb(q,2)+r*comb(q+1,2)>pairs: return
    if k<0:
        if left==0 and ones==0: sol.append((tuple(acc),pairs))
        return
    for x in range(left+1):
        if x*k>ones or x*comb(k,2)>pairs: break
        rec(k-1,left-x,ones-x*k,pairs-x*comb(k,2),acc+[(k,x)])
rec(20,32,126,190,[])
print("size vectors",len(sol))
for a,D in sol:
    d=dict(a)
    print({k:x for k,x in a if x},"D=",D, "sizes>=6" if any(d[k] for k in range(6,21)) else "", "5x5>=14-2D" if 5*d[5]>=14-2*D else "killed by 5x5")
# lemma (0)
s0=[]
sol.clear(); rec(19,32,121,171,[]); print("19 pts:",[({k:x for k,x in a if x},D) for a,D in sol])
