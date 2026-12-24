"""Recompute all pair sums by integer cofactors. Only checks the supplied objects."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from fractions import Fraction as F
from itertools import combinations
from flint import fmpz_mat

def pair_sum(n,edges):
    # Each of m unweighted edges subsequently takes conductance 1/m^2.
    L=[[0]*n for _ in range(n)]
    for i,j in edges:
        assert 0<=i<j<n
        L[i][i]+=1
        L[j][j]+=1
        L[i][j]-=1
        L[j][i]-=1
    def minor(skip):
        keep=[i for i in range(n) if i not in skip]
        return int(fmpz_mat([[L[i][j] for j in keep] for i in keep]).det())
    t=minor([0])
    assert t>0
    return F(len(edges)**2 * sum(minor(ij) for ij in combinations(range(n),2)),t)

def cycle(n):
    return [(i,i+1) for i in range(n-1)]+[(0,n-1)]
def star(n):
    return [(0,i) for i in range(1,n)]
def check(n,edges,k):
    assert len(set(edges))==len(edges)
    assert pair_sum(n,edges)==k

if __name__=='__main__':
    for n in range(3,33):
        check(n,star(n),(n-1)**4)
        check(n,cycle(n),F(n**3*(n*n-1),12))
    for n,s,c in [(4,81,80),(5,256,250)]:
        check(n,star(n),s)
        check(n,cycle(n),c)
        assert c<s
        print(f'n={n} tree={s} cycle={c} difference={s-c}')
