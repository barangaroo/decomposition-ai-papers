"""Evaluate individual entries without allocating the square witness. Python 3.9+."""
from itertools import product
from math import prod
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Verification requires assertions. Rerun without -O.")

sys.path.insert(0,str(Path(__file__).resolve().parent))
from mixed import local


def digits(radices,n):
    assert isinstance(n,int) and n>=0
    ans = []
    for s in reversed(radices):
        n,d = divmod(n,s)
        ans.append(d)
    assert n==0
    return ans[::-1]


def entry(radices,t,i,j,adjust=True):
    """Entry of the rank-t matrix. Set adjust=False for minimum prefix ranks."""
    assert all(type(s) is int and s>=2 for s in radices)
    n = prod(radices)
    assert type(t) is int and 0<=t<=n and 0<=i<n and 0<=j<n
    if t==n:
        return int(i==j)
    lower,upper,parity = 0,1,0
    for s,r,x,y in zip(radices,digits(radices,t),digits(radices,i),digits(radices,j)):
        def step(k):
            if k==0:
                return lower if x==y else 0
            if k==s:
                return upper if x==y else 0
            M = local(s,k)
            flip = adjust and 0<r<s-1 and parity and M[-1][0]<0
            return (-1 if flip else 1)*M[x][y]*(upper if x<=y else upper-lower)
        lower,upper = step(r),step(r+1)
        parity = (parity*s+x+y)%2
    return lower


def scaled_entry(radices,t,i,j,d):
    """Return (coefficient, exponent) representing coefficient times base^exponent."""
    assert type(d) is int and d>=1
    return entry(radices,t,i,j),d*(i-j)


def main():
    from mixed import witness
    from check import binary_rank, check_ranks, prime_digits, rank, rearrangements
    from stress import rational_dimension
    matrices = boundaries = 0
    for rs in [prime_digits(n) for n in range(2,33)]+[(2,2,2,2,2,2),(3,3,3,3),
                                                        (4,3,2),(3,2,3),(7,7)]:
        n = prod(rs)
        for t in range(1,n+1):
            A = [[entry(rs,t,i,j,False) for j in range(n)] for i in range(n)]
            B = witness(rs,t)
            assert all(entry(rs,t,i,j)==B[i][j] for i,j in product(range(n),repeat=2))
            check_shape_unadjusted(A,t)
            check_ranks(A,t,list(rearrangements(rs)))
            for k in range(1,len(rs)):
                Q,S = prod(rs[:k]),prod(rs[k:])
                expected = 1 if t<=S or t%S==0 else 2
                for mat in (A,B):
                    flat = [[mat[u*S+x][v*S+y] for x,y in product(range(S),repeat=2)]
                            for u,v in product(range(Q),repeat=2)]
                    if mat is A:
                        assert rank(flat)==binary_rank(flat)==expected
                        if n<=18:
                            assert rational_dimension({(r,c):value for r,row in enumerate(flat)
                                                       for c,value in enumerate(row) if value})==expected
                    else:
                        assert rank(flat)<=4
                boundaries += 1
            matrices += 1
    # The two constructions differ in the energy guarantee.
    rs = (3,3,3,3)
    assert sum(entry(rs,4,i,i+1,False)**2 for i in range(80))==86
    assert sum(entry(rs,4,i,i+1,True)**2 for i in range(80))<=80
    assert (matrices,boundaries)==(763,1382)
    print(matrices,"matrices and",boundaries,"prefix positions checked")
    print("Unadjusted size 81 rank 4 has first upper squared sum 86")
    # Six hundred forty digits. Check structure without ever storing 7^640 entries.
    rs = (7,)*640
    n,t = 7**640,(7**640-1)//2
    i = n//4
    assert n.bit_length()>1700
    assert scaled_entry(rs,t,i,i,3)==(1,0)
    assert entry(rs,t,i,i-1)==0
    assert entry(rs,t,0,n-t-1) in (0,-1,1)
    assert abs(entry(rs,t,0,n-t))==1
    assert entry(rs,t,0,n-t+1)==0
    print("Individual entries evaluated for 640 digits of size 7")


def check_shape_unadjusted(A,t):
    n = len(A)
    assert all(row[i]==1 for i,row in enumerate(A))
    assert all(not x or (j-i)%n<=n-t
               for i,row in enumerate(A) for j,x in enumerate(row))


if __name__=="__main__":
    main()
