"""Exact checks on unscaled integer matrices. Standard library, Python 3.9+."""
from itertools import product
from math import gcd, prod
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Verification requires assertions. Rerun without -O.")

sys.path.insert(0,str(Path(__file__).resolve().parent))
from mixed import local, pair


def rank(matrix):
    """Rational rank by primitive integer row operations, allowing skipped columns."""
    pivots = {}
    for raw in matrix:
        row = list(raw)
        for j,x in enumerate(row):
            if not x:
                continue
            if j not in pivots:
                pivots[j] = row
                break
            u = pivots[j]
            c = gcd(x,u[j])
            a,b = u[j]//c, x//c
            row[j:] = [v*a-w*b for v,w in zip(row[j:],u[j:])]
            g = gcd(*row[j:])
            if g>1:
                row[j:] = [v//g for v in row[j:]]
    return len(pivots)


def binary_rank(matrix):
    """Gaussian elimination in F_2, packed by rows."""
    piv = {}
    for row in matrix:
        x = sum((v & 1)<<j for j,v in enumerate(row))
        while x:
            if x.bit_length() not in piv:
                piv[x.bit_length()] = x
                break
            x ^= piv[x.bit_length()]
    return len(piv)


def prime_digits(n):
    r = []
    for t in range(2,n+1):
        while n%t==0:
            r.append(t)
            n //= t
    return tuple(r)


def rearrangements(radices):
    """Precompute the addends of each word contributed by the swapped digits."""
    n = prod(radices)
    for flags in product((0,1),repeat=len(radices)):
        selected = [0]*n
        for j,s in enumerate(radices):
            if flags[j]:
                w = prod(radices[j+1:])
                for i in range(n):
                    selected[i] += (i//w%s)*w
        yield selected


def exchange(matrix,selected):
    return [[matrix[i-u+v][j-v+u] for j,v in enumerate(selected)]
            for i,u in enumerate(selected)]


def audit_masks(radices,actions):
    """Use explicit words to certify the complete set of index permutations."""
    words = list(product(*(range(s) for s in radices)))
    index = {word:i for i,word in enumerate(words)}
    n = len(words)
    count = 1<<len(radices)
    assert len(actions)==count and len({tuple(v) for v in actions})==count
    grid = [[(i,j) for j in range(n)] for i in range(n)]
    for code,selected in enumerate(actions):
        flags = tuple((code>>k)&1 for k in reversed(range(len(radices))))
        def splice(u,v):
            return index[tuple(b if f else a for a,b,f in zip(u,v,flags))]
        expected = [splice(words[0],w) for w in words]
        assert list(selected)==expected
        moved = exchange(grid,selected)
        assert len(moved)==n
        for i,u in enumerate(words):
            assert len(moved[i])==n
            for j,v in enumerate(words):
                assert moved[i][j]==(splice(u,v),splice(v,u))


def check_energy(matrix,k):
    # Each finite prefix of sum_h (n - sum_i B[i,i+h]^2) z^(h-1)
    # is nonnegative at z=1/k. Summation by parts gives every 0<=z<=1/k.
    n = len(matrix)
    slack = 0
    for h in range(1,n):
        slack = slack*k+n-sum(matrix[i][i+h]**2 for i in range(n-h))
        assert slack>=0, (n,k,h,slack)


def check_shape(mat,a):
    n = len(mat)
    assert all(len(row)==n for row in mat)
    for i,row in enumerate(mat):
        assert row[i]==int(a>0)
        for j,v in enumerate(row):
            if v:
                assert type(v) is int and a and (j-i)%n<=n-a
                if i<j:
                    assert abs(v)<=max(1,j-i-1)


def check_ranks(mat,a,actions):
    for selected in actions:
        X = exchange(mat,selected)
        assert binary_rank(X)==a
        assert rank(X)==a


def check_pair(radices,a,actions,energy):
    n = prod(radices)
    low,high = pair(radices,a)
    for mat,t in ((low,a),(high,a+1)):
        check_shape(mat,t)
        check_ranks(mat,t,actions)
        if energy:
            check_energy(mat,4)
    delta = [[v-u for u,v in zip(x,y)] for x,y in zip(low,high)]
    assert all(abs(delta[i][i+1])<=1 for i in range(n-1))
    if energy and radices:
        check_energy(delta,4**radices[-1])


def main():
    nlocal = 0
    for s in range(2,32):
        for r in range(1,s):
            A = local(s,r)
            assert all(abs(x)<=1 for row in A for x in row)
            assert all(A[i][i+1] in (0,1) for i in range(s-1))
            if gcd(s,r)==1:
                assert A[0][1]==1
            check_shape(A,r)
            assert all(abs(A[i][(i-r)%s])==1 for i in range(s))
            L = [[x if j<i else 0 for j,x in enumerate(row)] for i,row in enumerate(A)]
            assert rank(A)==r==binary_rank(A)
            assert rank(L)==s-r==binary_rank(L)
            nlocal += 1
    assert nlocal==465
    print(nlocal,"local digit matrices, including every pair with 2 <= s <= 31",flush=True)
    families = [prime_digits(n) for n in range(1,51)]
    families += [(2,)*6,(3,)*4,(2,2,2,3,5)]
    families += [(3,2),(4,3),(3,4,2),(5,3,2),(2,3,4,5)]
    pairs = ranks = 0
    for radices in families:
        n = prod(radices)
        actions = list(rearrangements(radices))
        audit_masks(radices,actions)
        idx = range(n) if n<=81 else (0,1,29,43,59,60,74,96,118,119)
        for a in idx:
            check_pair(radices,a,actions,radices==prime_digits(n))
            pairs += 1
            ranks += 2*len(actions)
    assert len(families)==len(set(families))==58
    assert (pairs,ranks)==(1512,31490)
    print(pairs,"adjacent pairs checked in",len(families),"digit lists")
    print(ranks,"partial transposes checked over Q and F_2")
    print("All ranks included for every sorted prime factorization through size 50.")


if __name__=="__main__":
    main()
