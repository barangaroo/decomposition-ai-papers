"""Exact expansion into separate row and column vectors for every digit."""
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Verification requires assertions. Rerun without -O.")

sys.path.insert(0,str(Path(__file__).resolve().parent))
from mixed import local, witness


def unit(s,x):
    return tuple(int(j==x) for j in range(s))


@lru_cache(None)
def factors(s,k):
    """Integral factorizations of M_k and -L_k, via the triangular minor and rows."""
    M = local(s,k)
    # M = M[:, :k] (M[:k, :k]^-1 M[:k, :]).
    Y = [list(row) for row in M[:k]]
    for i in reversed(range(k)):
        for z in range(i+1,k):
            if M[i][z]:
                Y[i] = [a-M[i][z]*b for a,b in zip(Y[i],Y[z])]
    left = tuple((tuple(row[i] for row in M),tuple(Y[i])) for i in range(k))
    right = tuple((unit(s,i),tuple(-x if j<i else 0 for j,x in enumerate(M[i])))
                  for i in range(k,s))
    for split in (left,right):
        for x,y in product(range(s),repeat=2):
            val = sum(u[x]*v[y] for u,v in split)
            assert val==(M[x][y] if split is left else (-M[x][y] if y<x else 0))
    return left,right


def sign(term,radices):
    """Apply (-1)^prefix on both indices, distributing it over the prefix digits."""
    def flip(vector,stride):
        return tuple(-x if (i*stride)%2 else x for i,x in enumerate(vector))
    return tuple((flip(u,prod(radices[i+1:])),flip(v,prod(radices[i+1:])))
                 for i,(u,v) in enumerate(term))


def separate(radices,t):
    """Return factorizations for the rank pair. Each term is a tuple of vector pairs."""
    assert 0<=t<prod(radices)
    if not radices:
        return (), ((),)
    prefix,s = radices[:-1],radices[-1]
    m,r = divmod(t,s)
    low,high = separate(prefix,m)

    def terms(k):
        if k==0 or k==s:
            for term in low if k==0 else high:
                for x in range(s):
                    yield term+((unit(s,x),unit(s,x)),)
            return
        flip = 0<r<s-1 and local(s,k)[-1][0]<0
        for source,digit in zip((high,low),factors(s,k)):
            for term in source:
                head = sign(term,prefix) if flip else term
                for last in digit:
                    yield head+(last,)

    return tuple(terms(r)),tuple(terms(r+1))


def tensor_sum(terms,radices):
    n = prod(radices)
    ans = [[0]*n for _ in range(n)]
    # Expand sparse vector supports in Cartesian order.
    for term in terms:
        assert len(term)==len(radices)
        out = {(0,0):1}
        for (u,v),s in zip(term,radices):
            assert len(u)==len(v)==s
            nz = [(x,y,a*b) for x,a in enumerate(u) if a for y,b in enumerate(v) if b]
            out = {(i*s+x,j*s+y):z*w for (i,j),z in out.items() for x,y,w in nz}
        for (i,j),c in out.items():
            ans[i][j] += c
    return tuple(tuple(row) for row in ans)


def tiles(sizes,m):
    """Sizes of consecutive parts in the one alphabet which crosses m."""
    n = 1
    for s in sizes:
        if n*s>=m:
            k = (m+n-1)//n
            b,r = divmod(s,k)
            return n, [k]*(b-1)+[k+r]
        n *= s
    raise ValueError("m exceeds the alphabet product")


def tile_check():
    checks = 0
    for sizes in [(2,)*7,(3,5,7),(2,101),(97,2),(4,5,7,3),(107,)]:
        for m in range(2,prod(sizes)+1):
            Q,pieces = tiles(sizes,m)
            ns = [Q*s for s in pieces]
            assert all(m<=n<4*m for n in ns)
            assert prod(sizes)%sum(ns)==0
            q = 10*m*m
            for b in (0,1,q//2,3*q):
                for n in ns:
                    u = (b+q)//n
                    t = min(n,(q+u-1)//u)
                    assert u>=2*m and 1<=t<=n
                    if t<n:
                        assert t*u>=q and (n-t)*u<=b
                    # t/n <= q/(b+q) + 1/m + 8m/q, using integer arithmetic.
                    assert (t*(b+q)-n*q)*m*q <= n*(b+q)*(q+8*m*m)
                    checks += 1
    assert checks==9600
    print(checks,"block parameter checks")


def main():
    from check import prime_digits
    from stress import rejected
    count = 0
    for rs in [prime_digits(i) for i in range(2,51)]+[(3,)*4,(2,3,4,5),(4,3,2)]:
        n = prod(rs)
        for t in range(1,n):
            low,high = separate(rs,t)
            assert (len(low),len(high))==(t,t+1)
            assert tensor_sum(low,rs)==witness(rs,t)
            count += 1
    terms,_ = separate((7,7),17)
    def match(terms):
        assert tensor_sum(terms,(7,7))==witness((7,7),17)
    match(terms)
    rejected(lambda: match(terms[1:]))
    assert count==1447
    print(count,"ordinary tensor decompositions, including 17 products for size 49")
    tile_check()


if __name__=="__main__":
    main()
