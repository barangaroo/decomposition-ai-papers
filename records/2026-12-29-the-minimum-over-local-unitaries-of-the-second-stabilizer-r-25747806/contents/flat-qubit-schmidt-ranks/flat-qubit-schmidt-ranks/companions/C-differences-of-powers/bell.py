"""Integer checks for the two-register norm, the punctured cube and Pauli counts."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
import sys

if not __debug__:
    raise SystemExit("Run without -O.")


def mul(a, b):
    x, y = a
    c, d = b
    return x*c-y*d, x*d+y*c


def bar(a):
    return a[0], -a[1]


def total(xs):
    a = b = 0
    for x, y in xs:
        a += x
        b += y
    return a, b


def words(d):
    for i, j, k, h in product(range(d), repeat=4):
        yield (i, i^j, i^k, i^j^k, i^h, i^j^h, i^k^h, i^j^k^h)


def pauli_squares(v):
    for h,k in product(range(len(v)), repeat=2):
        z = ((a, -b) for a,b in v)
        vals = [mul(v[i^h], w) for i,w in enumerate(z)]
        x,y = total(mul(t,((-1)**((i&k).bit_count()),0)) for i,t in enumerate(vals))
        yield x*x+y*y


def trace_squares(m):
    d = len(m)
    t = {}
    for h,k in product(range(d),repeat=2):
        x,y = total(mul(m[i][i^h],((-1)**((i&k).bit_count()),0)) for i in range(d))
        t[h,k] = x*x+y*y
    return t


def tensor(m):
    d = len(m)
    cubes = list(words(d))
    sums = [[0,0],[0,0]]
    for u,v in product(cubes, repeat=2):
        z = (1,0)
        for j in [2,3,4,5,6,7,0,1]:
            if j==0 and u[0]==v[0] and u[1]==v[1]:
                for i in range(2):
                    sums[0][i] += z[i]
            t=m[u[j]][v[j]]
            z = mul(z, bar(t) if j.bit_count()%2 else t)
            if z==(0,0):
                break
        for i in range(2):
            sums[1][i] += z[i]
    assert sums[0][1]==sums[1][1]==0
    return sums[0][0], sums[1][0]


def gram(vs):
    return [[total(mul(x,bar(y)) for x,y in zip(a,b)) for b in vs] for a in vs]


def identities(m):
    d = len(m)
    six,eight=tensor(m)
    raw=sum(t*t for t in pauli_squares(sum(m,[])))
    assert d*d*eight==raw
    t=trace_squares(m)
    cubic=sum(a*b*t[i^k,j^l] for (i,j),a in t.items() for (k,l),b in t.items())
    bell=0
    for h,k in t:
        r=sum((-1)**((h&j).bit_count()+(k&i).bit_count())*a for (i,j),a in t.items())
        assert r>=0 and r%d==0
        bell+=(r//d)**3
    assert d*d*six==cubic and d*six==bell, "bad punctured cube"
    return six,eight


def blocks():
    counts = Counter()
    for u,v in product(words(2),repeat=2):
        counts[tuple(sum(i+j==t for i,j in zip(u,v)) for t in range(3))] += 1
    assert counts=={(8,0,0):1,(0,0,8):1,(4,0,4):14,(0,8,0):16,
                    (4,4,0):28,(0,4,4):28,(2,4,2):168}
    if '--mutate' in sys.argv:
        counts[(0,8,0)]-=1
    assert sum(counts.values())==256, "omitted affine maps"
    for d in (4,8,16,32):
        r=3*d//4
        # Select a plane and count allowed translations.
        count=0
        for i,j,k in product(range(r),repeat=3):
            h=i^j^k
            if h<r:
                count += sum((i^b)<r and (j^b)<r and (k^b)<r and (h^b)<r
                             for b in range(d))
        assert count==45*(d//4)**4 and Q(count,r**4)==Q(5,9)


if __name__=='__main__':
    blocks()
    mats = []
    for d in [2,4]:
        for k in range(1,d+1):
            mats.append([[(int(i==j<k),0) for i in range(d)] for j in range(d)])
        for k in [1,2,4]:
            vs=[[((i+j*j+2*k)%5-2, (i*i*j-i+j+k)%3-1)
                 for j in range(k)] for i in range(d)]
            mats.append(gram(vs))
    for m in mats:
        six,eight=identities(m)
        r=sum(row[i][0] for i,row in enumerate(m))
        assert eight<=r*r*six  # rescale by a uniform operator-norm bound
    assert len(mats)==12
    print("12 Gram matrices and 256 affine pairs checked exactly")
    print("sharp flat values checked through rank 24")
