"""Integer rank witnesses for every partial transpose. Python 3.9+, stdlib."""
from functools import lru_cache
from math import prod

if not __debug__:
    raise SystemExit("Verification requires assertions. Rerun without -O.")

def frame(s, r):
    """r by s TU frame, all cyclic windows of length r unimodular."""
    assert 1 <= r <= s
    if s == r:
        return [[int(i == j) for j in range(r)] for i in range(r)]
    if 2*r <= s:
        times = (s-r)//r
        small = frame(s-times*r,r)
        return [a*times+b for a,b in zip(frame(r,r),small)]
    k = s-r
    dual = frame(s,k)
    return [a + [-b[k+i] for b in dual] for i,a in enumerate(frame(r,r))]

@lru_cache(None)
def local(s, r):
    """Cyclic interpolation, normalized along the nonwrapping first diagonal."""
    assert 0 < r < s
    u = frame(s,r)
    out = []
    for i in range(s):
        # Reduce the selected window to identity with integral row operations.
        rows = [a[:] for a in u]
        for j in range(r):
            k = (i-j)%s
            pivot = next(l for l in range(j,r) if rows[l][k])
            rows[j],rows[pivot] = rows[pivot],rows[j]
            assert abs(rows[j][k]) == 1
            if rows[j][k]<0:
                rows[j] = [-x for x in rows[j]]
            for l in range(r):
                if l != j and rows[l][k]:
                    c = rows[l][k]
                    rows[l] = [x-c*y for x,y in zip(rows[l],rows[j])]
        out.append(rows[0])
    # Rotate a nonzero first offset to (0,1) when there is one.
    # For a prime alphabet the proof guarantees such an offset.
    start = next((i for i in range(s) if out[i][(i+1)%s]), 0)
    out = [[out[(i+start)%s][(j+start)%s] for j in range(s)] for i in range(s)]
    signs = [1]
    for i in range(s-1):
        signs.append(signs[-1]*(out[i][i+1] or 1))
    return tuple(tuple(x*signs[i]*signs[j] for j,x in enumerate(a))
                 for i,a in enumerate(out))


def inflate(matrix, s):
    return tuple(tuple(matrix[i//s][j//s] if (i-j)%s==0 else 0
                       for j in range(len(matrix)*s)) for i in range(len(matrix)*s))


@lru_cache(24)
def pair(radices, a):
    """Two matrices of ranks a and a+1. Use sorted primes for the energy theorem."""
    assert isinstance(radices, tuple) and all(type(s) is int and s>=2 for s in radices)
    p = prod(radices)
    assert type(a) is int and 0<=a<p
    if not radices:
        return ((0,),), ((1,),)
    s = radices[-1]
    m,r = divmod(a,s)
    small,big = pair(radices[:-1],m)

    def matrix(k):
        if k==0:
            return inflate(small,s)
        if k==s:
            return inflate(big,s)
        block = local(s,k)
        flip = 0<r<s-1 and block[-1][0]<0

        def entry(i,j):
            u,x = divmod(i,s)
            v,y = divmod(j,s)
            c = big[u][v] - (small[u][v] if x>y else 0)
            return (-1 if flip and (u-v)%2 else 1)*c*block[x][y]

        return tuple(tuple(entry(i,j) for j in range(p)) for i in range(p))

    return matrix(r),matrix(r+1)


def witness(radices, a):
    """Return the first member unless the full-rank endpoint is requested."""
    n = prod(radices)
    return pair(radices,n-1)[1] if a==n else pair(radices,a)[0]


def scaled(radices, a, d, base=2):
    """Return base^b times the rational witness. No rational rounding."""
    assert type(base) is int and base>=2 and type(d) is int and d>=1
    w = prod(radices)-a
    assert w>0 and a>=1
    def convert(i,j,v):
        if v==0:
            return 0
        assert w+i-j>=0
        return v*base**(d*(w+i-j))
    return tuple(tuple(convert(i,j,x) for j,x in enumerate(row))
                 for i,row in enumerate(witness(radices,a)))
