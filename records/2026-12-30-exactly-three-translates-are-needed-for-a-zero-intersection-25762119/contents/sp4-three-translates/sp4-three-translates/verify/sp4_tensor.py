"""Build the low-grade witnesses in literal tensor modules of Sp4 over Q."""
from functools import lru_cache
from itertools import product
from math import comb
import sys

if not __debug__:
    sys.exit("Run without -O.")

# e_1,e_2,f_1,f_2. Action entries (row,column,coefficient).
X = ((1,0,1),(2,3,-1))
Y = ((3,0,1),(2,1,1))
Z = ((2,0,1),)
T = ((3,1,1),)
signs = ((1,0),(0,1),(-1,0),(0,-1))


def tr(root):
    return tuple((j,i,c) for i,j,c in root)


def add(out,m,v):
    if v:
        out[m] = out.get(m,0)+v
        if not out[m]:
            del out[m]


@lru_cache(maxsize=None)
def changes(root,col):
    out = {}
    for i,j,c in root:
        if j in col and i not in col:
            pair = tuple(sorted(i if k==j else k for k in col))
            n = sum(min(i,j)<k<max(i,j) for k in col)
            add(out,pair,(-1)**n*c)
    return tuple(out.items())


def act(root,v):
    out = {}
    for word,s in v.items():
        for h,col in enumerate(word):
            for new,c in changes(root,col):
                add(out,tuple(sorted(word[:h]+(new,)+word[h+1:])),s*c)
    return out


def line(short,M,B,mutate=False):
    # Multiply the invariant tensor B or B/2 times before applying PBW.
    k = B if short else B//2
    alphabet = [(X,1,1),(Y,0,-1)] if short else [(Z,0,1),(Y,1,1),(T,2,1)]
    out = {}
    for term in product(alphabet,repeat=k):
        j = sum(r[1] for r in term)
        if mutate and j==0:
            continue
        if short:
            base = [(0,)]*M+[(0,1)]*(B-j)+[(0,3)]*j
        else:
            base = [(0,)]*(B-j)+[(1,)]*j+[(0,1)]*M
        v = {tuple(sorted(base)):1}
        c = 1
        for root,_,s in reversed(term):
            v = act(root,v)
            c *= s
        for m,vv in v.items():
            add(out,m,c*vv)
    return out


def test(short,M,B,mutate):
    assert 0 < B <= M and (short or B%2==0)
    v = line(short,M,B,mutate)
    assert v
    for word in v:
        wt = tuple(sum(signs[h][i] for col in word for h in col) for i in [0,1])
        assert wt == (M,0 if short else M)
    lev,off = (T,X) if short else (X,T)
    assert not act(lev,v) and not act(tr(lev),v), "Levi invariance broken"
    assert act(tr(off),v), "positive direction outside parabolic required"
    # Test independence of all ordered products inside the available
    # grade range, using integer pivot elimination, no reductions mod p.
    pivot = {}
    roots = [X,Y,Z] if short else [Z,Y,T]
    limit = M-(B if short else B//2)
    for a,b,c in product(range(limit+1),repeat=3):
        if a+b+(2 if short else 1)*c > limit:
            continue
        u = v.copy()
        for root,power in zip(roots,(a,b,c)):
            for _ in range(power):
                u = act(root,u)
        while u and max(u) in pivot:
            m = max(u)
            w = pivot[m]
            z = {i:w[m]*v0 for i,v0 in u.items()}
            for i,v0 in w.items():
                add(z,i,-u[m]*v0)
            u=z
        assert u
        pivot[max(u)]=u
    expected = (sum(comb(2+limit-2*j,2) for j in range(1+limit//2))
                if short else comb(3+limit,3))
    assert len(pivot)==expected
    return len(v),len(pivot)


if __name__=="__main__":
    trials = [(True,2,1),(False,2,2)] if "--base" in sys.argv else [
        (short,B+extra,B) for short in (True,False)
        for B in [1,2,3,4] if short or B%2==0 for extra in range(3)]
    results = [test(*case,"--mutate" in sys.argv) for case in trials]
    print("tensor lines",len(results),"terms",sum(u for u,v in results),
          "independent columns",sum(v for u,v in results))
