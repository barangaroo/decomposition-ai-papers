"""Finite full-group test for the two Sp4 families. No asymptotic extrapolation."""
from math import gcd
import sys
sys.dont_write_bytecode = True
from sp4_tensor import X,Y,Z,T,act,line,add
from sp4_audit import dimension

if not __debug__:
    sys.exit("Run without -O.")


def insert(basis,v):
    while v:
        p = max(v)
        if p not in basis:
            basis[p] = v
            return True
        old = basis[p]
        c,d = v[p],old[p]
        u = {m:d*x for m,x in v.items()}
        for m,x in old.items():
            add(u,m,-c*x)
        if u:
            g = gcd(*u.values())
            if g>1:
                u = {m:x//g for m,x in u.items()}
        v = u
    return False


def span(V):
    pivots = {}
    for v in V:
        insert(pivots,v)
    return list(pivots.values())


def meet(U,V):
    # A zero sum of independent lists gives their common vector
    # by retaining the contribution from the left list.
    basis = {}
    common = []
    for side in [U,V]:
        for v in side:
            left = dict(v) if side is U else {}
            while v:
                p = max(v)
                if p not in basis:
                    basis[p] = (v,left)
                    break
                w,y = basis[p]
                a,b = w[p],v[p]
                v = {m:a*c for m,c in v.items()}
                left = {m:a*c for m,c in left.items()}
                for m,c in w.items():
                    add(v,m,-b*c)
                for m,c in y.items():
                    add(left,m,-b*c)
                if left or v:
                    g = gcd(*v.values(),*left.values())
                    if g>1:
                        v = {m:x//g for m,x in v.items()}
                        left = {m:x//g for m,x in left.items()}
            if not v:
                assert left
                common.append(left)
    assert len(common)==len(U)+len(V)-len(basis)
    assert len(span(common))==len(common)
    return common


def switch(v,indices):
    out = {}
    for w,c in v.items():
        cols = []
        for col in w:
            word = []
            for i in col:
                if i%2 in indices:
                    c *= -1 if i>=2 else 1
                    i = (i+2)%4
                word.append(i)
            if word != sorted(word):
                c = -c
            cols.append(tuple(sorted(word)))
        add(out,tuple(sorted(cols)),c)
    return out


def exchange(v):
    # Exchange the two hyperbolic pairs, preserving their orientations.
    out = {}
    for w,c in v.items():
        cols = []
        for col in w:
            word = [i^1 for i in col]
            if word != sorted(word):
                c = -c
            cols.append(tuple(sorted(word)))
        add(out,tuple(sorted(cols)),c)
    return out


def test(short,M,B,mutate):
    p = {}
    queue = [line(short,M,B)]
    while queue:
        v = queue.pop()
        if insert(p,v):
            for f in ((X,Y,Z) if short else (Z,Y,T)):
                queue.append(act(f,v))
    s = list(p.values())
    assert s
    n = dimension(M,B) if short else dimension(B,M)
    assert len(s)<n
    # Each switch interchanges e_i with f_i and f_i with -e_i.
    opp = [switch(v,() if mutate else (0,1)) for v in s]
    assert len(span(opp)) == len(s)
    t = meet(s,opp)
    assert len(t)==M+1<len(s),"unexpected opposite pair rank"
    third = [exchange(v) if short else switch(v,(0,)) for v in s]
    rest = meet(t,third)
    assert len(rest)==0, "the third flag did not remove the pair"
    return n,len(s),len(t),len(rest)


if __name__=="__main__":
    for short in (True,False):
        for B in ([1,2,3] if short else [2,4]):
            for M in sorted(set([B,B+1,2*B])):
                print(1 if short else 2,M,B,*test(short,M,B,"--mutate" in sys.argv),flush=True)
    print("14 opposite pairs had intersection dimension M+1. All third intersections vanished.")
