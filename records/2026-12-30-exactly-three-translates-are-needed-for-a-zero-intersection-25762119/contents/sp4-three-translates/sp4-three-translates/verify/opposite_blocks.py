"""Independent finite opposite-flag check by a joint block matrix over Q."""
from collections import defaultdict
from itertools import combinations
from math import gcd
import sys

if not __debug__:
    sys.exit("Run without -O.")

# Polynomial coordinates x_i and Pluecker generators p_ij, one-based.
cols = [(i,) for i in range(1,5)]+list(combinations(range(1,5),2))
negative = [
    [(1,2,1),(4,3,-1)],[(2,4,1)],[(1,4,1),(2,3,1)],[(1,3,1)]
]


def derivation(entries):
    moves = []
    for i,m in enumerate(cols):
        for a,b,c in entries:
            if a not in m or b in m:
                continue
            t = tuple(b if l==a else l for l in m)
            moves.append((i,cols.index(tuple(sorted(t))),c if t==tuple(sorted(t)) else -c))
    def apply(v):
        out = defaultdict(int)
        for powers,coef in v.items():
            for i,j,c in moves:
                if powers[i]:
                    k = list(powers)
                    k[i] -= 1
                    k[j] += 1
                    out[tuple(k)] += powers[i]*coef*c
        return {x:y for x,y in out.items() if y}
    return apply


roots = list(map(derivation,negative))
positive = [derivation([(j,i,s) for i,j,s in f]) for f in negative[:2]]


def difference(x,c,y,d):
    ans = {k:v*c for k,v in x.items()}
    for k,v in y.items():
        ans[k] = ans.get(k,0)-d*v
        if not ans[k]:
            del ans[k]
    return ans


def compress(vectors):
    # Integer elimination, smallest exponent pivot.
    pivots = {}
    for x in vectors:
        while x:
            i = min(x)
            if i not in pivots:
                pivots[i] = x
                break
            row = pivots[i]
            x = difference(x,row[i],row,x[i])
            if x:
                h = gcd(*x.values())
                x = {k:v//h for k,v in x.items()}
    return list(pivots.values())


def find_line(short,M,B):
    a,b = (M,B) if short else (B,M)
    top = (a,0,0,0,b,0,0,0,0,0)
    grid = {(0,0):[{top:1}]}
    for i in range(B+1):
        for j in range(1+(B if short else B//2)):
            if not i+j:
                continue
            grid[i,j] = compress([roots[0](v) for v in grid.get((i-1,j),[])] +
                                 [roots[1](v) for v in grid.get((i,j-1),[])])
    # At weight (M,0) or (M,M), compute the Levi raising kernel by
    # elimination on the graph of the raising operation.
    lev = 1 if short else 0
    graph = []
    for v in grid[i,j]:
        g = {(1,k):c for k,c in v.items()}
        g.update({(0,k):c for k,c in positive[lev](v).items()})
        graph.append(g)
    answers = [{k[1]:c for k,c in u.items()} for u in compress(graph) if min(u)[0]==1]
    assert len(answers)==1 and not roots[lev](answers[0])
    return answers[0]


def change(signed):
    factors = []
    for c in cols:
        x = [signed[i-1] for i in c]
        p = tuple(sorted(map(abs,x)))
        sign = (-1)**(sum(j<0 for j in x)+int(list(map(abs,x))!=list(p)))
        factors.append((cols.index(p),sign))
    def apply(v):
        ans = {}
        for k,c in v.items():
            a = [0]*10
            for e,(j,s) in zip(k,factors):
                a[j]=e
                c*=s**e
            ans[tuple(a)] = c
        return ans
    return apply


def test(short,M,B,mutate):
    lane = [find_line(short,M,B)]
    # Generate with the three radical generators, in a fixed order.
    for j in ((3,2,0) if short else (1,2,3)):
        next_lane = []
        for v in lane:
            while v:
                next_lane.append(v)
                v = roots[j](v)
        lane = compress(next_lane)
    w = change((3,4,-1,-2))
    q = change((2,1,4,3) if short else (3,2,-1,4))
    if mutate:
        q = w
    y = list(map(w,lane))
    z = list(map(q,lane))
    r = len(lane)
    pair = 2*r-len(compress(lane+y))
    assert pair == M+1
    # Columns of (u,v,w) -> (u-v,u-w). Signs on columns do not affect rank.
    joint = [{(i,k):c for k,c in v.items() for i in (0,1)} for v in lane]
    joint.extend({(i,k):c for k,c in v.items()} for i,T in enumerate([y,z]) for v in T)
    assert len(compress(joint)) == 3*r, "joint map has a kernel"
    return r


if __name__=="__main__":
    cases = [(1,1,1),(1,2,1),(1,2,2),(1,3,2),(1,4,2),(1,3,3),(1,4,3),(1,6,3),
             (0,2,2),(0,3,2),(0,4,2),(0,4,4),(0,5,4),(0,8,4)]
    sizes = [test(*args,"--mutate" in sys.argv) for args in cases]
    assert sizes == [9,19,31,52,80,74,110,210,29,54,90,135,199,501]
    print("14 joint maps injective, total columns",3*sum(sizes))
