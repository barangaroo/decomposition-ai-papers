"""Independent checks for Proposition 16 and Theorem 5: determinants, projector triples and box inequalities."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import product,combinations
from fractions import Fraction as Q
from random import Random
from argparse import ArgumentParser
import sys



def det(rows):
    if not rows:return 1
    return sum((-1)**j*v*det([r[:j]+r[j+1:] for r in rows[1:]])
               for j,v in enumerate(rows[0]) if v)


def bases(rows):
    r=len(rows[0])
    return [b for b in combinations(range(len(rows)),r) if det([rows[i] for i in b])]


def losses(rows,cost,ratio):
    # The valuation of a Gram determinant can be found by all its nonzero minors.
    # Rank on a row subset equals its maximum intersection with a row basis.
    bs=bases(rows)
    if not bs:return 0
    deg=min(sum(sum(cost[j]) for j in b) for b in bs)
    # Evaluate the layer integral directly by sorted bottleneck weights.
    bottleneck=[sorted(max(cost[j]) for j in b) for b in bs]
    integral=sum(min(level) for level in zip(*bottleneck))
    assert Q(deg)*ratio<=integral,"failed determinant budget"
    return 1


def transpose(a):
    return list(map(list,zip(*a)))


def mul(a,b):
    return [[sum(x*y for x,y in zip(u,v)) for v in transpose(b)] for u in a]


def dot(a,b):
    return sum(x*y for u,v in zip(a,b) for x,y in zip(u,v))


def projector(vectors):
    orth=[]
    for v in vectors:
        r=list(map(Q,v))
        for u in orth:
            c=dot([r],[u])/dot([u],[u])
            r=[x-c*y for x,y in zip(r,u)]
        if any(r):orth.append(r)
    n=len(vectors[0])
    return [[sum(v[i]*v[j]/dot([v],[v]) for v in orth)
             for j in range(n)] for i in range(n)]


def projections(rng):
    # Three overlapping pair spaces extended to three binary slots.
    ix=list(product(range(2),repeat=3))
    ops=[]
    all_v=[]
    marg={}
    for i in range(3):
        j,h=(i+1)%3,(i+2)%3
        left=[[rng.randrange(-4,5) for _ in range(4)] for r in range(1+rng.randrange(2))]
        p=projector(left)
        marg[i,j]=[[sum(p[2*u+t][2*v+t] for t in range(2))
                   for v in range(2)] for u in range(2)]
        marg[i,h]=[[sum(p[2*t+u][2*t+v] for t in range(2))
                   for v in range(2)] for u in range(2)]
        group=[[int(x[i]==a)*v[2*x[j]+x[h]] for x in ix] for a in range(2) for v in left]
        ops.append(projector(group))
        all_v.extend(group)
    overlap=0
    for i,j in combinations(range(3),2):
        h=3-i-j
        val=dot(ops[i],ops[j])
        assert val==dot(marg[i,h],marg[j,h])
        overlap+=val
    # A nontrivial image in the sum; projected rank may change.
    J=projector([[sum((t+1)**a*v[i] for t,v in enumerate(all_v)) for i in range(8)]
                 for a in range(1+rng.randrange(4))])
    assert mul(J,J)==J
    deficit=sum(J[i][i] for i in range(8))-sum(dot(J,P) for P in ops)
    assert max(0,deficit)**2<=2*dot(J,J)*overlap


def budget(v,k):
    x,y,z=sorted(v)
    return min((k*x*y)**2,x*x*k*y*z)


def boxes():
    c=0
    for full in product(range(1,5),repeat=3):
        for small in product(*(range(1,i+1) for i in full)):
            q=min(Q(small[i]*small[j],full[i]*full[j]) for i,j in combinations(range(3),2))
            for k in [1,2,3,4,9,80]:
                assert budget(small,k)>=q*q*budget(full,k)
                c+=1
    return c


def main():
    parser=ArgumentParser()
    parser.add_argument("--wrong",action="store_true")
    args=parser.parse_args()
    rng=Random(170808578)
    n=0
    for a,b in [(1,1),(2,1),(2,2),(2,3),(3,3)]:
        for r in range(1,min(a*b,4)+1):
            for _ in range(22):
                mat=[[rng.randrange(-2,3) for j in range(r)] for i in range(a*b)]
                weights=list(product([rng.randrange(1,12) for i in range(a)],
                                     [rng.randrange(1,12) for i in range(b)]))
                n+=losses(mat,weights,Q(3,4) if args.wrong else Q(1,2))
    assert n>200
    for _ in range(32):projections(rng)
    cnt=boxes()
    assert cnt>1
    print(f"{n} determinant systems, 32 projector triples, {cnt} ordered box inequalities")


if __name__=="__main__":
    main()
