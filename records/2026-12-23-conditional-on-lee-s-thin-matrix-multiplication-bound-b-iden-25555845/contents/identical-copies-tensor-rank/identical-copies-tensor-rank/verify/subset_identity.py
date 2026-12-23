"""Exact integer expansion of the subset identity (4.1) of Lemma 14 and the symmetrization identity (3.1)."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from collections import Counter
from argparse import ArgumentParser
from itertools import combinations, product
from math import comb
import sys



def identity(k,p,h,mutate=False):
    labs=range(k)
    blocks=list(map(frozenset,combinations(labs,p)))
    pairs=list(product(range(h),repeat=2))
    # Key (a,b,I) is an independent entry of the input.
    # The last three slots of a monomial are its tagged basis factors.
    actual,want=Counter(),Counter()
    for I,(a,b),i in product(blocks,pairs,labs):
        want[(a,b,I),(i,a),(i,b),(i,I)]+=1
    total=0
    for I,b in product(blocks,range(h)):
        for i in I:
            total+=1
            for a in range(h):
                actual[(a,b,I),(i,a),(i,b),(i,I)]+=1
                for j in labs:
                    if j not in I and not mutate:
                        actual[(a,b,I),(i,a),(j,b),(i,(I-{i})|{j})]-=1
    for J in map(frozenset,combinations(labs,p+1)):
        for a in range(h):
            total+=1
            for i,j,b in product(J,J,range(h)):
                actual[(a,b,J-{j}),(i,a),(j,b),(i,J-{i})]+=1
    assert total==h*(p*comb(k,p)+comb(k,p+1))
    assert want==actual,"subset cancellation mismatch"
    return len(want)


def symmetric():
    out=Counter()
    for u in (1,2,3):
        for S in combinations(range(3),u):
            for abc in product(S,repeat=3):
                out[abc]+=(-1)**(3-u)
    for abc in product(range(3),repeat=3):
        assert out[abc]==int(len(set(abc))==3)
    assert sum(out.values())==6


def main():
    ap=ArgumentParser()
    ap.add_argument("--base",action="store_true")
    ap.add_argument("--mutate",action="store_true")
    args=ap.parse_args()
    cases=[(1,0,1)] if args.base else [
        (k,p,h) for k in range(1,9) for p in range(k) for h in (1,2,3)]
    n=sum(identity(*s,mutate=args.mutate) for s in cases)
    symmetric()
    assert n>0
    print(f"{len(cases)} exact tagged maps, {n} target monomials, integral symmetry identity")


if __name__=="__main__":
    main()
