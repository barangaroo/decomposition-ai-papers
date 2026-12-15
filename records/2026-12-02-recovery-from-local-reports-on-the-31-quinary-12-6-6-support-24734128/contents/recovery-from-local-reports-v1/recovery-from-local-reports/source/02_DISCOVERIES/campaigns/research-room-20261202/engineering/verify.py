"""Independent exact geometric and Fourier certificates for all batch budgets."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import csv

SCHEDULE=(0,1,2,4,8,16,12,31,29,7,20,6,11,21,24,22,23,13,30,26,17,15,3,14,28,27,25,9,5,10,19,18)
def parity(s):return bin(s).count('1')%2

def rank(xs):
    basis={}
    for x in xs:
        while x:
            pos=x.bit_length()-1
            if pos not in basis:
                basis[pos]=x
                break
            x^=basis[pos]
    return len(basis)

def check_alias():
    powers=[1]
    for _ in range(30):
        x=powers[-1]*2
        powers.append(x^37 if x>=32 else x)
    assert len(set(powers))==31
    vals=[(0,0,0)]+[(x,powers[(3*j)%31],powers[(5*j)%31]) for j,x in enumerate(powers)]
    buckets=defaultdict(list)
    for (a,b,c),(d,e,f),(g,h,i) in combinations(vals,3):
        buckets[a^d^g,b^e^h].append(c^f^i)
    assert len(buckets)==992
    assert all(len(v)==5 and rank([w^v[0] for w in v])==4 for v in buckets.values())
    diffs={u^w for v in buckets.values() for u,w in combinations(v,2)}
    assert diffs==set(range(1,32))
    print("992 alias classes have affine dimension 4; all 31 nonzero differences occur.")

def clearance(H):
    return min(sum(parity(h&a)==b for h in H) for a in range(1,32) for b in range(2))

def check_frontier():
    assert len(set(SCHEDULE))==32
    rows=list(csv.DictReader(Path(__file__).with_name('frontier.csv').open()))
    for k in range(33):
        d=max(0,k//2-2,k-16)
        assert clearance(SCHEDULE[:k])==d==int(rows[k]['minimum_breaking_erasures'])
        if 6<=k<=16:
            assert int(rows[k]['normalized_sets_tested'])==comb(26,k-6)
    for k in range(6,17,2):
        assert k*(32-k)>31*4
    for k in [7,9,11,13,15]:
        b=Fraction(k*(32-k)-31,8)
        fourth=((32-2*k)**4+16*(31+80*b))/32
        if k in [7,9]:
            planes=(Fraction(k**4+31+80*b,32)-3*k*k+2*k)/24
            assert planes.denominator!=1
        else:
            assert fourth-32**2 <31*16
    print("33 prefix bounds and matching Fourier impossibility checks passed.")

if __name__=='__main__':
    check_alias()
    check_frontier()
