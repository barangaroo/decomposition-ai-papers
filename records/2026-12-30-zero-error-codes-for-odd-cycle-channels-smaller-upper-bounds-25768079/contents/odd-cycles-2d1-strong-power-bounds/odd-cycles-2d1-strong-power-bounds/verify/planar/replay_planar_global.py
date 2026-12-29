"""Independent global replay by direct phase histograms and individual local displacements."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import json
import sys
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cubic_field import BASIS, root_interval

def check(filename):
    d=json.loads(Path(filename).read_text());n=d['power'];D=d['denominator']
    points=np.indices((9,)*n,dtype=np.int16).reshape(n,-1)
    names=list(combinations_with_replacement(range(5),n))
    signatures=np.sort(np.minimum(points,9-points),axis=0)
    key=5**np.arange(n,dtype=np.int32)
    index=np.full(5**n,-1,dtype=np.int16)
    for i,p in enumerate(names):index[np.dot(p,key)]=i
    label=index[(signatures*key[:,None]).sum(axis=0)]
    assert label.min()==0
    counts=np.bincount(label); C=[[0,0,0] for _ in names]
    for *q,weight in d['fourier']:
        assert weight>0
        char=(np.array(q,dtype=np.int16)@points)%9
        h=np.bincount(5*label+np.minimum(char,9-char),minlength=5*len(names)).reshape(-1,5)
        for i,bucket in enumerate(h):
            for hq,co in zip(bucket,BASIS):
                for j,u in enumerate(co):
                    C[i][j]-=weight*int(hq)*u
    # For each box surrounding a base word, visit all allowed displacements
    # to another word inside. Each planar unordered pair has two orientations.
    def local_weights(k,table):
        out=Counter()
        for side in product((0,1),repeat=n-k):
            for v in product(range(9),repeat=k):
                pv=tuple(sorted(min(z,9-z) for z in v))
                if pv in table:out[tuple(sorted(side+pv))]+=table[pv]
        return out
    line,plane=d['line'],d['plane']
    pairs=[p for p in combinations_with_replacement(range(5),2) if max(p)>=2]
    lam=local_weights(1,dict(zip(((2,),(3,),(4,)),line[1:])))
    mu=local_weights(2,dict(zip(pairs,plane[1:])))
    lo,hi,den=root_interval()
    for i,p in enumerate(names):
        if p[-1]<2:continue
        a,b,c=C[i]
        # BASIS is for twice the cosine. Every unoriented line separation
        # has two displacement representatives, giving the same factor 1/2.
        a+=lam[p]-mu[p]-2*int(counts[i])*D
        assert a*den**2+min(b*lo,b*hi)*den+min(c*lo**2,c*hi**2)>=0,p
    for mask in range(512):
        support=[j for j in range(9) if mask>>j&1]
        gaps=Counter(min((x-y)%9,(y-x)%9) for x,y in combinations(support,2))
        if not gaps[1]:
            assert len(support)*line[0]>=sum(c*gaps[i] for i,c in zip((2,3,4),line[1:]))
    upper=1+Fraction(sum(v[-1] for v in d['fourier'])+line[0]+plane[0],D)
    assert upper<{4:353,5:1548,6:6785}[n]
    print(n,len(label),upper)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required.')
    for name in sys.argv[1:]:check(name)
