"""Check a rational certificate for the planar-slice upper bound on alpha(C_9^n), n = 5, 6.

The global part (Fourier, line and planar identities) is checked with integer arithmetic.
With --table, every planar row produced by plane_states.cpp is tested against the planar
functional, after checking the byte length and SHA-256 digest of the table."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import argparse
import hashlib
import json
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial, prod
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from cyclic_phase import phase_distributions, cosines

def orbit(p):
    return factorial(len(p))*2**sum(v!=0 for v in p)//prod(factorial(p.count(i)) for i in set(p))

def check_global(d):
    n=d['power'];D=d['denominator'];P=list(combinations_with_replacement(range(5),n));P=[p for p in P if p[-1]>=2]
    assert n in [4,5,6] and type(D)==int and D>0
    line,plane=d['line'],d['plane']
    assert len(line)==4 and len(plane)==13 and all(type(v)==int for v in line+plane)
    cd,upper=cosines()
    co={p:0 for p in P}
    for j in range(n):
        for dist,u in zip((2,3,4),line[1:]):
            p=(0,)*(n-1-j)+(1,)*j+(dist,)
            co[p]+=2*cd*u*comb(n-1,j)
    pairs=[p for p in combinations_with_replacement(range(5),2) if p[-1]>=2]
    for p,u in zip(pairs,plane[1:]):
        for j in range(n-1):
            key=tuple(sorted((0,)*(n-2-j)+(1,)*j+p))
            co[key]-=cd*u*orbit(p)*comb(n-2,j)
    weights=0
    for *q,w in d['fourier']:
        assert type(w)==int and w>0 and len(q)==n and all(type(v)==int and 0<=v<=4 for v in q)
        weights+=w;distributions=phase_distributions(q)
        for p in P:
            co[p]-=2*w*sum(x*y for x,y in zip(upper,distributions[p]))
    for p in P:assert co[p]>=2*cd*orbit(p)*D,(p,co[p]-2*cd*orbit(p)*D)
    for mask in range(1,512):
        if mask & (((mask<<1)&511)|(mask>>8)):continue
        count=bin(mask).count("1")
        pairs=[bin(mask&(((mask<<k)&511)|(mask>>(9-k)))).count("1") for k in (2,3,4)]
        assert line[0]*count>=sum(u*c for u,c in zip(line[1:],pairs))
    bound=Fraction(D+weights+line[0]+plane[0],D)
    print(n,'global and line checks passed; bound conditional on plane inequality',bound,float(bound))
    return bound

def check_table(d,file):
    import numpy as np
    expected_rows = 73913875
    assert file.stat().st_size == 16 * expected_rows, 'Incomplete planar table'
    states=np.memmap(file,mode='r',dtype='uint8').reshape(-1,16)
    digest = hashlib.sha256()
    y=np.array(d['plane'],dtype=np.int64)
    assert max(map(abs, d['plane']))*13*255<2**63-1
    minimum=None
    for i in range(0,len(states),100000):
        block = states[i:i+100000]
        digest.update(block)
        current=block[:,:13].astype(np.int64)@y
        assert current.min()>=0,(i,current.min())
        nonempty=current[block[:,0]>0]          # column 0 is |T|; the empty slice has slack 0
        if len(nonempty):
            m=int(nonempty.min())
            minimum=m if minimum is None else min(minimum,m)
    assert digest.hexdigest() == '898aa09f2446b4a2ab9d2d34e680b524a5fa35aa5d6889c5d1b3468a0bf46ec0', 'Unexpected planar table contents'
    assert minimum is not None and minimum>0
    print('checked',len(states),'planar rows; minimum nonempty exact slack',minimum)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('certificate',type=Path)
    p.add_argument('--table',type=Path)
    a=p.parse_args()
    if not __debug__:raise RuntimeError('Assertions required.')
    d=json.loads(a.certificate.read_text())
    bound=check_global(d)
    assert bound<{4:353,5:1548,6:6785}[d['power']]
    if a.table:check_table(d,a.table)
