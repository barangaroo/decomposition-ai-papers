"""Check the archived free-kernel certificates using integer arithmetic."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import gzip
import json
import numpy as np
from free_kernels import enumerated

HERE=Path(__file__).resolve().parent
G=np.array(list(product(range(9),repeat=3)),dtype='int64')
STEPS=np.array(list(product((-1,0,1),repeat=5)),dtype='int64')
BOX=np.array(list(product((0,1),repeat=5)),dtype='int64')
IDS=np.array([81,9,1])
NEG=(-G%9)@IDS
D=10**12

def cosines():
    upper=[D,766044443119,173648177667,-D//2,-939692620785]
    F=lambda x:8*x**3-6*x*D**2+D**3
    assert upper[4]<-D//2<upper[2]-1<upper[2]<D//2<upper[1]-1
    for k in (1,2,4):assert F(upper[k]-1)*F(upper[k])<0
    return np.array(upper,dtype=object)

def check(row, t):
    n=row['scale']
    assert type(n) is int and 0<n<10**10 and row['mod']==[9]*3
    mat=np.array(row['matrix'])
    expect=np.hstack((-np.array([divmod(i,9) for i in t]),np.eye(3,dtype=int)))
    assert np.array_equal(mat,expect)
    forbidden=((STEPS@mat.T)%9)@IDS
    assert np.count_nonzero(forbidden==0)==1
    ok=np.setdiff1d(np.arange(729),forbidden)
    box=BOX@mat.T%9
    assert len(np.unique(box@IDS))==32
    mass=np.zeros(729,dtype=np.int64)
    rhs=19*n
    def key(p):
        assert len(p)==3 and all(type(x) is int and 0<=x<9 for x in p)
        return tuple(p)
    def weight(w):
        assert type(w) is int and 0<w<10**12
        return w
    for p,w in row['boxes']:
        w=weight(w);tr=((box+key(p))%9)@IDS
        mass[tr]+=w
        if 0 not in tr:rhs+=19*w
    coeff=Counter()
    for p,w in row['fourier']:
        p=key(p);w=weight(w)
        assert any(p)
        rhs+=(19 if any(k%3 for k in p) else 18)*w
        coeff[p]+=w
    for p,w in row['sums']:
        p=key(p);w=weight(w)
        assert any(k%3 for k in p)
        rhs+=54*w
        for u in (1,2,4): coeff[tuple(u*k%9 for k in p)]+=w
    # Group terms by cosine value before using arbitrary precision products.
    freq=np.array(list(coeff),dtype='int64').reshape(-1,3)
    w=np.array(list(coeff.values()),dtype='int64')
    assert sum(map(int,w))<10**15 and sum(v for _,v in row['boxes'])<10**15
    arg=(G[ok]@freq.T)%9
    arg=np.minimum(arg,9-arg)
    grouped=np.array([(arg==k)@w for k in range(5)]).T
    left=(mass[ok]+mass[NEG[ok]]).astype(object)*D-2*(grouped.astype(object)@cosines())
    assert np.min(left)>=2*n*D and rhs<361*n,row['case']
    return Fraction(rhs,19*n)

def main():
    classes={'-'.join(map(str,t)):t for t in enumerated()[1]}
    rows=json.loads(gzip.decompress((HERE/'free-duals.json.gz').read_bytes()))
    checked={}
    for row in rows:
        name=row['case']
        assert name not in checked
        checked[name]=check(row,classes[name])
    remaining=sorted(set(classes)-set(checked))
    assert remaining==['1-10-22','1-11-23','1-13-19']
    print(len(checked),'integer certificates;',len(remaining),'remaining:',*remaining)
    print('Largest conditional upper',max(checked.values()),float(max(checked.values())))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    main()
