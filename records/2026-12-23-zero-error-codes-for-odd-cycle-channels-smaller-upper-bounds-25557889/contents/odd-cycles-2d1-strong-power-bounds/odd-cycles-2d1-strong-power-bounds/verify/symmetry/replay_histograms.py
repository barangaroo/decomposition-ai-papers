"""Check finite integral histogram inequalities and the three quotient duals."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from fractions import Fraction
from itertools import combinations, islice
from math import comb
import json
import numpy as np
from free_duals_replay import BOX,G,HERE,IDS,NEG,STEPS

def check_facets(rows):
    used=sorted({tuple(f) for row in rows for _,f,_ in row['facets']})
    assert all(len(f)==5 and all(type(v) is int and abs(v)<10**9 for v in f) for f in used)
    terms=np.array(used,dtype='int64')
    bars=combinations(range(27),8)
    n=0;selected=0
    while True:
        batch=list(islice(bars,15000))
        if not batch:break
        b=np.array(batch,dtype='int64')
        # Bars among 19 stars give every labelled weak composition of 19.
        hist=np.column_stack((b[:,0],np.diff(b,axis=1)-1,26-b[:,-1]))
        assert (hist>=0).all() and (hist.sum(axis=1)==19).all()
        n+=len(hist)
        hist=hist[hist[:,0]==hist.max(axis=1)]
        selected+=len(hist)
        cor=np.array([np.sum(hist*np.roll(hist,k,axis=1),axis=1) for k in (1,2,3,4)]).T
        assert np.all(cor @ terms[:,:4].T<=terms[:,4])
    assert n==comb(27,8)==2220075 and selected==293537
    return len(used)

def check_dual(row):
    t=list(map(int,row['case'].split('-')))
    m=np.array(row['matrix'])
    assert row['mod']==[9,9,9]
    assert np.array_equal(m,np.hstack((-np.array([divmod(v,9) for v in t]),np.eye(3,dtype=int))))
    forbidden=(STEPS @ m.T%9)@IDS
    assert np.count_nonzero(forbidden==0)==1
    ok=np.setdiff1d(np.arange(729),forbidden)
    box=BOX@m.T%9
    assert len(np.unique(box@IDS))==32
    n=row['scale']
    assert type(n) is int and n>0
    left=np.full(len(ok),0,dtype=object)
    rhs=19*n
    def validate(p,w):
        assert len(p)==3 and all(type(k) is int and 0<=k<9 for k in p)
        assert type(w) is int and w>0
    for p,w in row['boxes']:
        validate(p,w)
        group=((box+p)%9)@IDS
        left+=np.isin(ok,group).astype(object)*w+np.isin(NEG[ok],group).astype(object)*w
        if 0 not in group:rhs+=19*w
    for p,f,w in row['facets']:
        validate(p,w)
        assert any(i%3 for i in p)
        char=G[ok]@p%9
        dist=np.minimum(char,9-char)
        left+=np.array([0]+f[:4],dtype=object)[dist]*w
        rhs+=f[4]*w
    assert min(left)>=2*n and rhs<361*n
    return Fraction(rhs,19*n)

def main():
    rows=json.loads((HERE/'hist-duals.json').read_text())
    assert sorted(row['case'] for row in rows)==['1-10-22','1-11-23','1-13-19']
    print(check_facets(rows),'used integral facets checked on all residue histograms')
    for row in rows:
        bound=check_dual(row)
        print(row['case'],bound,float(bound))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    main()
