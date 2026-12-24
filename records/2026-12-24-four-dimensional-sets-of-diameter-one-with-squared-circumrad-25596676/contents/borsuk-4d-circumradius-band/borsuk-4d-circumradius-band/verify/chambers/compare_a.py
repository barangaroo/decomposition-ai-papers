from __future__ import annotations
"""Certificate replay A for a distinguished label, in descending gap coordinates."""
if not __debug__:
    raise RuntimeError("Verification requires assertions")
import ctypes as ct
import sys
from fractions import Fraction as Q
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"polar"))
import polar_a as polar
clip=ct.CDLL(str(HERE/"cross_a.dylib")).cross_a
INT=ct.c_int64
clip.argtypes=[ct.c_int,ct.POINTER(INT),ct.POINTER(INT),ct.POINTER(INT)]
clip.restype=ct.c_int

def witness_rows(rank,slope,threshold):
    # At a point of rank r for J, the two largest positive coefficient sums
    # are obtained by subtracting the k smallest other coordinates.
    assert rank in range(4) and slope>0
    for k in (1,2,3):
        others=[j for j in (3,2,1,0) if j!=rank][:k]
        coeff=[slope*(int(rank<=j)-Q(sum(m<=j for m in others),k)) for j in range(3)]
        bound=polar.sqhi(1+slope*slope*(1+Q(1,k)))-threshold
        yield tuple(coeff+[-1,-bound])

def inspect(mode,blocks):
    sizes=(INT*len(blocks))(*map(len,blocks))
    arr=(INT*(5*sum(sizes)))(*(x for poly in blocks for row in poly for x in row))
    data=(INT*11)()
    n=clip(mode,sizes,arr,data)
    assert n>0,("native clip failure",n,mode)
    d=Q(data[0],1<<56)
    points=[(data[j],tuple(Q(round(Q(x,1<<12)),1<<14) for x in data[j+1:j+5])) for j in (1,6)]
    return d,points,n

def certify(F,thetas,mode,slope,threshold,H,extra=()):
    assert type(mode) is int and mode in (0,1,2)
    assert len(thetas)==8 and all(type(x) in (Q,int) for x in [*thetas,slope,threshold,H])
    assert all(len(row)==5 and all(type(x) in (int,Q) for x in row) for row in [*F,*extra])
    blocks=[]
    for r in (range(4),(0,),range(1,4))[mode]:
        cuts=[(-1,0,0,0,0),(0,-1,0,0,0),(0,0,-1,0,0)]
        for row in (*extra,(0,0,0,-1,-H),*witness_rows(r,slope,threshold)):
            cuts.append(polar.round_cut(row))
        t=thetas[4:] if r<2 else thetas[:4]
        cuts.append(polar.round_cut([(1 if mode==0 else -1)*v for v in (*t[:3],-1,t[3])]))
        blocks.append(cuts)
    for n in range(1,451):
        d,points,nverts=inspect(mode,blocks)
        if d<1:
            return d,sum(map(len,blocks)),nverts,n*len(blocks)
        changed=False
        for block,w in points:
            for f in F:
                row=polar.tangent(w,f)
                if row not in blocks[block] and sum(a*x for a,x in zip(row,w))>Q(row[4],1<<20):
                    blocks[block].append(row)
                    changed=True
        assert changed,("cannot prove diameter",mode,d,points)
    raise AssertionError("cut budget")
