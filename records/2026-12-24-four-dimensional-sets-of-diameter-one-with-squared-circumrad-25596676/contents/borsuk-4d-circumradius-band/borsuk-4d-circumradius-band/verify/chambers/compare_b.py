from __future__ import annotations
"""Certificate replay B for the rank-dependent polar chambers.

For every rank, derive the witness cuts from their normals in the original
four labels. The native calculation explicitly enumerates possible matches.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions")
from fractions import Fraction as R
from pathlib import Path
from itertools import combinations
import ctypes
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"polar"))
import polar_b as other
cross=ctypes.CDLL(str(HERE/"cross_b.dylib")).cross_b
I=ctypes.c_int64
cross.argtypes=[ctypes.c_int]+[ctypes.POINTER(I)]*3
cross.restype=ctypes.c_int

def tilt(index,slope,D):
    assert slope>0
    # Keep all subset averages. Within a given cardinality they have the
    # same length, and negative coefficients on gaps only weaken the cut.
    for k in (1,2,3):
        normals=[]
        bounds=[]
        for subset in combinations([i for i in range(4) if i!=index],k):
            w=[R(0)]*4
            w[index]=slope
            for i in subset:
                w[i]=-slope/k
            assert sum(w)==0
            normals.append([sum(w[:j]) for j in (1,2,3)])
            bounds.append(other.high(1+sum(z*z for z in w))-D)
        strongest=[max(a) for a in zip(*normals)]
        assert strongest in normals and len(set(bounds))==1
        yield (*strongest,-1,-bounds[0])

def certify(F,thetas,mode,slope,threshold,H,extra=()):
    assert all(type(x) in (R,int) for x in [*thetas,slope,threshold,H])
    assert len(thetas)==8 and mode in (0,1,2) and type(mode) is int
    assert all(len(row)==5 and all(type(x) in (int,R) for x in row) for row in [*F,*extra])
    prefix=[(-1,0,0,0,0),(0,-1,0,0,0),(0,0,-1,0,0),other.scale((0,0,0,-1,-H))]
    prefix.extend(other.scale(f) for f in extra)
    blocks=[]
    for index in range(4):
        if mode==1 and index!=0 or mode==2 and index==0: continue
        score=thetas[(index<2)*4:][:4]
        side=[*score[:3],-1,score[3]]
        blocks.append(prefix+[other.scale(side if mode==0 else [-x for x in side])]
                      +[other.scale(f) for f in tilt(index,R(slope),threshold)])
    n=len(blocks)
    assert n==(4,1,3)[mode]
    result=(I*11)()
    for i in range(1,380):
        dims=(I*n)(*map(len,blocks))
        flat=(I*(sum(dims)*5))(*(z for q in blocks for r in q for z in r))
        verts=cross(mode,dims,flat,result)
        assert verts>0,("vertex verification",verts)
        bound=R(result[0],1<<56)
        if bound<1:
            return bound,sum(dims),verts,n*i
        initial=sum(dims)
        for side in (1,6):
            q=tuple(R(x,1<<26) for x in result[side+1:side+5])
            h=other.derivative(q)
            pool=blocks[result[side]]
            for f in F:
                g=[x+y for x,y in zip(h,f)]
                if sum(u*x for u,x in zip(g,q+(1,)))>0:
                    cut=other.scale(g)
                    if cut not in pool:pool.append(cut)
        assert sum(map(len,blocks))>initial,("separation stalled",mode,bound)
    raise AssertionError("cut budget")
