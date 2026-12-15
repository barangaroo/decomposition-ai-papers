"""Exact path check over rationals extended by a single square root at a time."""
if not __debug__:
    raise RuntimeError("Do not disable the verifier assertions")
from pathlib import Path
from itertools import product
import sys
from flint import fmpq as Q
from joblib import Parallel, delayed
from math import ceil

DEN=7*2**16
SIZE=2**16
def positive(x,y,g):
    """Sign of x+y sqrt(g), here y,g are nonnegative."""
    assert y>=0 and g>=0
    return x>0 or y*y*g>x*x

def strict_leaf(bounds,entries):
    """Evaluate the quadratic sum at its minimum endpoint in each edge variable."""
    length=len(bounds)-1
    m=length-1
    assert len(entries)==m*m+2*(length+1)
    assert all(0<=e<=SIZE*64 for e in entries)
    inp=iter(Q(e,SIZE) for e in entries)
    zero=[Q(0)]*m
    rows=[zero]+[[next(inp) for col in range(m)] for row in range(m)]+[zero]
    sides=[]
    for index in [0,length-1]:
        tangent=next(inp)
        normal=[next(inp) for _ in range(length)]
        assert tangent<=1 and sum(x*x for x in normal)<=1
        sides.append((index,tangent,normal))
    assert next(inp,None) is None
    diag=sum(row[i] for i,row in enumerate(rows[1:-1]))
    total=sum(sum(row) for row in rows)
    resistance=[-sum((a-b)**2 for a,b in zip(left,right)) for left,right in zip(rows,rows[1:])]
    for ypair in product([Q(0),Q(1,3)],repeat=2):
        square=resistance.copy()
        radical=[Q(0)]*length
        one=2*diag-3*m
        linear=4*m-2*total
        for y,(k,b,tau) in zip(ypair,sides):
            near=1 if k==0 else m
            one-=y
            square[k]-=(1-b)**2
            square[1 if k==0 else k-1]-=b*b
            dot=sum(u*v for u,v in zip(tau[1:],rows[near]))
            square[k]+=y*(2*dot-1)
            radical[k]=2*y*tau[0]
            linear-=2*(b+y*sum(tau[1:]))
        for z in bounds[0]:
            g=2*z-z*z
            a=one+linear*z-m*z*z
            b=Q(0)
            for coef,surd,(lo,hi) in zip(square,radical,bounds[1:]):
                # sign of the secant slope, including possible equality
                v=lo if positive(coef*(lo+hi)+2,surd,g) else hi
                a+=v*(coef*v+2)
                b+=v*surd
            assert positive(a,b,g), (length,bounds,z,ypair)

def part(path,length,slab):
    assert 2<=length<=10 and 0<=slab<=3
    cap=ceil(Q(DEN,max(length+1,7)))
    limits=[(cap*slab//4,cap*(slab+1)//4)]+[(DEN//2,DEN)]*length
    assert cap*max(length+1,7)>=DEN
    pending=[limits]
    count=0
    with open(path,'rt',encoding='ascii') as stream:
        for line in stream:
            assert pending and len(line)<1500
            box=pending.pop()
            atoms=line.split()
            assert atoms
            if atoms[0]=='C':
                strict_leaf([(Q(a,DEN),Q(b,DEN)) for a,b in box],list(map(int,atoms[1:])))
                count+=1
            else:
                assert len(atoms)==1 and atoms[0].isdecimal()
                cut=int(atoms[0])
                assert 0<=cut<=length
                a,b=box[cut]
                mid=(a+b)//2
                assert a<mid<b
                right=box.copy()
                right[cut]=(mid,b)
                box[cut]=(a,mid)
                pending.extend([right,box])
    assert not pending and count>0
    return count
def check(base):
    lengths=range(2,11)
    total=Parallel(n_jobs=16)(delayed(part)(base/f'{l}-{k}.txt',l,k) for l in lengths for k in range(4))
    rows=[sum(total[i:i+4]) for i in range(0,len(total),4)]
    assert rows==[92,549,1198,1987,3787,2615,1799,886,564]
    assert sum(total)==13477
    print("exact radicals: lengths",*rows,"total",sum(total))
if __name__=='__main__':
    check(Path(sys.argv[1]))
