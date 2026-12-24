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

def strict_leaf(bounds,entries,small):
    """Evaluate the quadratic sum at its minimum endpoint in each edge variable."""
    length=len(bounds)-1
    amplitude,cost=(Q(23,25),Q(43,50)) if small else (Q(1),Q(1))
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
    resistance=[term+cost/44 for term in resistance]
    for ypair in product([Q(0),Q(1,3)],repeat=2):
        square=resistance.copy()
        radical=[Q(0)]*length
        one=2*diag-m*(1+2*cost)-length*cost/44
        linear=(2+2*cost)*m-2*total
        for y,(k,b,tau) in zip(ypair,sides):
            near=1 if k==0 else m
            one+=y*(-1+2*(amplitude-cost))
            linear+=y*(-4*(amplitude-1)+2*(cost-1))
            square[k]-=(amplitude-b)**2
            square[1 if k==0 else k-1]-=b*b
            dot=sum(u*v for u,v in zip(tau[1:],rows[near]))
            square[k]+=y*amplitude*(2*dot-amplitude)
            radical[k]=2*y*amplitude*tau[0]
            linear-=2*(b+y*amplitude*sum(tau[1:]))
        for z in bounds[0]:
            g=2*amplitude*z-z*z
            a=one+linear*z-m*z*z
            b=Q(0)
            for coef,surd,(lo,hi) in zip(square,radical,bounds[1:]):
                # sign of the secant slope, including possible equality
                v=lo if positive(coef*(lo+hi)+2*cost,surd,g) else hi
                a+=v*(coef*v+2*cost)
                b+=v*surd
            assert positive(a,b,g), (length,bounds,z,ypair)

def part(path,length,slab):
    assert 2<=length<=10 and 0<=slab<4+int(length<=7)+int(length<=6)
    small=slab>=4
    if small:
        value=DEN//(12-slab)
        assert value*(12-slab)==DEN
        limits=[(value,value)]+[(DEN*527//1000,DEN)]*length
    else:
        cap=ceil(Q(DEN,max(length+1,9)))
        limits=[(cap*slab//4,cap*(slab+1)//4)]+[(49*DEN//100,DEN)]*length
        assert cap*max(length+1,9)>=DEN
    pending=[limits]
    count=0
    with open(path,'rt',encoding='ascii') as stream:
        for line in stream:
            assert pending and len(line)<1500
            box=pending.pop()
            atoms=line.split()
            assert atoms
            if atoms[0]=='C':
                strict_leaf([(Q(a,DEN),Q(b,DEN)) for a,b in box],list(map(int,atoms[1:])),small)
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
    jobs=[(l,k) for l in range(2,11) for k in range(6) if k<4 or l<12-k]
    assert len(jobs)==47
    total=Parallel(n_jobs=16)(delayed(part)(base/f'{l}-{k}.txt',l,k) for l,k in jobs)
    rows=[sum(n for n,(l,k) in zip(total,jobs) if l==i) for i in range(2,11)]
    assert rows==[108,689,1195,1821,2760,2421,2782,1252,773]
    assert sum(total)==13801
    print("exact radicals: lengths",*rows,"total",sum(total))
if __name__=='__main__':
    check(Path(sys.argv[1]))
