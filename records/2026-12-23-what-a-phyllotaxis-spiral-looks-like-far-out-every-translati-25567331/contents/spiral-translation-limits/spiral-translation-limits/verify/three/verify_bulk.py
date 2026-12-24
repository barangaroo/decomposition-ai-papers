"""Rational check of finite-height traces. Uses only lists of selected words."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from functools import lru_cache
from pathlib import Path
from math import isqrt
try:
    from flint import fmpq as R          # optional: faster exact rationals
except ImportError:
    from fractions import Fraction as R  # standard library fallback, same exact arithmetic
from multiprocessing import Pool

HERE=Path(__file__).resolve().parent
OUT=HERE/'out'/'bulk'
GRID=10**12
DEN=10**24
L=R((isqrt(21*DEN**2)-3*DEN)//6,DEN)
H=L+R(1,DEN)
assert 3*L*(L+1)<1<3*H*(H+1)
Q=R(1,1000)

@lru_cache(None)
def window(code):
    assert 1<code<8192
    # Right-to-left construction of matrix [[a,b],[c,d]].
    a,b,c,d=1,0,0,1
    while code>1:
        code,i=divmod(code,4)
        assert 1<=i<=3
        a,b,c,d=c,d,a+i*c,b+i*d
    assert code==1 and abs(a*d-b*c)==1
    def at(x):return (a*x+b)/(c*x+d)
    low=sorted((at(L),at(H)))
    high=sorted((at(3*L),at(3*H)))
    x,y=sorted((low,high))
    assert 0<x[0]<=x[1]<y[0]<=y[1]<1
    return (a,b,c,d),x,y

def balance(r):
    # A determinant-normalized fractional linear map has denominator
    # proportional to 1+r*x. Check the permissible normalized parameter.
    assert R(1,8)<=2*L*r/(1+L*r)<=2*H*r/(1+H*r)<=R(3,8)

def intervals(k,j,code1,code2,h0,h1):
    assert 1<=k<=3 and 0<=j<k and 0<=h0<h1<=R(1,2)
    (_,_,c,d),x0,x1=window(code1)
    (a,b,f,g),y0,y1=window(code2)
    B=k-j
    balance(R(c,d))
    for h in h0,h1:
        balance((a+(B-h)*f)/(b+(B-h)*g))
    # z=v+h^2. At given h the middle 3/4 in each coordinate gives
    # an interval of z values. For the low endpoint substitute a larger
    # arithmetic mean for its harmonic mean. After adding h^2 this
    # bound is affine in h. The high endpoint is concave in h.
    xmin=j+(7*x0[1]+x1[1])/8
    xmax=j+(x0[0]+7*x1[0])/8
    ymin=B+(7*y0[1]+y1[1])/8
    def start(h):return h*h+(h+xmin)*(ymin-h)
    def stop(h):
        return h*h+(h+xmax)*8/(1/(B-h+y0[0])+7/(B-h+y1[0]))
    # Ratio restrictions are quadratics in the shift, with rational
    # vertex and endpoints. Extremize them on this whole closed cell.
    alpha=(x1[1]-x0[0])/(3*(y1[0]-y0[1]))
    beta=3*(x1[0]-x0[1])/(y1[1]-y0[0])
    def low(h):return h*h+alpha*(B-h+y0[1])*(B-h+y1[1])
    def high(h):return h*h+beta*(B-h+y0[0])*(B-h+y1[0])
    vertex=beta*(2*B+y0[0]+y1[0])/(2*(1+beta))
    hstar=min(h1,max(h0,vertex))
    left=max(start(h0),start(h1),low(h0),low(h1))
    right=min(stop(h0),stop(h1),high(hstar))
    assert left<right
    return left,right

def verify_file(index,raw):
    assert 0<=index<128
    lines=iter(raw.splitlines())
    i=index%64
    left,right=(0,GRID//1000) if index<64 else (GRID//1000,GRID//2)
    x=left+(right-left)*i//64
    y=left+(right-left)*(i+1)//64
    ceiling=5-Q if index<64 else R(5)
    tested=leaves=0
    def visit(x,y,parent,depth):
        nonlocal tested,leaves
        assert x<y and depth<=10
        start,stop=R(x,GRID),R(y,GRID)
        pieces=parent.copy()
        for row in lines:
            if row=='S':
                z=(x+y)//2
                visit(x,z,pieces,depth+1)
                visit(z,y,pieces,depth+1)
                return
            if row=='L':
                cursor=R(1)
                for a,b in sorted(pieces):
                    if cursor<a:break
                    cursor=max(cursor,b)
                assert cursor>=ceiling+stop*stop,(index,x,y,'uncovered',str(cursor))
                leaves+=1
                return
            data=list(map(int,row.split()))
            assert len(data)==4
            pieces.append(intervals(*data,start,stop))
            tested+=1
        raise AssertionError('missing terminal')
    visit(x,y,[],0)
    assert next(lines,None) is None
    return x,y,leaves,tested

def run(i):
    return verify_file(i,(OUT/f'bulk-{i}.txt').read_text())

if __name__=='__main__':
    print('verify_bulk rational backend:', R.__module__ + '.' + R.__name__)
    from verify_bulk import run as check_shard
    with Pool(16) as pool:
        results=pool.map(check_shard,range(128))
    assert results[0][0]==0 and results[-1][1]==GRID//2
    assert all(u[1]==v[0] for u,v in zip(results,results[1:]))
    assert results[63][1]==GRID//1000
    print('checked',len(results),'parts,',sum(t[2] for t in results),'leaves,',
          sum(t[3] for t in results),'word pairs')
