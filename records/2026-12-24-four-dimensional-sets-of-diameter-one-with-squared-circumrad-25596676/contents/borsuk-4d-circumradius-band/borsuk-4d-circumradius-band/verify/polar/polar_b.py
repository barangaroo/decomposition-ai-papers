from __future__ import annotations
"""Separate polar chamber replay. No import of Xiang's geometry or of replay A.
The matrix polynomial is expanded symbolically as monomials, homogenized by
(sum of seven variables)^j and bounded by its Bernstein coefficients.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import ctypes
import json
import sys
from functools import lru_cache
from fractions import Fraction as R
from math import isqrt, factorial, prod, lcm
from pathlib import Path
from time import monotonic_ns

HOME=Path(__file__).resolve().parents[1]
INTEGER=ctypes.c_int64
clip=ctypes.CDLL(str(HOME/".build/sorted_b.dylib")).central_b
clip.argtypes=(ctypes.c_int,ctypes.c_int,ctypes.POINTER(INTEGER),ctypes.POINTER(INTEGER))
clip.restype=ctypes.c_int
MINIMUM=R(7327,20000)
LARGE=R(3884,10000)
BASE=R(3641,10000)
MAXH=R(156,1000)
PAIRS=((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))

def inc(key,col):
    return key[:col]+(key[col]+1,)+key[col+1:]

@lru_cache(None)
def expansion(j,order):
    # Start with the prefix e1+...+ej. Store its product with
    # (4 P Delta)^d as a dictionary of count tuple -> row vector.
    pol={(0,)*7:[int(i<j) for i in range(4)]}
    coefficients=[]
    for d in range(1,order+1):
        out={}
        for key,w in pol.items():
            total=sum(w)
            for f,(i,k) in enumerate(PAIRS):
                t=out.setdefault(inc(key,f),[0]*4)
                t[k]+=4*w[i]-total
                t[i]+=4*w[k]-total
        pol=out
        # Multiplication by 12*(w_k+(2d-1)*e), k=1..3.
        projected={m:[sum(w[-k:])*(12//k)+3*(2*d-1)*sum(w)
                      for k in (1,2,3)] for m,w in pol.items()}
        for _ in range(order-d):
            acc={}
            for m,w in projected.items():
                for f in range(7):
                    z=acc.setdefault(inc(m,f),[0]*3)
                    for k in range(3): z[k]+=w[k]
            projected=acc
        coefficients.append(projected)
    # The missing count consisting only of the zero matrix contributes zero.
    common=factorial(order)
    mats=[set() for _ in range(3)]
    for m in coefficients[0]:
        mult=prod(factorial(i) for i in m)
        for k in range(3):
            mats[k].add(tuple(mult*f.get(m,(0,0,0))[k] for f in coefficients))
    assert len(coefficients[0])+1==factorial(order+6)//(factorial(6)*common)
    return mats

def root(x,up):
    x=R(x)
    assert x>=0
    a=x.numerator<<120
    b=x.denominator
    k=isqrt(a//b)
    if up and k*k*b<a: k+=1
    return R(k,1<<60)

def high(x): return root(x,True)
def low(x): return root(x,False)

@lru_cache(None)
def matrix_cost(s,order=6):
    terms=[]
    c=R(1)
    for i in range(1,order+1):
        c*=R(3-2*i,2*i)
        terms.append(c*(s/4)**i/(12*factorial(order)))
    denominator=lcm(*(q.denominator for q in terms))
    coeff=[int(z*denominator) for z in terms]
    result={}
    for j in (1,2,3):
        for k,tab in enumerate(expansion(j,order),1):
            peak=max(0,max(sum(a*b for a,b in zip(row,coeff)) for row in tab))
            result[k,j]=R(peak,denominator)
    return result

def rows(l,u,a,b,order=6):
    # Separate derivation of the full list of constraints. Each row is (f,g),
    # encoded by five rationals for y^t B_0 y /4 + f^t y + g <= 0.
    assert all(isinstance(i,R) for i in (l,u,a,b))
    assert BASE<=l<=u<=LARGE and 0<=a<=b<=MAXH
    anchors=(a==b==0)
    assert anchors or (a>0 and MINIMUM<=l)
    g=1-2*l
    deficit=3-8*(l-b*b)
    s=2*deficit/(1-deficit)
    n=s if anchors else min(s,g*(1+high(u)/a)-1)
    assert 0<=n<=s<1
    costs=matrix_cost(s,order)
    # Series tails at -n. At j=0 the inverse series coefficient is 1.
    r1=1-low(1-n)
    r2=1/low(1-n)
    for i in range(1,order+1):
        central=R(factorial(2*i),factorial(i)**2*4**i)
        r1-=central*n**i/(2*i-1)
        r2-=central*(2*i)*n**(i-1)/(2*i-1)
    assert r1>=0 and r2>=0
    out=[]
    for k in (1,2,3):
        values=[]
        for j in (1,2,3):
            coeff=R(j,4)-R(max(0,k+j-4),k)-costs[k,j]
            coeff-=high(R(j*(4-j),4))*(high(R(4-k,4*k))*r1+n*r2/4)
            values.append(coeff*(low(2) if coeff>=0 else high(2)))
        out.append(tuple(values+[a+b,l-1-(b-a)*high(u)]))
    if anchors: return out
    weight=min(R(1,5),g/2+b*b/(g+2*b*b))
    t=a*(1-weight)/weight
    Y=high(u-t*t)
    cap=high(3)*Y
    assert (1-2*u)>0 and 2*u**3<3*(1-2*u)**2
    z=(g/weight-1)/(2*low(2)) + cap*(1-low(1-n))
    out.append((-cap,-2*Y,-min(z,cap),-2*t,l-1))
    out.append((R(0),)*4+(-u,))
    return out

def scale(row):
    # Rounding gap coefficients down weakens the inequality since gaps >=0.
    assert len(row)==5 and all(type(q) in (R,int) for q in row)
    a,b,c,t,k=(R(w) for w in row)
    m=R(524286)/max(map(abs,(a,b,c,t,k)))
    nx,ny,nz=(v*m//1 for v in (a,b,c))
    nt=round(m*t)
    rhs=-((-abs(nt-m*t)+m*k)*(1<<20)//1)
    assert all(-524288<=w<=524288 for w in (nx,ny,nz,nt)) and -1<<39<=rhs<=1<<39
    return (nx,ny,nz,nt,rhs)

def image(q):
    x,y,z,t=q
    # Build the four horizontal coordinates using successive differences.
    a=(3*x+2*y+z)/4
    return (a,a-x,a-x-y,a-x-y-z,t)

def derivative(q):
    v=image(q)
    return (2*v[0],2*(v[0]+v[1]),-2*v[3],2*v[4],-sum(z*z for z in v))

def trial(part,planes):
    assert len(planes)<=248 and part in [0,1]
    flat=(INTEGER*(5*len(planes)))(*(x for r in planes for x in r))
    data=(INTEGER*9)()
    count=clip(part,len(planes),flat,data)
    assert count>0, ("native chamber check",count)
    return R(data[0],1<<56),[tuple(R(x,1<<26) for x in data[i:i+4]) for i in (1,5)],count

def certify(F,theta,c,anchor=False,extra=()):
    assert len(theta)==4 and all(type(x) in (int,R) for x in theta)
    assert all(len(r)==5 and all(type(z) in (int,R) for z in r) for r in F)
    cuts=[(-1,0,0,0,0),(0,-1,0,0,0),(0,0,-1,0,0)]
    if anchor: cuts.append((0,0,0,-2,1<<20))
    for p in extra: cuts.append(scale(p))
    rule=(*theta[:3],-1,theta[3])
    cuts.append(scale(rule if c==0 else [-x for x in rule]))
    for iteration in range(1,200):
        bound,bad,vertices=trial(c,cuts)
        if bound<1:
            return bound,len(cuts),vertices,iteration
        begin=len(cuts)
        for q in bad:
            h=derivative(q)
            new=[]
            for constraint in F:
                defect=sum((x+y)*v for x,y,v in zip(constraint,h,q+(1,)))
                if defect>0:
                    row=scale([x+y for x,y in zip(constraint,h)])
                    if row not in cuts: new.append((defect,row))
            for _,row in sorted(new,reverse=True):
                if row not in cuts: cuts.append(row)
        assert len(cuts)>begin, ("polar bound stalls",c,theta,bound)
    raise AssertionError("exhausted refinements")

def scores():
    def reject(x):
        raise ValueError("nonrational input")
    source=HOME/"large.json"  # Xiang's score file; not used by this archive
    raw=json.loads(source.read_text(),parse_float=reject,parse_constant=reject)
    result=[]
    for row in raw:
        assert type(row) is list and len(row)==5 and all(type(q) is str for q in row)
        params=tuple(map(R,row[4].split()))
        result.append((*map(R,row[:4]),params))
    return result

def cover(data,limit):
    # For each r-strip find the part unaccounted for by the anchor and height
    # tests. The reachable interval is closed at the height endpoint.
    assert MINIMUM<limit<=LARGE and 16*MAXH**2>LARGE and 15*LARGE>=16*BASE
    assert 2*MAXH**2 < (1-2*LARGE)**2 and 4*(1-BASE)<3
    assert R(3,8)-BASE < (6*BASE-2)**2
    assert R(3,8)-MINIMUM < R(2,75)
    assert R(3,5)*(R(3,8)-MINIMUM)+R(3,200)<R(2,75)
    for l,u,a,b,t in data:
        assert MINIMUM<=l<u<=LARGE and 0<a<b<=MAXH and len(t)==4
    rr=sorted({MINIMUM,limit}|{r for f in data for r in f[:2] if r<limit})
    for x,y in zip(rr,rr[1:]):
        h=low(x-BASE)
        for a,b in sorted((a,b) for l,u,a,b,_ in data if l<=x and y<=u):
            if a*a<=x-BASE or h>=a:
                h=max(h,b)
        assert 16*h*h>=y, ("uncovered",x,y,h)
    return len(rr)-1

def verify(pilot=True):
    started=monotonic_ns()
    end=MINIMUM+R(1,1000) if pilot else LARGE
    table=[r for r in scores() if r[0]<end]
    strips=cover(table,end)
    a4=tuple(R(x,100000000) for x in (45379091,44534610,24497089,350339))
    records=[]
    for i,(l,u,a,b,theta) in enumerate([(BASE,R(3,8),R(0),R(0),a4)]+table):
        F=rows(l,u,a,b)
        for c in (0,1):
            bound,k,n,m=certify(F,theta,c,anchor=i==0)
            assert bound<1
            records.append([i,c,str(bound),k,n,m])
    peak=max(R(r[2]) for r in records)
    return dict(verifier="polar B",r=[str(MINIMUM),str(end)],strips=strips,rows=len(table),labels=len(records),
                max_diam_sq_upper=str(peak),dd_calls=sum(z[-1] for z in records),
                elapsed_ms=(monotonic_ns()-started)//1000000,records=records)

if __name__=="__main__":
    print(json.dumps(verify(pilot="--full" not in sys.argv),indent=2))
