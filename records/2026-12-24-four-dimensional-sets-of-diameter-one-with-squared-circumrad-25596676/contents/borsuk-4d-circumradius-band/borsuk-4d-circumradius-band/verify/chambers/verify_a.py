from __future__ import annotations
"""Exact replay A of the slanted width dichotomy and bounded row sums."""
if not __debug__:
    raise RuntimeError("Verification requires assertions")
from fractions import Fraction as Q
from pathlib import Path
from time import monotonic_ns
import json
import sys
import compare_a as cross
from compare_a import polar

ROOT=Path(__file__).resolve().parent
DEN=10**8
SIDE=Q(61,100)
MAXH=Q(152,1000)
ANCHOR=Q(3641,10000)
LOW=Q(3655,10000)
HIGH=Q(3665,10000)

def controls():
    assert 16*MAXH**2>HIGH and HIGH<SIDE**2
    g=1-2*HIGH
    assert 2*MAXH**2<g*g
    upper=1-2*Q(355,1000)
    v=MAXH**2/(g+2*MAXH**2)
    assert g/2-upper**2/4-(1+upper)*v>0
    # Before the tetrahedral projection is known acute.
    for mu in (Q(0),Q(19,100),Q(1,5)):
        upperR=(1-2*mu)*(Q(3,8)-Q(355,1000))+3*mu*mu/8
        if mu<=Q(19,100):assert upperR<Q(2,75)
        if mu>=Q(19,100):assert upperR<Q(19,100)**2
    assert Q(3,8)-ANCHOR<(1-3*(1-2*ANCHOR))**2 and 4*(1-ANCHOR)<3

def mass(S,n,radius):
    # S is an upper bound if the extremal tetrahedral radius at S is too small.
    assert 0<=n<=S<1
    d=Q(3,8)-radius
    assert 0<=d<Q(1,8)
    if S*(1-8*d)>=16*d or S>=2*n:
        return
    x=S-n
    y=n-x
    if x<=y:
        assert 1+y-2*x*x>0
        W=2+2*(1-x)**2/(1+y-2*x*x)
    else:
        z=x-y
        assert 1-z*z-2*y*y/(1+x)>0
        W=1+2/(1+x)+(1-z-2*y/(1+x))**2/(1-z*z-2*y*y/(1+x))
    assert W*(1-2*radius)<1, ("inadmissible mass",S,n,radius)

def envelope(cell):
    l,u,a,b,T,H,S=cell
    G=1-2*l
    hmax=min(H,polar.sqhi(u))
    cap=min(Q(1,5),G/2+a*a/(G+2*a*a))
    m=max(T,a*(1/cap-1))
    assert 0<m<=hmax and m**2<=u
    n=min(S,G*(1+hmax/a)-1)
    mass(S,n,l-b*b)
    rows=[(0,0,0,0,-u)]
    for coeff in polar.slope(S,n,n/4,6):
        rows.append((*coeff,a+b,l-1-(b-a)*polar.sqhi(u)))
    Y=polar.sqhi(u-m*m)
    Z=polar.sqhi(3)*Y
    Z1=(G*(1+m/a)-1)/(2*polar.sqlo(2))+Z*(1-polar.sqlo(1-n))
    assert 2*u+u*polar.sqhi(2*u/3)<1
    rows.append((-Z,-2*Y,-min(Z,Z1),-2*m,l-1))
    return rows,[(0,0,0,-1,m-1)]

def flip(rows):
    return [(a,b,c,-d,e) for a,b,c,d,e in rows]

def parse(raw):
    def refuse(_):raise ValueError("noninteger")
    rows=json.loads(raw,parse_float=refuse,parse_constant=refuse)
    assert type(rows) is list and rows
    result=[]
    for row in rows:
        assert type(row) is list and all(type(x) is int and abs(x)<=5*DEN for x in row)
        assert len(row)>=9
        kind,ext=row[7:9]
        assert kind in (0,1) and ext==0 and len(row)==(13,38)[kind]
        cell=tuple(Q(x,DEN) for x in row[:7])
        l,u,a,b,T,H,S=cell
        assert LOW<=l<u<=HIGH and 0<a<b<=MAXH and 0<=T<H<=SIDE and 0<S<1
        payload=tuple(Q(x,DEN) for x in row[9:])
        if kind:assert payload[1]>0 and payload[3]>0
        result.append((cell,kind,payload))
    return result

def check_cover(rows,top=HIGH):
    controls()
    assert LOW<top<=HIGH
    rects=[z[0] for z in rows]
    breaks=sorted({LOW,top}|{r for q in rects for r in q[:2] if r<=top})
    cells=[0,0,0]
    for l,u in zip(breaks,breaks[1:]):
        here=[q for q in rects if q[0]<=l and q[1]>=u]
        hs=sorted({Q(0),MAXH}|{h for q in here for h in q[2:4]})
        for a,b in zip(hs,hs[1:]):
            if l-b*b>=ANCHOR:cells[0]+=1;continue
            if 16*a*a>u:cells[1]+=1;continue
            ts=sorted((q[4],q[5]) for q in here if q[2]<=a and q[3]>=b)
            stop=Q(0)
            for j,k in ts:
                if j<=stop:stop=max(stop,k)
            assert stop==SIDE,("gap",l,u,a,b,stop)
            cells[2]+=1
    return cells

def compare(row):
    cell,kind,data=row
    F,extra=envelope(cell)
    if kind==0:
        return [polar.certify(F,data,i,extra=extra) for i in (0,1)]
    H,P,A,M,B=data[:5]
    ranges=[(F,extra,H,P,A,M,B,data[5:9],data[13:21]),
            (flip(F),flip(extra),1-H,M,B,P,A,data[9:13],data[21:29])]
    out=[]
    for fs,ex,h,w,c,v,e,t,duo in ranges:
        # If the direct cut holds on the whole body, use one pair of rules.
        for i in (0,1):
            out.append(polar.certify(fs,t,i,extra=ex+[(0,0,w,-1,-c)]))
        # Otherwise use a witness on the opposite side and the width pivot.
        for i in (0,1,2):
            out.append(cross.certify(fs,duo,i,v,e,h,extra=ex))
    return out

def verify(file=ROOT/"pilot.json",top=HIGH):
    start=monotonic_ns()
    data=parse(Path(file).read_bytes())
    cells=check_cover(data,top)
    anchor=polar.data(ANCHOR,Q(3,8),Q(0),Q(0),6)[1:4]
    runs=[[polar.certify(anchor,polar.THETA4,c,anchor=True) for c in (0,1)]]
    for i,row in enumerate(data):
        try:runs.append(compare(row))
        except Exception:
            print("failed row",i,row[0],file=sys.stderr)
            raise
    details=[(j,k,str(d),cuts,vertices,calls) for j,batch in enumerate(runs)
             for k,(d,cuts,vertices,calls) in enumerate(batch)]
    maximum=max(Q(p[2]) for p in details)
    assert maximum<1
    return dict(verifier="slanted A",band=[str(LOW),str(top)],coverage=cells,rows=len(data),
                comparisons=len(details),maximum=str(maximum),dd_calls=sum(p[-1] for p in details),
                elapsed_ms=(monotonic_ns()-start)//10**6,details=details)

if __name__=="__main__":print(json.dumps(verify(*sys.argv[1:]),indent=2))
