from __future__ import annotations
"""Second exact check for the slanted width dichotomy.

No call to the proposer or to verification A. Matrix coefficients come
from a separate homogeneous expansion. Equality of bounds is not assumed.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions")
from fractions import Fraction as R
from math import factorial
from pathlib import Path
from time import monotonic_ns
import json
import sys
from compare_b import certify as compare_labels
from compare_b import other

BASE=R(3641,10000)
START=R(731,2000)
END=R(733,2000)
TMAX=R(61,100)
CEILING=R(19,125)
HERE=Path(__file__).resolve().parent

def decode(data):
    def invalid(z):raise ValueError("rational tokens required")
    items=json.loads(data,parse_float=invalid,parse_constant=invalid)
    assert type(items)==list and len(items)>0
    table=[]
    for q in items:
        assert type(q)==list and len(q) in (13,38)
        assert all(type(x)==int and -500000000<=x<=500000000 for x in q)
        assert q[7:9]==([0,0] if len(q)==13 else [1,0])
        z=[R(x,100000000) for x in q]
        l,u,a,b,lo,hi,mass=z[:7]
        assert START<=l<u<=END and R(0)<a<b<=CEILING
        assert 0<=lo<hi<=TMAX and 0<mass<1
        if len(q)==38:assert min(z[10],z[12])>0
        table.append((l,u,a,b,lo,hi,mass,z[9:]))
    return table

def cover(data,end=END):
    assert START<end<=END and 16*CEILING**2>end and TMAX**2>end
    assert 4*(1-BASE)<3 and R(3,8)-BASE<(6*BASE-2)**2
    assert 2*CEILING**2<(1-2*END)**2
    # Strict positivity of the derivative of h (1/mu(h) - 1).
    smallest=1-2*END
    largest=R(29,100)
    vmax=CEILING**2/(smallest+2*CEILING**2)
    assert smallest*(2-largest)/4>(1+largest)*vmax
    assert R(1,50)<R(2,75)
    assert R(31,50)*R(1,50)+R(3,8)*R(19,100)**2<R(2,75)
    assert R(3,5)*R(1,50)+R(3,200)<R(19,100)**2
    # At a fixed depth T, the active rectangles must cover the full height
    # interval above the automatic four-anchor range.
    breaks=sorted({R(0),TMAX}|{v for row in data for v in row[4:6]})
    strips=0
    for left,right in zip(breaks,breaks[1:]):
        available=[q for q in data if q[4]<=left and q[5]>=right]
        radii=sorted({START,end}|{v for q in available for v in q[:2] if v<end})
        for x,y in zip(radii,radii[1:]):
            strips+=1
            last=R(0)
            for a,b in sorted(row[2:4] for row in available if row[0]<=x and y<=row[1]):
                if a*a<=x-BASE or a<=last:last=max(last,b)
            assert last*last*16>=y,("domain hole",x,y,last,left,right)
    return strips

def check_deficit(s,n,r):
    assert 0<=n<=s<1 and R(1,4)<r<=R(3,8)
    if s>=2*n or (3-8*r)*(s+2)<=s:return
    # Solve (I+D*) z=1 by elimination, for the relevant minimum cost graph.
    p=s-n
    if 2*p<n:
        m=[(0,1,2*n-s),(0,2,p),(1,2,p)]
    else:
        m=[(0,3,2*p-n),(1,2,p),(0,2,n-p),(0,1,n-p)]
    M=[[R(i==j) for j in range(4)]+[R(1)] for i in range(4)]
    for i,j,x in m:M[i][j]=M[j][i]=x
    assert all(1<=sum(row[:4])<=1+n for row in M)
    assert sum(x for _,_,x in m)==s
    for j in range(4):
        assert M[j][j]>0
        M[j]=[x/M[j][j] for x in M[j]]
        for i in range(4):
            if i==j:continue
            M[i]=[a-M[i][j]*b for a,b in zip(M[i],M[j])]
    z=[q[4] for q in M]
    assert min(z)>0
    assert R(1,2)-1/(2*sum(z))<r,("deficit bound",s,n,r)

def contacts(item,order=6):
    l,u,a,b,lo,hi,s,_=item
    g=1-2*l
    depth=max(4*a,a*(2*(g+2*a*a)/(g*(g+2*a*a)+2*a*a)-1),lo)
    ceiling=min(other.high(u),hi)
    assert 0<depth<=ceiling and depth**2<=u
    n=min(s,g*(a+ceiling)/a-1)
    check_deficit(s,n,l-b*b)
    values=other.matrix_cost(s,order)
    r=other.low(1-n)
    roots,inv=1-r,1/r
    for i in range(1,order+1):
        f=R(factorial(2*i),factorial(i)**2*4**i*(2*i-1))
        roots-=n**i*f
        inv-=2*i*n**(i-1)*f
    assert min(roots,inv)>=0
    out=[]
    for k in range(1,4):
        row=[]
        for j in range(1,4):
            v=R(j,4)-R(max(k+j-4,0),k)-values[k,j]
            v-=other.high(R(j*(4-j),4))*(other.high(R(4-k,4*k))*roots+n*inv/4)
            row.append(v*(other.high(2) if v<0 else other.low(2)))
        out.append(tuple(row+[a+b,l-1-(b-a)*other.high(u)]))
    assert 2*u**3<3*(1-2*u)**2 and 1-2*u>0
    Y=other.high(u-depth**2)
    bound=other.high(3*Y**2)
    modified=(g*(a+depth)-a)/(2*a*other.low(2))+(1-r)*bound
    out.extend([(-bound,-2*Y,-min(modified,bound),-2*depth,l-1),(0,0,0,0,-u)])
    return out,depth

def compare(item):
    F,d=contacts(item)
    coeffs=item[-1]
    def move(sign):return [(*q[:3],sign*q[3],q[-1]) for q in F],[(0,0,0,-sign,d-1)]
    if len(coeffs)==4:
        rows,planes=move(1)
        return [other.certify(rows,coeffs,k,extra=planes) for k in range(2)]
    assert len(coeffs)==29
    result=[]
    pivot=coeffs[0]
    for offset in (0,1):
        rows,planes=move((-1)**offset)
        start=5+offset*4
        cut=coeffs[start:start+4]
        w,D=coeffs[1+2*offset:3+2*offset]
        for part in range(2):
            result.append(other.certify(rows,cut,part,extra=planes+[(0,0,w,-1,-D)]))
        rows,planes=move((-1)**(offset+1))
        bound=1-pivot if offset==0 else pivot
        i=21-8*offset
        for mode in range(3):
            result.append(compare_labels(rows,coeffs[i:i+8],mode,w,D,bound,extra=planes))
    return result

def verify(path=HERE/"pilot.json",end=END):
    before=monotonic_ns()
    items=decode(Path(path).read_text())
    strips=cover(items,end)
    base=other.rows(BASE,R(3,8),R(0),R(0))
    t4=[R(i,100000000) for i in (45379091,44534610,24497089,350339)]
    checks=[[other.certify(base,t4,c,anchor=True) for c in range(2)]]
    for i,row in enumerate(items):
        try:checks.append(compare(row))
        except Exception:
            print("failed row",i,row[:7],file=sys.stderr)
            raise
    records=[]
    for i,group in enumerate(checks):
        for j,(max_d2,cuts,n,calls) in enumerate(group):
            assert max_d2<1 and cuts>0 and n>0
            records.append([i,j,str(max_d2),cuts,n,calls])
    return dict(verifier="slanted B",band=[str(START),str(end)],strips=strips,rows=len(items),
                comparisons=len(records),maximum=str(max(R(v[2]) for v in records)),
                dd_calls=sum(rec[5] for rec in records),elapsed_ms=(monotonic_ns()-before)//1000000,
                details=records)

if __name__=="__main__":print(json.dumps(verify(*sys.argv[1:]),indent=2))
