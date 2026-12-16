"""One configuration displaying a dependence on field. No external libraries."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as Q
from itertools import combinations
from math import lcm
import check

FACETS=[tuple(int(i)-1 for i in f) for f in
        '123 124 135 146 156 236 245 256 345 346'.split()]


def construct(h):
    eps=Q(1,10**6)
    t=[Q(i+1,7) for i in range(6)]
    xs=[tuple(u**k for k in range(1,6)) for u in t]
    a=[(sum(r*r for r in x)-u**6)/2 for x,u in zip(xs,t)]
    ys=[]
    b=[]
    for f in FACETS:
        poly=[Q(-1)]
        for i in f+f:
            old=poly
            poly=[Q(0)]*(len(old)+1)
            for j,w in enumerate(old):
                poly[j]-=t[i]*w
                poly[j+1]+=w
        poly[0]+=Q(1,2*7**6)
        assert len(poly)==7 and poly[-1]==-1
        y=tuple(r/2 for r in poly[1:-1])
        ys.append(y)
        b.append((sum(r*r for r in y)+poly[0])/2)
    pts=check.base(6,h)
    for sign,vecs,weights in ((-1,xs,a),(1,ys,b)):
        for v,w in zip(vecs,weights):
            pts.append((Q(1,2)+eps*v[0],sign*(Q(1,2)-eps*eps*w),*(eps*x for x in v[1:])))
    return check.perturb(pts,425,Q(1,10**36))


def rank(cols,p):
    basis={}
    for col in cols:
        v={r:a%p for r,a in col.items()}
        while v:
            i=max(v)
            if i not in basis:
                basis[i]={j:a*pow(v[i],-1,p)%p for j,a in v.items()}
                break
            scale=v[i]
            for j,a in basis[i].items():
                v[j]=(v.get(j,0)-scale*a)%p
                if not v[j]:del v[j]
    return len(basis)


def complex_betti(simplices,p):
    last=0
    result=[]
    for width in range(1,7):
        k=[s for s in simplices if len(s)==width]
        cols=[{s[:i]+s[i+1:]:(-1)**i for i in range(width+1)}
              for s in simplices if len(s)==width+1]
        r=rank(cols,p)
        result.append(len(k)-last-r)
        last=r
    return tuple(result)


def cliques(d,limit):
    graph=[set() for _ in range(20)]
    for (i,j),s in d.items():
        if s<=limit:
            graph[i].add(j)
    def extend(prefix,candidates):
        for i in candidates:
            part=prefix+(i,)
            yield part
            if len(part)<7:
                yield from extend(part,candidates.intersection(graph[i]))
    return list(extend((),set(range(20))))


def test(h):
    pts=construct(h)
    assert len(pts)==20
    L=lcm(*(v.denominator for q in pts for v in q))
    u=[[int(L*r) for r in q] for q in pts]
    d={(i,j):sum((a-b)**2 for a,b in zip(u[i],u[j])) for i,j in combinations(range(20),2)}
    assert len(set(d.values()))==190 and min(d.values())>0
    b=L*L
    death=d[0,2]
    assert d[0,1]==b and death==(1+h)**2*b and not any(b<x<death for x in d.values())
    for (i,j),s in d.items():
        if i<4 and j>=4: assert s<b
        if i>=4 and j>=4: assert (s<b)==(j<10 or i>=10 or i-4 in FACETS[j-10])
    target={(2,1):(1,0,0,0,1,1)}
    k=set(t for f in FACETS for a in [1,2,3] for t in combinations(f,a))
    assert complex_betti(k,2)==(1,1,1,0,0,0)
    assert complex_betti(k,3)==(1,0,0,0,0,0)
    for level,s in enumerate((b-1,b,death)):
        simp=cliques(d,s)
        for p in (2,3):
            assert complex_betti(simp,p)==target.get((p,level),(1,0,0,0,0,0))
    check.validate(pts,h,(0,0,0,1,1))


if __name__=='__main__':
    test(Q(1,10**25))
    print('On 20 sites the degree-four and degree-five pair occurs over F2 and is absent over F3.')
