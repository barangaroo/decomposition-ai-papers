"""Exact Rips profiles in the paper. Standard library, no input files."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as F
from itertools import combinations
from random import Random


def circle(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def seven(h):
    p=[(0,0,0),(F(24,25),-F(7,25),0),(1+h,0,0),(F(1,25),F(1,5),0)]
    for y,z in [(1,0),(-F(8,17),F(15,17)),(-F(8,17),-F(15,17))]:
        p.append((F(1,2), -F(1,25)+F(3,5)*y, F(3,5)*z))
    return p


def base(dim,h):
    c,s=circle(F(1,1000))
    return [(0,)*dim,(1,)+(0,)*(dim-1),
            ((1+h)*c,(1+h)*s)+(0,)*(dim-2),(0,s)+(0,)*(dim-2)]


def five(k,h):
    assert 1<=k<=4
    p=base(3,h)
    ts=(F(),F(8,11),F(40,13),-F(40,13),-F(8,11))
    for y,z in map(circle,ts[:k+1]):
        p.append((F(1,2),F(43,50)*y,F(43,50)*z))
    return p


def twin(betti,r):
    """Near (1/2,+-1/2), connected at unit scale, positive Betti vector betti."""
    if not betti:
        return [(F(1,2),s*(F(1,2)-r/4)) for s in (-1,1)]
    n,*tail=betti
    step=r/(2+n)
    u=step*step/100
    if tail:
        # Add two sites of a slightly long tilted pair after shrinking the core.
        t=u/8
        c,s=circle(t)
        w=(1+t*t/4)/2
        p=twin(tail,t*t/100)
        p.extend((F(1,2)+j*w*s,j*w*c) for j in (-1,1))
    else:
        p=twin([],u)
    for i in range(1,n+1):
        p.extend((F(1,2)+step*i,j*(F(1,2)-u)) for j in (-1,1))
    return p


def higher(k,betti,h):
    assert k in (0,1)
    p=base(2+k,h)
    for x,y in twin(betti,F(1,100)):
        p.append((x,y,F(1,4)) if k else (x,y))
    if k:
        p.append((F(1,2),0,-F(4,5)))
    return p


def perturb(p,seed,scale):
    rng=Random(seed)
    return p[:3]+[tuple(x+scale*rng.randint(-100,100)/100 for x in v) for v in p[3:]]


def tests():
    for h in (F(1,10**6),F(1,10**12)):
        yield 'seven',perturb(seven(h),141,F(1,10**5)),h,(0,2)
    h=F(1,10**9)
    for k in range(1,5):
        yield 'pentagon',perturb(five(k,h),20+k,F(1,10**10)),h,(0,k)
    yield 'loop',perturb(base(2,h),53,F(1,10**10)),h,(1,)
    h=F(1,10**190)  # smaller than every other cross-edge margin
    for k,b in ((0,[1]),(0,[3]),(0,[0,2]),(0,[1,1]),(1,[1,1]),(0,[0,0,1])):
        yield 'higher',perturb(higher(k,b,h),91,F(1,10**250)),h,(0,k,*b)


def filtration(p,strict=True):
    d={(i,j):sum((x-y)**2 for x,y in zip(p[i],p[j]))
       for i,j in combinations(range(len(p)),2)}
    assert len({len(x) for x in p})==1 and min(d.values())>0
    if strict:
        assert len(d)==len(set(d.values()))
    v=sorted(set(d.values()))
    rank={x:i+1 for i,x in enumerate(v)}
    assert v[0]>0
    return [F(0)]+v,{e:rank[x] for e,x in d.items()}


def intervals(p,strict=True,until=None):
    """All positive intervals via binary reduction on simplices up to until."""
    v,d=filtration(p,strict)
    n=len(p)
    t={()}
    levels={():0}
    for i in range(n):
        for sub in tuple(t):
            u=max([levels[sub]]+[d[j,i] for j in sub])
            if until is None or v[u]<=until:
                t.add(sub+(i,))
                levels[sub+(i,)]=u
    t.remove(())
    simplices=sorted(t,key=lambda s:(levels[s],len(s),s))
    index={s:i for i,s in enumerate(simplices)}
    pivots={}
    out=[]
    for s in simplices:
        if len(s)<2:
            continue
        col=sum(1<<index[s[:j]+s[j+1:]] for j in range(len(s)))
        while col:
            last=col.bit_length()-1
            if last in pivots:
                col^=pivots[last]
            else:
                pivots[last]=col
                a,b=levels[simplices[last]],levels[s]
                assert a<=b
                if 0<a<b:
                    out.append((len(s)-2,v[a],v[b]))
                break
    return sorted(out)


def validate(p,h,profile,strict=True):
    assert profile and all(type(entry) is int and entry>=0 for entry in profile) and any(profile)
    death=(1+h)**2
    v,d=filtration(p,strict)
    assert v[d[0,1]]==1 and v[d[0,2]]==death and d[0,2]==d[0,1]+1
    kept=[a for a in intervals(p,strict,death) if a[1]==1 or a[2]==death]
    expected=[(i+1,F(1),death) for i,m in enumerate(profile) for _ in range(m)]
    assert kept==expected,(kept,expected)


if __name__=='__main__':
    items=list(tests())
    for name,p,h,m in items:
        validate(p,h,m)
    assert len(items)==13 and max(map(lambda a:len(a[1]),items))==13
    print('Exact binary profiles match for 13 configurations with distinct distances.')
