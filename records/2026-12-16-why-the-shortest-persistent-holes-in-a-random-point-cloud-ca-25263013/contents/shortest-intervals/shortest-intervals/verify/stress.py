"""Ternary relative ranks from integer coordinates. No persistence reduction."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from pathlib import Path
from random import Random
import subprocess,sys
import check,fields,rates


def squared(p):
    size=lcm(*(c.denominator for row in p for c in row))
    mat=[tuple(int(c*size) for c in row) for row in p]
    sq={ij:sum((a-b)**2 for a,b in zip(mat[ij[0]],mat[ij[1]]))
        for ij in combinations(range(len(p)),2)}
    assert len(set(sq.values()))==len(sq) and min(sq.values())>0
    return sq,size*size


def rank(columns):
    pivots={}
    for col in columns:
        z=dict(col)
        while z:
            i=min(z)
            if i not in pivots:
                pivots[i]={j:(v*z[i])%3 for j,v in z.items()}
                break
            s=z[i]
            for j,v in pivots[i].items():
                z[j]=(z.get(j,0)-s*v)%3
                if z[j]==0:
                    del z[j]
    return len(pivots)


def consecutive(p,one=False):
    """For adjacent b<D use rank B2 - rank(proj B2) - rank B1."""
    sq,unit=squared(p)
    values=sorted(sq.values())
    times={tuple(s):max(sq[e] for e in combinations(s,2))
           for k in range(2,len(p)+1) for s in combinations(range(len(p)),k)}
    levels=defaultdict(list)
    for s in times:
        if len(s)>=3:
            levels[times[s]].append(s)
    counts=Counter()
    for a,b in zip(values,values[1:]):
        if one and a!=unit:
            continue
        old,new,proj=(defaultdict(list) for _ in range(3))
        for s in levels[a]+levels[b]:
            j=len(s)-2
            faces={s[:i]+s[i+1:]:(1 if i%2==0 else 2) for i in range(len(s))}
            col={t:c for t,c in faces.items() if times[t]>=a}
            new[j].append(col)
            if times[s]==a:
                old[j].append(col)
            else:
                proj[j].append({t:c for t,c in col.items() if times[t]==b})
        for j in new:
            m=rank(new[j])-rank(proj[j])-rank(old[j])
            assert m>=0
            if m:
                counts[j,F(a,unit),F(b,unit)]+=m
    return counts


def random_test(seed):
    rng=Random(seed)
    d=2+seed%3
    n=5+seed%4
    p=[tuple(rng.randrange(10**6) for _ in range(d)) for _ in range(n)]
    sq,_=squared(p)
    v=sorted(sq.values())
    nextval=dict(zip(v,v[1:]))
    expected=Counter(a for a in check.intervals(p) if nextval[a[1]]==a[2])
    found=consecutive(p)
    assert expected==found
    return len(nextval),sum(found.values())


def reject(fn,*args):
    try:
        fn(*args)
    except AssertionError:
        return 1
    raise AssertionError('damaged input was accepted')


def main():
    tested=0
    for name,p,h,profile in check.tests():
        expected=Counter({(j+1,F(1),(1+h)**2):m for j,m in enumerate(profile) if m})
        assert consecutive(p,True)==expected
        tested+=1
    assert tested==13
    assert all(j!=2 for j,a,b in check.intervals(check.seven(F()),False))
    a,b=map(sum,zip(*(random_test(i) for i in range(256))))
    print('Random adjacent pairs',a,'with',b,'positive bars.')
    assert a==4480 and b==45
    h=F(1,10**6)
    p=check.seven(h)
    bad=reject(check.validate,p,h,(0,1),False)
    bad+=reject(check.validate,p,h/2,(0,2),False)
    bad+=reject(check.validate,p[:-1],h,(0,2),False)
    bad+=reject(check.validate,p+[p[0]],h,(0,2),False)
    # A failed larger gap bridges other distances in the nested pattern.
    wide=F(1,10**9)
    p=check.perturb(check.higher(0,[1,1],wide),91,F(1,10**250))
    bad+=reject(check.validate,p,wide,(0,0,1,1))
    sq,unit=squared(p)
    assert sum(unit<v<sq[0,2] for v in sq.values())==3
    assert bad==5
    f=fields.FACETS[0]
    try:
        fields.FACETS[0]=(0,1,4)
        bad+=reject(fields.test,F(1,10**25))
    finally:
        fields.FACETS[0]=f
    bad+=reject(rates.floor_digits,(F(1),F(1)+F(1,10**40)))
    bad+=reject(check.validate,check.seven(h),h,(-1,2),False)
    bad+=reject(check.validate,check.seven(h),h,(False,2),False)
    bad+=reject(check.validate,check.seven(h),h,(0,2.0),False)
    assert bad==10
    for script in ('check.py','stress.py','fields.py','rates.py'):
        r=subprocess.run([sys.executable,'-O',str(Path(__file__).with_name(script))],
                         capture_output=True,text=True)
        assert r.returncode and 'Verification requires assertions' in r.stderr
    print('Ternary ranks agree. Ten mutations and optimized execution rejected.')


if __name__=='__main__':
    main()
