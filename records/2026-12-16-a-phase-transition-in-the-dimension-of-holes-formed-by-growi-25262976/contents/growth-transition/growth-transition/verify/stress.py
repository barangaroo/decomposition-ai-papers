"""Adversarial checks and mutations of the finite consequences, data and verification paths."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import json
import subprocess
import sys
from fractions import Fraction as Q
from itertools import product
from math import factorial,prod
from pathlib import Path

import check, finite, geometry as G, independent, low, powers

here=Path(__file__).resolve().parent


def reject(call,*args):
    try:
        call(*args)
    except AssertionError:
        return
    raise AssertionError((call.__name__,args))


def invert(d,N,B):
    """Recover normalized powers of L. Eliminate u_1 before the triangular solve."""
    assert type(d) is int and d>1 and d%2==0 and len(B)==d+1
    assert B[-1]==0 and B[0]==1
    coeff=[Q(1)]+powers.coefficients(d,N)[1:]
    def rational(element):
        assert set(element.terms)=={(0,0)}
        return element.terms[0,0]
    def row(k):
        return rational(B[k-1])*factorial(k)/G.rising(2+Q(d,N),k-1)
    denom=row(d)
    b=[Q(0),Q(1)]
    for i in range(2,d+1):
        k=d+1-i
        p=[Q(1)]
        for _ in range(k):
            u=[Q(0)]*(d+1)
            for j,c in enumerate(p):
                if c:
                    for s,z in enumerate(b[:d+1-j]):u[j+s]+=z*c
            p=u
        b.append((row(k)/denom-p[d])/k)
    w=[Q(1)]+[b[i]*coeff[1]**i/coeff[i] for i in range(1,d+1)]
    assert all(x>0 for x in w)
    return [w[d-j]*w[d]**(j-1)/w[d-1]**j for j in range(d+1)]


def speeds():
    for d in range(2,11,2):
        for p in (1,3,8):
            B0=G.counts(d,p,[1]*(d+1))
            for L in ((2,),(1,2),(1,1,3),(2,3,9)):
                m=[Q(sum(i**j for i in L),len(L)) for j in range(d+1)]
                B=G.counts(d,p,m)
                assert invert(d,p,B)==[x/m[1]**j for j,x in enumerate(m)]
                assert B==G.counts(d,p,[v*7**i for i,v in enumerate(m)])
                ratios=[(B[j]/B0[j]).terms[0,0] for j in range(1,d)]
                if len(set(L))>1:
                    assert all(0<r<1 for r in ratios)
                else:assert all(r==1 for r in ratios)
                if d>2:
                    # Check convex interpolation without extracting any roots.
                    # F_i = m[d-i] / m[d]**(1-i/d), and f[i]=F_i**d.
                    f=[m[d-i]**d/m[d]**(d-i) for i in range(d+1)]
                    for cuts in product((0,1),repeat=d-1):
                        endpoints=[0]+[i+1 for i,x in enumerate(cuts) if x]+[d]
                        k=len(endpoints)-1
                        if k==1:continue
                        rhs=(f[1]**(d-1)/f[d-1])**(k-2)
                        lhs=prod(f[j-i] for i,j in zip(endpoints,endpoints[1:]))
                        assert (lhs/(f[1]*f[d-1]))**(d-2)<=rhs<=1


def finite_data():
    data={}
    for d in finite.DIMS:
        a=finite.limits(d)
        b=powers.bound(d)
        assert max(a[0],b[0])<min(a[1],b[1])
        assert finite.digits(a)==finite.digits(b)
        data['MEAN'+str(d)]=finite.digits(a)
    for d in (2,4,6,8,10,12):
        for p in range(1,d+1):
            if d%p:continue
            assert finite.make_input(d,p)[1:]==powers.coefficients(d,p)[1:]
            B=G.counts(d,p,[1]*(d+1))
            v=(sum(i*b for i,b in enumerate(B))/sum(B)).terms[0,0]
            for a,b in (finite.limits(d,p),powers.bound(d,p)):
                assert a<=v<=b
    return data


def all_data():
    a,b=check.verify(),independent.evaluate()
    assert set(a)==set(b)==set(('x','alpha','v','sig2','kappa','probability'))
    for k,(u,v) in a.items():
        l,r=b[k]
        assert max(u,l)<min(v,r)
        assert check.truncate((u,v))==check.truncate((l,r))
    short=low.verify()
    data={k:check.truncate(a[v],16) for k,v in
          [('ROOT','x'),('JUMP','alpha'),('VAR','sig2')]}
    data.update({k.upper():v[:18] for k,v in short.items()})
    data.update(finite_data())
    data.update(TAIL=str(finite.N),DIRECT=str(sum(range(1,13))*9),DIGITS='100')
    return data


def compare(v,data):
    assert all(v.get(k)==x for k,x in data.items())


def test_rejections():
    reject(check.verify,'5'+'0'*120)
    reject(independent.evaluate,'7'+'0'*120)
    reject(check.verify,check.ROOT[:-1]+'0')
    reject(independent.evaluate,independent.TARGET[:-1]+'9')
    reject(check.series,Q(0),True)
    reject(check.truncate,(Q(1,2),Q(3,4)),20)
    reject(low.digits,(Q(2),Q(201,100)),5)
    reject(G.counts,3,1,[1,3,2,2])
    reject(G.counts,3,0,[1]*4)
    reject(G.counts,3,1,[1,0,0,0])
    reject(G.direct,3,1,[1]*4,4)
    reject(G.counts,2,1.0,[1]*3)
    reject(finite.make_input,5,1)
    reject(powers.bound,6,4)
    reject(finite.limits,64,8,5)
    reject(finite.digits,(Q(1),Q(101,100)))
    for j in range(5):
        B=G.counts(4,2,[1]*5)
        B[j]=B[j]+Q(1,1000000000)
        reject(G.compare,4,2,[1]*5,B)
    B=G.counts(4,1,[1]*5)
    reject(G.compare,4,2,[1]*5,B)
    reject(G.compare,4,1,[1,1,2,4,8],B)
    reject(G.compare,4,1,[1]*5,B[:-1])
    print('rejected modified roots, input types, intervals, dimensions, speeds, exponents and rows')


if __name__=='__main__':
    for file in sorted(here.glob('*.py')):
        r=subprocess.run([sys.executable,'-O',str(file)],text=True,capture_output=True)
        assert r.returncode and 'Verification requires assertions' in r.stderr
    print('optimization refused by all verification scripts',flush=True)
    test_rejections()
    speeds()
    print('moment inversion, scale symmetry, strict extrema and all cuts through even d=10',flush=True)
    v=json.loads((here.parent/'values.json').read_text())
    data=all_data()
    compare(v,data)
    for k in data:
        draft=v.copy()
        draft[k]+='1'
        reject(compare,draft,data)
    print('two independent intervals for each displayed decimal, checked against values.json')
    print('rejected individual changes to',len(data),'numeric fields')
