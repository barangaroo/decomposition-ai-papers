"""Two exact variance calculations in Q(theta), theta^8 + 22 theta^4 - 7 = 0."""
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path

BASE = Path(__file__).resolve().parents[2]
SOURCE = BASE / "x55-gd-stepsize-obsf-n4/certificates/obsf_exact_gram_certificates.json"
zero = (F(0),)*8
one = (F(1),) + zero[1:]


def scale(x, t):
    return tuple(t*v for v in x)


def add(a, b):
    return tuple(x+y for x,y in zip(a,b))


def mul(a,b):
    out = [F(0)]*15
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    for i in range(14,7,-1):
        out[i-4] -= 22*out[i]
        out[i-8] += 7*out[i]
    return tuple(out[:8])


def interval(x, low, high):
    return (sum(c*(low if c>=0 else high)**j for j,c in enumerate(x)),
            sum(c*(high if c>=0 else low)**j for j,c in enumerate(x)))


def variance(steps, lam, gradient):
    v=zero
    for h in steps:
        a=add(one,scale(h,-lam))
        v=add(mul(mul(a,a),v),mul(h,h) if gradient else one)
    return v


def physical(steps,lam,gradient):
    total=zero
    for signs in product((-1,1),repeat=len(steps)):
        x=zero
        for h,s in zip(steps,signs):
            g=scale(x,lam)
            if gradient:
                g=add(g,scale(one,s))
            x=add(x,scale(mul(h,g),-1))
            if not gradient:
                x=add(x,scale(one,s))
        total=add(total,mul(x,x))
    return scale(total,F(1,2**len(steps)))


if __name__=="__main__":
    data=json.loads(SOURCE.read_text())["schedules"]
    schedules = [[tuple(F(*v) for v in h) for h in data[k]["stepsizes"]]
                 for k in ("N4_A","N4_B")]
    first,second=schedules
    assert first==[second[1],second[0],*second[2:]]
    assert mul(first[1],first[1])==scale(one,2)
    low,high=[F(*v) for v in data["N4_A"]["root_interval"]]
    poly=lambda x:x**8+22*x**4-7
    assert 0<low<high and poly(low)<0<poly(high)
    for _ in range(70):
        mid=(low+high)/2
        if poly(mid)<0: low=mid
        else: high=mid
    for lam in (F(1,2),F(1)):
        for gradient in (False,True):
            values=[variance(S,lam,gradient) for S in schedules]
            assert values==[physical(S,lam,gradient) for S in schedules]
            a,b,c,d=first
            pair=mul(scale(add(a,scale(b,-1)),lam),scale(mul(a,b),-2) if gradient else
                     add(scale(one,2),scale(add(a,b),-lam)))
            for h in (c,d):
                multiplier=add(one,scale(h,-lam))
                pair=mul(pair,mul(multiplier,multiplier))
            assert pair==add(values[0],scale(values[1],-1))
            bounds=[interval(x,low,high) for x in values]
            i=int(bounds[1][0]<bounds[0][0])
            assert bounds[i][1]<bounds[1-i][0]
            assert all(v-u<F(1,10**8) for u,v in bounds)
            print(lam,'gradient' if gradient else 'post-update',
                  [round(float((u+v)/2),9) for u,v in bounds], 'winner','AB'[i])
