"""Exact marginal witnesses, one-variable comparisons, Pauli cutoffs."""
from fractions import Fraction as F
from math import comb
import sys

if not __debug__:
    raise SystemExit('Run without -O.')


def witness(k, p, x):
    return [k, comb(k,2), comb(k,3), comb(k,4)-p, p*(k-4-4*x)]


def constraints(t, x):
    return [
        ([4*x,-8*x,12*x,-11*x-1,4],24*(7-15*x)),
        ([2*x,-4*x,6*x,-4*x-1,2],8*(7-12*x)),
        ([0,4,-6,5,0],56),
        ([0,4*(5*x-3),-6*(4*x-3),3*(7*x-6),6],56*x)
    ][t]


def inner(v,w):
    return sum(a*b for a,b in zip(v,w))


def test(t,x):
    coeff, denom = constraints(t,x)
    assert denom > 0
    mu = [8*x,28*x*x,56*x**3,56*x**4,0]
    return inner(coeff,mu)/denom


def planes(s):
    return set(v for v in range(256) if v.bit_count() == 4
               and v & s == v
               and all(sum((i>>j)&1 for i in range(8) if (v>>i)&1)%2 == 0
                       for j in range(3)))


def duals():
    types = set((i.bit_count(),len(planes(i))) for i in range(256))
    assert len(types)==10
    intervals = [(F(1,4),F(1,3)),(F(1,3),F(3,8)),(F(1,2),F(3,4)),(F(3,4),F(1))]
    for i,(l,h) in enumerate(intervals):
        for x in l,h:
            coeff,denom = constraints(i,x)
            assert denom > 0
            for k,p in types:
                assert inner(coeff,witness(k,p,x)) >= (k==8)*denom
    print("marginal weights",len(types),"types",len(intervals),"intervals")


def cubic(f, lo, hi, strict=False):
    # The assumed degree is at most three, with an extra evaluation as a check.
    g = lambda t: (1+t)**3*f((lo+t*hi)/(1+t))
    c0,c3 = f(lo),f(hi)
    c2 = (g(3)-3*g(1)+2*c0-24*c3)/6
    c1 = g(1)-c0-c2-c3
    for t in [F(2),F(1,2),F(3,5)]:
        assert g(t)==c0+c1*t+c2*t*t+c3*t**3
    assert min(c0,c1,c2,c3)>=0 and (not strict or min(c0,c1,c2,c3)>0)
    return c0,c1,c2,c3


def scalars():
    for i,(l,h) in enumerate([(F(1,4),F(1,3)),(F(1,3),F(3,8)),
                               (F(1,2),F(3,4)),(F(3,4),F(21,25))]):
        m = F(5,64) if i<2 else F(2,5)
        poly = lambda z: (m-test(i,z)/z**2)*constraints(i,z)[1]
        print("quadratic",i,*cubic(poly,l,h,strict=i!=1))
        assert (poly(h)==0)==(i==1)
    def derivative(x):
        q=1-x
        return 8*(1-7*q+14*q**2-28*q**3)-2*test(3,x)/x
    print("derivative",*cubic(derivative,F(21,25),F(1),True))
    assert test(1,F(3,8))==F(45,8**4)
    assert F(7,8)**4>F(5,9) and F(7,8)**6>F(2,5)


def cutoffs():
    for width, low, m in [(F(3,20),F(16,3), F(5,9)),
                          (F(24,125),F(2),F(8,9)**4),
                          (F(24,125),F(9,4),F(20,23)**4),
                          (F(24,125),F(23,10),F(5,9))]:
        if '--mutate' in sys.argv:
            width=F(1,10)
        y = (1-2*width)**2
        f = (1+y*(low-1)*(low+2-y))/low**2
        assert f == y+(y-y*y)/low+(1-y)**2/low**2
        assert f < m, 'Pauli threshold'
    for u in map(lambda x:F(x,8), range(9)):
        assert 4*(1-u*u+u**4)-(u+1)*(-2*u+4*u**3)==(1-u)*(4+6*u+4*u*u)
    print("four strict Pauli cutoffs and monotone fidelity cap")


if __name__ == '__main__':
    duals()
    if '--base' not in sys.argv:
        scalars()
        cutoffs()
