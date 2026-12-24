"""Exact five-part planar upper bound via fans over Q(sqrt(3)).

The polygon families 2, 11, 121, 123 are adapted from the layouts at
https://github.com/Vosatorp/Partitions. Section 3.2 of the paper gives the
reduction from arbitrary planar sets and the extra case; the hashes of the
layout files read are in PRIOR_WORK_SEARCH_LOG_2026-12-23.md.
The fan data were recomputed. No downloaded program or floating input is used.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


@dataclass(frozen=True)
class Quad:
    a: Q
    b: Q = Q(0)

    def __post_init__(self):
        assert isinstance(self.a, (Q,int)) and isinstance(self.b, (Q,int))
        object.__setattr__(self, 'a', Q(self.a))
        object.__setattr__(self, 'b', Q(self.b))

    def __add__(self, t):
        return Quad(self.a+t.a, self.b+t.b)

    def __neg__(self):
        return Quad(-self.a,-self.b)

    def __sub__(self,t):
        return self + (-t)

    def __mul__(self,t):
        return Quad(self.a*t.a+3*self.b*t.b, self.b*t.a+self.a*t.b)

    def __truediv__(self,t):
        n = t.a*t.a - 3*t.b*t.b
        return self * Quad(t.a/n,-t.b/n)

    def sign(self):
        a,b = self.a,self.b
        if not a and not b:
            return 0
        if a >= 0 and b >= 0:
            return 1
        if a <= 0 and b <= 0:
            return -1
        return 1 if (a > 0) == (a*a > 3*b*b) else -1

    def __lt__(self,t):
        return (self-t).sign() == -1


ZERO,ONE = Quad(0),Quad(1)
ORIGIN = (ZERO,ZERO)
HALF = Quad(Q(1,2))
STEP = (Quad(0,Q(1,2)), HALF)  # 30 degrees
r = Q(619393,10**7)
TILT = (Quad((1-r*r)/(1+r*r)), Quad(2*r/(1+r*r)))


def rotate(u,v):
    a,b = u
    c,d = v
    return a*c-b*d, a*d+b*c


def normal(token):
    # Tokens are multiples of 30, optionally shifted by one for +/- delta.
    deg = ((token+1)//30)*30
    shift = token - deg
    assert shift in (-1,0,1) and 0 <= deg <= 360
    p = (ONE,ZERO)
    for _ in range(deg//30):
        p = rotate(p,STEP)
    if shift:
        p = rotate(p,(TILT[0],TILT[1] if shift==1 else -TILT[1]))
    assert dot(p,p) == ONE
    return p


def dot(p,q):
    return p[0]*q[0] + p[1]*q[1]


def det(p,q):
    return p[0]*q[1] - p[1]*q[0]


def delta(p,q):
    return p[0]-q[0],p[1]-q[1]


def d2(p,q):
    u = delta(p,q)
    return dot(u,u)


def lerp(p,q,b):
    return tuple((ONE-b)*x+b*y for x,y in zip(p,q))


H = {30,90,150,210,270,330}
ALT = H | {60,180,300}
SETS = {
    '2': (H | {120,180,240}, {}, (11034,35000,58969,74056,85946)),
    '11': (ALT, {180:477}, (16818,35000,53183,71871,88131)),
    '121': (ALT | {0,61,299}, {0:523}, (24886,45511,64452,85000,114956)),
    '123': (ALT | {0,241,299}, {0:523}, (6245,26000,43346,66397,101381)),
    'extra': (ALT | {1,119,121,239,241,359}, {}, (15000,46510,73487,106515,133494))
}


def polygon(tokens,special):
    constraints = [(normal(t),Quad(Q(special.get(t,500),1000))) for t in sorted(tokens)]
    assert all(h.sign() == 1 for _,h in constraints)
    vertices = {}
    n = len(tokens)
    for i,j in combinations(range(n),2):
        (a,h),(b,k) = constraints[i],constraints[j]
        d = det(a,b)
        if not d.sign():
            continue
        p = ((h*b[1]-k*a[1])/d,(a[0]*k-b[0]*h)/d)
        if all(not val < dot(u,p) for u,val in constraints):
            assert dot(a,p) == h and dot(b,p) == k
            vertices[frozenset((i,j))] = p
    pairs = [frozenset((i,(i+1)%n)) for i in range(n)]
    assert set(pairs) == set(vertices)
    V = [vertices[p] for p in pairs]
    assert len(set(V)) == n
    for i in range(n):
        assert det(V[i-1],V[i]).sign() == 1
    return V


def fan(V,cuts):
    n = len(V)
    assert len(cuts) == 5 and 0 < cuts[0] < cuts[-1] < 10000*n
    def at(x):
        i,b = divmod(x,10000)
        return lerp(V[i%n],V[(i+1)%n],Quad(Q(b,10000)))
    area2 = ZERO
    for a,b in zip(cuts,(*cuts[1:],cuts[0]+10000*n)):
        assert a < b
        chain = [at(a), *(V[k%n] for k in range(a//10000+1,(b+9999)//10000)), at(b)]
        for p,q in zip(chain,chain[1:]):
            assert det(p,q).sign() == 1
            area2 = area2 + det(p,q)
        yield [ORIGIN,*chain]
    assert area2 == sum((det(V[k-1],V[k]) for k in range(n)),ZERO)


def main(mode):
    assert mode in ('','--base','--mutate','--thick')
    assert normal(360) == (ONE,ZERO)
    assert rotate(normal(180),normal(61)) == normal(241)
    assert rotate(normal(180),normal(299)) == normal(119)
    V = polygon(H,{})
    assert max(d2(p,q) for p,q in combinations(V,2)) == Quad(Q(4,3))
    if mode == '--base':
        print('Regular hexagon squared diameter 4/3')
        return
    target = Q(5953,10000)
    thickness = Q(402,1000) if mode=='--thick' else Q(1607,4000)
    all_bounds = []
    for case,(tokens,special,cuts) in SETS.items():
        if mode == '--mutate' and case == '2':
            cuts = (cuts[0]+1000, *cuts[1:])
        V = polygon(tokens,special)
        cells = list(fan(V,cuts))
        diameters = [max(d2(p,q) for p,q in combinations(C,2)) for C in cells]
        worst = max(diameters)
        assert worst < Quad(target**2), 'fan diameter too large'
        # A rational upper bound selected by exact comparisons, in millionths.
        lo,hi = 0,595300
        while hi-lo>1:
            mid = (lo+hi)//2
            if worst < Quad(Q(mid,10**6)**2):
                hi = mid
            else:
                lo = mid
        all_bounds.append(hi)
        print(case, 'vertices', len(V), 'diameter strictly below', Q(hi,10**6))
    assert len(all_bounds) == 5
    assert target**2 + 4*thickness**2 < 1, 'thickness too large'
    print('Largest upper bound in millionths', max(all_bounds))
    print('At thickness',thickness,'squared diameter below',target**2+4*thickness**2)


if __name__ == '__main__':
    assert len(sys.argv) <= 2
    main(sys.argv[1] if len(sys.argv)==2 else '')
