"""Independent rational outer bounds and support-case enumeration for d5 < .5953.

Each fan is specified by five integer rays. Clip the square by enlarged
rational support inequalities, then by consecutive rays, and test all
squared distances. No import from planar_fans.py.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

# Pairs (k, s) name the directions k * 60 degrees + s * delta.
# Entries in these tables are bounds on support times 1000.
ALTERNATING = {(1,0):500,(3,0):500,(5,0):500}
DOMAINS = {
    '2': {(2,0):500,(3,0):500,(4,0):500},
    '11': {**ALTERNATING,(3,0):477},
    '121': {**ALTERNATING,(0,0):523,(1,1):500,(5,-1):500},
    '123': {**ALTERNATING,(0,0):523,(4,1):500,(5,-1):500},
    'extra': {**ALTERNATING,**{(i,s):500 for i in (0,2,4) for s in (-1,1)}},
}

RAYS = {
    '2': [(-1579686,4861470),(-5000000,0),(-1578990,-4861872),
          (4057618,-2972000),(4057040,2973000)],
    '11': [(-1541880,5000000),(-4770000,0),(-1541457,-5000000),
           (4055643,-2975421),(4055220,2976153)],
    '121': [(1636406,4736616),(-4051363,2982834),(-4059182,-2969291),
            (1622514,-4742488),(5230000,-8284)],
    '123': [(4249694,2639315),(-1196152,5000000),(-5000000,443188),
            (-1906148,-4622610),(3877036,-3284777)],
    'extra': [(2500000,4330127),(-3368326,3721598),(-4589758,-2050306),
              (519733,-5000000),(4907242,-1055608)],
}


def case_check(drop):
    images = []
    for key,planes in DOMAINS.items():
        if drop and key == 'extra':
            continue
        for j,sgn in product(range(6),(-1,1)):
            images.append((key, tuple((((j+sgn*k)%6,sgn*s),h) for (k,s),h in planes.items())))
    count = Counter()
    for flips in product((0,3),repeat=3):
        selected = [i+f for i,f in enumerate(flips)]
        tilted = list(product(selected,(-1,1)))
        for widths in product((0,1),repeat=3):
            known = {(k,0):500 for k in selected}
            for k,w in zip(selected,widths):
                # h(k) <= .477 or h(k+3) <= .523.
                if w:
                    known[(k,0)] = 477
                else:
                    known[((k+3)%6,0)] = 523
            for choices in product((0,3),repeat=6):
                available = known.copy()
                for (k,s),q in zip(tilted,choices):
                    available[((k+q)%6,s)] = 500
                for key,reqs in images:
                    if all(available.get(axis,999) <= h for axis,h in reqs):
                        count[key] += 1
                        break
                else:
                    raise AssertionError('uncovered support pattern')
    assert sum(count.values()) == 4096 and set(count) == set(DOMAINS)
    print('Support assignments',dict(count))


def bound(k,s,h):
    # k in half-steps of 30 degrees here. Compute rigorous component
    # enclosures by substituting the two endpoints for sqrt(3).
    root = [F(173205080,10**8),F(173205081,10**8)]
    assert root[0]**2 < 3 < root[1]**2
    t = F(619393*s,10000000)
    c,b = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    assert c*c+b*b == 1
    vals = []
    for r in root:
        co = [2,r,1,0,-1,-r,-2,-r,-1,0,1,r]
        x,y = F(co[k%12],2), F(co[(3-k)%12],2)
        vals.append((x*c-y*b, y*c+x*b))
    # On [-1,1]^2 errors in the two coefficients add.
    a,d = [round(v*10**6) for v in vals[0]]
    assert all(abs(x*10**6-a)+abs(y*10**6-d)<=2 for x,y in vals)
    return (a,d,1000*h+2)


def cut(P,L):
    a,b,c = L
    out = []
    for i,(x,y) in enumerate(P):
        u,v = P[i-1]
        before,after = a*u+b*v-c, a*x+b*y-c
        if (before > 0) != (after > 0):
            out.append(((after*u-before*x)/(after-before), (after*v-before*y)/(after-before)))
        if after <= 0:
            out.append((x,y))
    return out


def area2(P):
    return sum(x*P[(i+1)%len(P)][1] - y*P[(i+1)%len(P)][0] for i,(x,y) in enumerate(P))


def check_shape(key,mutate):
    whole = [(F(a),F(b)) for a,b in [(-1,-1),(1,-1),(1,1),(-1,1)]]
    for k in range(1,12,2):
        whole = cut(whole,bound(k,0,500))
    for (k,s),h in DOMAINS[key].items():
        whole = cut(whole,bound(2*k,s,h))
    assert area2(whole) > 0
    rays = RAYS[key].copy()
    if mutate and key == '11':
        rays[1] = (-4770000,1000000)
    assert len(rays) == 5
    area = maximum = F(0)
    for (x,y),(u,v) in zip(rays,rays[1:]+rays[:1]):
        assert x*v > y*u
        sector = cut(cut(whole,(y,-x,0)),(-v,u,0))
        assert area2(sector)>0
        area += area2(sector)
        for (a,b),(c,d) in combinations(sector,2):
            maximum = max(maximum,(a-c)**2+(b-d)**2)
    assert area == area2(whole)
    assert maximum < F(5953,10000)**2, 'oversized sector'
    print(key, 'squared diameter below', (maximum*10**9).__floor__()+1, 'billionths')
    return maximum


if __name__=='__main__':
    assert len(sys.argv)<=2
    mode = sys.argv[1] if len(sys.argv)>1 else ''
    assert mode in ('','--drop','--mutate','--base')
    if mode == '--base':
        square = [(F(a),F(b)) for a,b in [(-1,-1),(1,-1),(1,1),(-1,1)]]
        assert area2(cut(square,(1,0,0))) == 4
        print('Half-square has area 2')
    else:
        case_check(mode=='--drop')
        D = max(check_shape(name,mode=='--mutate') for name in DOMAINS)
        assert D + F(1607,2000)**2 < 1
        print('All five outer polygons pass at 1607/4000.')
