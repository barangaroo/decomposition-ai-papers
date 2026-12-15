"""Exact chamber subdivision for a regular simplex of five anchor balls."""
from functools import cached_property
from itertools import combinations
from math import isqrt, sqrt
GRID = 1_000_000
B_NUM, B_DEN = 12649, 20000
DEN = 5*B_DEN
PAIRS = list(combinations(range(4), 2))

def dot(a, b):
    return sum(x*y for x,y in zip(a,b))

def dist2(a, b):
    return sum((x-y)**2 for x,y in zip(a,b))

center = tuple(B_NUM*(5*(i==4)-1) for i in range(5))
perm = (0,4,3,2,1)
ORIGIN = (0,)*5

class Cone:
    def __init__(self, rays, radius, level=0):
        self.radius = radius
        self.rays = rays
        self.level = level

    @cached_property
    def hull(self):
        # Floating point only proposes a normal. The support bound, ray
        # intersections and distance tests following it use exact integers.
        v = [sum(z) for z in zip(*self.rays)]
        norm = sqrt(dot(v,v))
        direction = [k/norm for k in v]
        h = center
        hc = [k/DEN for k in h]
        m = dot(hc,direction)
        radial = m+sqrt((self.radius/1000)**2 - dot(hc,hc) + m*m)
        n = [round(20_000*(radial*u-c)) for u,c in zip(direction,hc)]
        ds = [dot(n,w) for w in self.rays]
        if min(ds) <= 0:
            n = [4,-1,-1,-1,-1]
            ds = [dot(n,w) for w in self.rays]
        assert min(ds) > 0
        upper = isqrt(dot(n,n)*(DEN*self.radius)**2)//1000 + 1 + dot(n,center)
        assert upper > 0
        return [ORIGIN] + [tuple(x*upper*GRID//(den*DEN) for x in w)
                           for den,w in zip(ds,self.rays)]

    @cached_property
    def children(self):
        i,j = max(PAIRS, key=lambda pair: dist2(self.rays[pair[0]],self.rays[pair[1]]))
        rays = [tuple(2*x for x in w) for w in self.rays]
        mid = tuple(a+b for a,b in zip(self.rays[i],self.rays[j]))
        out=[]
        for k in (i,j):
            ws=rays.copy(); ws[k]=mid
            out.append(Cone(ws,self.radius,self.level+1))
        return out

def check():
    rays = [tuple(5*(j<i)-i for j in range(5)) for i in range(1,5)]
    high_root = Cone(rays, 1000)
    other_root = Cone(rays, 1014)
    stack = [(high_root, other_root)]
    leaves = discarded = maxlevel = largest = 0
    while stack:
        high, other = stack.pop()
        if max(dot(x,x) for x in high.hull) < (600_000-3)**2:
            discarded += 1
            continue
        distance = max(dist2(x, tuple(y[i] for i in perm))
                       for x in high.hull for y in other.hull)
        if distance < (986_000-5)**2:
            leaves += 1
            largest = max(largest, distance)
            maxlevel = max(maxlevel, high.level, other.level)
            continue
        assert min(high.level,other.level) < 70
        if high.level <= other.level:
            stack.extend((child,other) for child in high.children)
        else:
            stack.extend((high,child) for child in other.children)
    assert discarded and leaves and largest < (986_000-5)**2
    print(f'{leaves} distance leaves, {discarded} low-norm leaves, '
          f'maximum level {maxlevel}, maximum mesh square {largest}/{GRID**2}')


if __name__ == '__main__':
    check()
