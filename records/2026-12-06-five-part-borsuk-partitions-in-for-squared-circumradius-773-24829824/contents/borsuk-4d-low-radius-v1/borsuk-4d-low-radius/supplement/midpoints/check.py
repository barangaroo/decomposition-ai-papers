"""Enclose the cones by simplices using rational support planes of ten balls."""
from functools import cached_property
from itertools import combinations
from math import isqrt, sqrt
from sys import argv

assert argv[1:] in ([], ["--enlarged"])
ENLARGED = bool(argv[1:])
R_NUM, R_DEN = (127, 125) if ENLARGED else (1, 1)
TARGET = 100_000 if ENLARGED else 97_500
GRID = 100_000
# All ten ball centers have this common denominator.
DEN = 10 * 6971
ROW = (6639, 146, -1492, 1496, 182)
PAIRS = list(combinations(range(4), 2))

def dot(a, b):
    return sum(x*y for x,y in zip(a,b))

def dist2(a, b):
    return sum((x-y)**2 for x,y in zip(a,b))

rotation = [ROW[-i:] + ROW[:-i] for i in range(5)]
assert sum(ROW) == 6971
assert all(dot(a,b) == (i == j)*6971**2
           for i,a in enumerate(rotation) for j,b in enumerate(rotation))
centers = [tuple(2*6971-5*(a+b) for a,b in zip(rotation[i], rotation[j]))
           for i,j in combinations(range(5),2)]
assert all(sum(h) == 0 and 10*dot(h,h) == 3*DEN**2 for h in centers)
ORIGIN = (0,)*5

class Cone:
    def __init__(self, rays, level=0):
        self.rays = rays
        self.level = level

    @cached_property
    def hull(self):
        # Floating point only proposes a normal. The support bound, ray
        # intersections and distance tests following it use exact integers.
        v = [sum(z) for z in zip(*self.rays)]
        norm = sqrt(dot(v,v))
        direction = [k/norm for k in v]
        h = min(centers, key=lambda c:dot(c,v))
        hc = [k/DEN for k in h]
        m = dot(hc,direction)
        radial = m+sqrt(.7+m*m)
        n = [round(20_000*(radial*u-c)) for u,c in zip(direction,hc)]
        ds = [dot(n,w) for w in self.rays]
        if min(ds) <= 0:
            n = [-4,1,1,1,1]
            ds = [dot(n,w) for w in self.rays]
        assert min(ds) > 0
        upper = (isqrt(dot(n,n) * (DEN*R_NUM)**2)//R_DEN) + 1 + min(dot(n,c) for c in centers)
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
            out.append(Cone(ws,self.level+1))
        return out

def check():
    rays = [tuple(5*(i==j)-1 for j in range(5)) for i in range(1,5)]
    root = Cone(rays)
    stack=[(root,root)]; leaves=0; largest=0; maxlevel=0
    while stack:
        a,b=stack.pop()
        diameter=max(dist2(x,y) for x in a.hull for y in b.hull)
        if diameter < (TARGET-5)**2:
            leaves+=1; largest=max(largest,diameter); maxlevel=max(maxlevel,a.level,b.level)
        elif a is b:
            left,right=a.children
            stack.extend([(left,left),(left,right),(right,right)])
        else:
            if a.level>b.level: a,b=b,a
            assert a.level < 32, (a.rays,b.rays,diameter)
            stack.extend((c,b) for c in a.children)
    assert leaves>0 and largest<(TARGET-5)**2
    print(f'{leaves} leaf pairs, max level {maxlevel}, largest rounded squared distance {largest}/{GRID**2}')

if __name__ == '__main__':
    check()
