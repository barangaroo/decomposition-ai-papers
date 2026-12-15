"""Enumerate the vertices of the five-dimensional lifted polytope exactly."""
from fractions import Fraction as F
from itertools import combinations

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def solve(eqs):
    rows=[list(row) for row in eqs]
    for i in range(5):
        pivot=next((j for j in range(i,5) if rows[j][i]),None)
        if pivot is None:
            return None
        rows[i],rows[pivot]=rows[pivot],rows[i]
        a=rows[i][i]; rows[i]=[v/a for v in rows[i]]
        for j in range(5):
            if j!=i and rows[j][i]:
                a=rows[j][i]; rows[j]=[v-a*w for v,w in zip(rows[j],rows[i])]
    return [row[5] for row in rows]

def check():
    b=F(12649,20000); t=F(23,50000); delta=F(2,125)
    assert F(4,5)*b*b < F(8,25)
    simplex=[[F(i==j)-F(1,5) for j in range(5)] for i in range(5)]
    W=((0,-3,1,1,1),(-3,0,1,1,1),(3,3,0,-3,-3),(3,3,-3,0,-3),(3,3,-3,-3,0))
    hole=[-F(3,10)]*2+[F(1,5)]*3
    rows=[]
    def add(normal,qcoef,rhs):
        rows.append(tuple([n-normal[4] for n in normal[:4]]+[F(qcoef),F(rhs)]))
    for i,p in enumerate(simplex):
        h=[b*x for x in p]; c=[x/4+t*w for x,w in zip(p,W[i])]
        add([-2*x for x in h],1,1-dot(h,h))
        add([2*x for x in c],-1,dot(c,c)-F(1,4))
    add([2*x for x in hole],-1,dot(hole,hole)-delta**2)
    add([0]*5,-1,0);add([0]*5,1,F(321,1000))
    vertices=set()
    for indices in combinations(range(len(rows)),5):
        z=solve([rows[i] for i in indices]);
        if z is None or any(dot(row[:5],z)>row[-1] for row in rows):continue
        x=z[:4]+[-sum(z[:4])];diff=dot(x,x)-z[4]
        assert diff < -F(1,100000), (x,z[4],diff)
        vertices.add(tuple(z))
    assert vertices
    print(f'{len(vertices)} distinct feasible vertices, squared norm minus lifted radius < -1/100000')

if __name__=='__main__':check()
