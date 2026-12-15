"""Normal cones of the two minuscule E6 orbits, in Dynkin coordinates."""
from collections import deque
from itertools import product
from math import gcd
from functools import reduce

def orbit(seeds, reflections):
    seen=set(seeds)
    queue=deque(seen)
    while queue:
        x=queue.popleft()
        for i in reflections:
            y=tuple(x[j]-x[i]*C[j][i] for j in range(6))
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return seen

def prod_G(x,y):
    return sum(x[i]*y[j]*G[i][j] for i,j in product(range(6),repeat=2))

C=[[2*int(i==j) for j in range(6)] for i in range(6)]
for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
    C[i][j]=C[j][i]=-1
basis=[tuple(int(i==j) for i in range(6)) for j in range(6)]
# Three times the inverse Cartan matrix.
G=[[4,5,6,4,2,3],[5,10,12,8,4,6],[6,12,18,12,6,9],
   [4,8,12,10,5,6],[2,4,6,5,4,3],[3,6,9,6,3,6]]
assert all(sum(C[i][k]*G[k][j] for k in range(6))==3*(i==j)
           for i,j in product(range(6),repeat=2))
v=basis[0]
sites=orbit([v,tuple(-x for x in v)],range(6))
assert len(sites)==54
dominant=[x for x in sites if min(x)>=0]
assert set(dominant)=={v,basis[4]}
normal=[G[0][i]-G[4][i] for i in range(6)]
rays=[b for b,h in zip(basis,normal) if h>=0]
for i,j in product(range(6),repeat=2):
    if normal[i]<0<normal[j]:
        r=tuple(normal[j]*basis[i][k]-normal[i]*basis[j][k] for k in range(6))
        rays.append(tuple(t//reduce(gcd,r) for t in r))
rays=orbit(rays,range(1,6))
assert all(prod_G(x,v)>=max(prod_G(x,y) for y in sites) for x in rays)
least=min(prod_G(x,y) for x,y in product(rays,repeat=2))
assert least>=0
print('sites, representative generators, minimum scaled product:',len(sites),len(rays),least)
