"""Compare actual minimal concise decomposition lengths with ranks on F2^2⊗3."""
from collections import Counter, deque
from itertools import product, combinations
from functools import reduce
from operator import xor

def rank(vectors):
    piv={}
    for x in vectors:
        while x and x.bit_length() in piv:x^=piv[x.bit_length()]
        if x:piv[x.bit_length()]=x
    return len(piv)

def tensor(a,b,c):
    return sum(((a>>i)&(b>>j)&(c>>k)&1)<<(4*i+2*j+k) for i,j,k in product(range(2),repeat=3))
def dimensions(t):
    ans=[]
    for m in range(3):
        slices=[0]*4
        for i,j,k in product(range(2),repeat=3):
            u=(i,j,k)
            if t>>(4*i+2*j+k)&1:slices[2*u[(m+1)%3]+u[(m+2)%3]]|=1<<u[m]
        ans.append(rank(slices))
    return ans

def run():
    triples=list(product((1,2,3),repeat=3));terms=[tensor(*t) for t in triples]
    distance={0:0};q=deque([0])
    while q:
        x=q.popleft()
        for y in terms:
            z=x^y
            if z not in distance:distance[z]=distance[x]+1;q.append(z)
    assert len(distance)==256
    actual={}
    for n in range(1,5):
        for ix in combinations(range(27),n):
            products=[terms[i] for i in ix]
            if rank(products)!=n or any(rank(triples[i][m] for i in ix)<2 for m in range(3)):continue
            t=reduce(xor,products)
            actual.setdefault(t,n)
    assert set(actual)==set(distance)-{0}
    counts=Counter()
    for x,n in actual.items():
        e=6-sum(dimensions(x));r=distance[x];assert n==r+e
        counts[r,e,n]+=1
    print(sorted(counts.items()))
if __name__=='__main__':run()
