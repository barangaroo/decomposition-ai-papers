"""Exact sparse active-set certificate. Run with Python 3 (standard library)."""
from fractions import Fraction as Q
from itertools import combinations, product

# dimension, leaf weight, hub weight, hub pole weight (0 = absent), mu,
# symmetric correction on (A, s, first and second ordered tail amplitudes).
CASES = [
    (10, Q(21,10), Q(49,25), Q(11,4), Q(401,10000),
     [[4473353,20364669,32966269,5774954],
      [20364669,-29099969,15325452,-8408535],
      [32966269,15325452,-12017942,-1047203],
      [5774954,-8408535,-1047203,37422054]]),
    (9, Q(254,125), Q(254,125), 0, Q(31,1000),
     [[13579471,23871085,-2000437,-2992173],
      [23871085,-12919524,10760179,6543650],
      [-2000437,10760179,23778738,-894298],
      [-2992173,6543650,-894298,28725623]])
]
SCALE = 10**9

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def det(rows):
    if not rows:
        return 1
    if len(rows)==1:
        return rows[0][0]
    return sum((-1)**j * a * det([r[:j]+r[j+1:] for r in rows[1:]])
               for j,a in enumerate(rows[0]) if a)

def sparse_vertices(dim,rows):
    # Intersect the nonnegative orthant with the listed halfspaces.
    vertices=set()
    for size in range(min(dim,len(rows))+1):
        for support in combinations(range(dim),size):
            for active in combinations(rows,size):
                mat=[[r[i] for i in support] for r,h in active]
                d=det(mat)
                if not d:
                    continue
                x=[Q(0)]*dim
                for j,i in enumerate(support):
                    alt=[r.copy() for r in mat]
                    for row,(_,h) in zip(alt,active):
                        row[j]=h
                    x[i]=Q(det(alt),d)
                if min(x)>=0 and all(dot(r,x)<=h for r,h in rows):
                    vertices.add(tuple(x))
    return sorted(vertices)

def vertices(m,a,b,c,pole=False):
    # Differences of a decreasing tail. The last difference is its smallest entry.
    k=m-1 if pole else m-2
    weights=list(range(1,k+1))
    reduced=weights[:-1]+[k-2]
    if pole:
        rows=[([a]*k,c-b),(reduced,c-1),(weights,c+1)]
        return [tuple(sum(v[i:]) for i in range(k)) for v in sparse_vertices(k,rows)]
    limit=a/(c-b) if c else (k-(a-1))/(b-1)
    rows=[([1]+[0]*k,limit),([0]+[1]*k,1),
          ([1-b]+reduced,a-1),([-1-b]+weights,a-1)]
    return [(Q(1),v[0],*(sum(v[i:]) for i in range(1,k+1)))
            for v in sparse_vertices(k+1,rows)]

def verify(case):
    m,a,b,c,mu,M=case
    assert all(M[i][j]==M[j][i] for i,j in product(range(4),repeat=2))
    for sign in (-1,1):
        mat=[[int(i==j)*mu*SCALE+sign*M[i][j] for j in range(4)] for i in range(4)]
        assert all(det([r[:i] for r in mat[:i]])>0 for i in range(1,5))
    star=vertices(m,a,b,c)
    def margin(z,w):
        corr=sum(z[i]*dot(M[i],w[:4]) for i in range(4))/SCALE
        return dot(z[:2],w[:2])-dot(z[2:],w[2:])+corr
    smallest=min(margin(z,w) for z in star for w in star)
    assert smallest>=0
    if c:
        pole=vertices(m,a,b,c,True)
        largest=max(dot(z,z) for z in pole)
        assert largest<=1
        print('pole vertices, max squared tail:',len(pole),largest)
    k=m-2
    leaf=(k-1-b)/(a-1)
    hub=Q(k-1,c-1) if c else (k-1-a)/(b-1)
    assert a>=2 and (c>=2 if c else b>=2)
    ell=max(leaf,hub)
    half=max(0,(2*ell-k)/(ell**2+k+1))
    assert 1<=ell<k and half<=mu
    n=11 if c else 14
    assert (1+(n+1)*mu)**2 < Q(2*n,n-1)
    print('m, star vertices, exact minimum, half-cube bound, certified mu:',
          m,len(star),smallest,half,mu)

if __name__=='__main__':
    for case in CASES:
        verify(case)
