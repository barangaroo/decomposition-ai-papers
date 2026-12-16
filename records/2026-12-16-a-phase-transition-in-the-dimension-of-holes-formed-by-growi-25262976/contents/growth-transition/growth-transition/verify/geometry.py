"""Two exact computations of critical intensities for the constant-speed ball model.

One uses deterministic coefficient extraction from the bar formula.
The other expands the geometric determinant moments before simplification.
Arithmetic is in Q[sqrt(2),sqrt(pi),1/sqrt(pi)]. No package imports.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial as fac, prod


class Ring:
    def __init__(self,value):
        if isinstance(value,dict):
            self.terms={k:Q(c) for k,c in value.items() if c}
        elif isinstance(value,Ring):
            self.terms=value.terms
        else:
            assert type(value) in (Q,int)
            self.terms={(0,0):Q(value)} if value else {}

    def __repr__(self):
        return ' + '.join(f'{n}'+(f'*pi^({r}/2)' if r else '')+
                          ('*sqrt(2)' if s else '')
                          for (r,s),n in sorted(self.terms.items())) or '0'

    def __eq__(self,v):
        return self.terms==Ring(v).terms

    def __add__(self,v):
        out=self.terms.copy()
        for term,b in Ring(v).terms.items():
            out[term]=out.get(term,0)+b
        return Ring(out)

    __radd__=__add__

    def __mul__(self,v):
        out={}
        for (i,j),a in self.terms.items():
            for (r,s),b in Ring(v).terms.items():
                key=(i+r,(j+s)%2)
                out[key]=out.get(key,0)+a*b*(2 if j+s==2 else 1)
        return Ring(out)

    __rmul__=__mul__

    def __pow__(self,m):
        assert type(m) is int
        if m==0: return Ring(1)
        if m==1: return self
        if len(self.terms)==1:
            ((r,s),a),=self.terms.items()
            return Ring({(m*r,(m*s)%2):a**m*Q(2)**(m*s//2)})
        assert m>0
        x=self**(m//2)
        return x*x*(self if m%2 else 1)

    def __truediv__(self,other):
        return self*Ring(other)**(-1)

    def __rtruediv__(self,other):
        return other*self**(-1)


pi2=Ring({(1,0):1})
two2=Ring({(0,1):1})


@lru_cache(None)
def g(r):
    """Gamma(r/2), r a positive integer."""
    assert type(r) is int and r>=1
    if r==1: return pi2
    if r==2: return Ring(1)
    return Q(r-2,2)*g(r-2)


def multiply(A,B,cut):
    C=[Ring(0) for _ in range(cut+1)]
    for i,x in enumerate(A[:cut+1]):
        if x.terms:
            for j,y in enumerate(B[:cut-i+1]):
                if y.terms: C[i+j]=C[i+j]+x*y
    return C


def surface(r):
    return 2*pi2**r/g(r)


def validate(d,N,m):
    assert type(d) is int and d>=1 and type(N) in (int,Q) and N>0
    assert len(m)==d+1 and m[0]==1
    assert all(type(x) in (int,Q) and x>0 for x in m)
    assert all(m[i]*m[i]<=m[i-1]*m[i+1] for i in range(1,d))


def rising(a,i):
    return prod(a+t for t in range(i))


def counts(d,N,m):
    """Bar rates relative to degree zero, using the static formula."""
    validate(d,N,m)
    c=[Ring(1),pi2*g(d)*N*m[d-1]/(2*g(d+1)*m[d])]
    for i in range(d-1):
        fac1=Q((N+i)*(N+i+1),(i+1)*(d-i-1))
        c.append(c[i]*fac1*Q(m[d-i-2],m[d-i]))
    c[0]=Ring(0)
    w=Q(1)
    A=c
    B=[]
    for k in range(1,d+1):
        B.append(A[d]*w/c[d])
        A=multiply(A,c,d)
        w*=Q(k+1+Q(d,N),k+1)
    return B+[Ring(0)]


def direct(d,N,m,j):
    """Mean unnormalized critical intensity divided by Gamma(1+d/N).

    In the dynamic integral distinguish one vertex for the velocity factor
    in the Jacobian, and expand the remaining power of the simplex volume.
    """
    validate(d,N,m)
    assert type(j) is int and 0<=j<=d
    k=j+1
    D=d+1-j
    kappa=pi2**d/g(d+2)
    if j==0:
        return rising(N+1,d)/(kappa*fac(d)*m[d])
    grass=prod(surface(d-j+i)/surface(i) for i in range(1,j+1))
    rows=prod(g(D+i)/g(i) for i in range(2,j+1))
    radial=[Q(fac(i)*rising(N,d-i),fac(d)*m[d])/kappa for i in range(d)]
    def factor(i,distinguished):
        power=i+int(distinguished)
        r=d-1-i
        angular=g(power+1)*g(j)/(pi2*g(j+D-power))
        return angular*radial[r]*m[r+int(distinguished)]
    f=[factor(i,True) for i in range(D)]
    other=[factor(i,False) for i in range(D)]
    for _ in range(j):
        f=[sum(comb(u,r)*f[u-r]*other[r] for r in range(u+1)) for u in range(D)]
    time=rising(1+Q(d,N),j)/N if type(N) is Q else Q(rising(1+Q(d,N),j),N)
    return grass*surface(j)**k*rows*f[-1]*time/(2**j*fac(j))


def compare(d,N,m,candidate=None):
    B=counts(d,N,m) if candidate is None else candidate
    C=[direct(d,N,m,j) for j in range(d+1)]
    assert len(B)==d+1 and B[0]==1 and B[d]==0
    for j in range(1,d+1):
        assert C[j]/C[0]==B[j]+B[j-1],(d,N,j,m,C[j]/C[0],B[j]+B[j-1])
    return B


if __name__=='__main__':
    n=0
    for d in range(1,13):
        for p in [1,Q(7,3),8]:
            for speeds in [(1,),(1,2),(1,3,8)]:
                moments=[Q(sum(v**r for v in speeds),len(speeds)) for r in range(d+1)]
                B=compare(d,p,moments)
                n+=d
                if d==3 and p==1:print('speeds',speeds,'nontrivial relative counts',B[1:-1])
    assert n==702
    print('direct geometry agrees on',n,'positive-index rates')
