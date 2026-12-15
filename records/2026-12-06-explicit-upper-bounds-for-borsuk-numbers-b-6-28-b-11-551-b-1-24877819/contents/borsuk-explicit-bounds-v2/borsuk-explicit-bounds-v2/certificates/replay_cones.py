"""Independent rational replay by clipping products of simplices with halfspaces."""
from fractions import Fraction as F
from itertools import product
from math import gcd
from functools import reduce
from check_cones import CASES, SCALE

def clip(vertices, slack):
    """Including all crossing chords retains every vertex of the intersection."""
    plus,minus,zero=[],[],[]
    for v in vertices:
        t=slack(v)
        if t>0:
            plus.append((v,t))
        elif t<0:
            minus.append((v,t))
        else:
            zero.append(v)
    kept=set(zero+[v for v,t in plus])
    for x,a in plus:
        for y,b in minus:
            kept.add(tuple((a*j-b*i)/(a-b) for i,j in zip(x,y)))
    return kept

def integer_ray(z):
    den=reduce(lambda a,b:a*b//gcd(a,b),(x.denominator for x in z),1)
    return tuple(int(x*den) for x in z)

def positive_definite(A):
    # Complete squares using successive positive pivots.
    while A:
        p=A[0][0]
        assert p>0
        A=[[A[i][j]-A[i][0]*A[0][j]/p for j in range(1,len(A))]
           for i in range(1,len(A))]

def run(case):
    m,a,b,c,mu,E=case
    k=m-2
    limit=a/(c-b) if c else (k+1-a)/(b-1)
    vertices={(F(1),s,*([F(1)]*i+[F(0)]*(k-i)))
              for s,i in product((F(0),limit),range(k+1))}
    vertices=clip(vertices,lambda z:a-1+(b+1)*z[1]-sum(z[2:]))
    vertices=clip(vertices,lambda z:a-1+(b-1)*z[1]+2*z[-1]-sum(z[2:]))
    rays=[integer_ray(z) for z in vertices]
    for z in rays:
        linear=[sum(z[i]*E[i][j] for i in range(4)) for j in range(4)]
        for w in rays:
            raw=z[0]*w[0]+z[1]*w[1]-sum(x*y for x,y in zip(z[2:],w[2:]))
            assert SCALE*raw+sum(u*v for u,v in zip(linear,w))>=0
    for sign in (-1,1):
        positive_definite([[mu*SCALE*(i==j)+sign*E[i][j] for j in range(4)]
                           for i in range(4)])
    if c:
        k=m-1
        cap=(c-b)/a
        v={tuple([cap]*i+[F(0)]*(k-i)) for i in range(k+1)}
        v=clip(v,lambda p:c+1-sum(p))
        v=clip(v,lambda p:c-1+2*p[-1]-sum(p))
        assert max(sum(t*t for t in p) for p in v)<=1
    # Verify the negative-pair estimate by reducing both large coordinates to ell.
    k=m-2
    ell=max((k-1-b)/(a-1),(k-1)/(c-1) if c else (k-1-a)/(b-1))
    assert 2*ell-k<=mu*(ell**2+k+1) and 1<=ell<k
    n=11 if c else 14
    assert (n-1)*(1+mu*(n+1))**2<2*n
    print('clipped star generators (includes redundant points):',m,len(rays),'PASS')

if __name__=='__main__':
    for case in CASES:
        run(case)
