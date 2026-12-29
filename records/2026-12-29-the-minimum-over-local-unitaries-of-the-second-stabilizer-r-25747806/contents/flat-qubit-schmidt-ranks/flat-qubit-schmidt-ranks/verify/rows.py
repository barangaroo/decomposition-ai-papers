"""Exact Gaussian-integer Pauli tests of the revised (9) and (9a)."""
from fractions import Fraction as Q
from itertools import product
import sys

if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def walsh(a):
    h=1
    while h<len(a):
        for i in range(0,len(a),2*h):
            for j in range(i,i+h):
                a[j],a[j+h]=a[j]+a[j+h],a[j]-a[j+h]
        h*=2
    return a


def square_traces(re,im):
    # Real monomial representatives of the Paulis, omitting irrelevant phases.
    d=len(re)
    for h in range(d):
        x=walsh([re[j][j^h] for j in range(d)])
        y=walsh([im[j][j^h] for j in range(d)])
        yield from (u*u+v*v for u,v in zip(x,y))


def projection(d,r,turns):
    re=[[int(i==j) for j in range(r)] for i in range(d)]
    im=[[0]*r for _ in range(d)]
    K=1
    for u,v,imag in turns:
        for i in range(d):
            if i not in (u,v):
                re[i]=[5*t for t in re[i]]
                im[i]=[5*t for t in im[i]]
        for j in range(r):
            x,y,z,w=re[u][j],im[u][j],re[v][j],im[v][j]
            if imag:
                vals=(3*x-4*w,3*y+4*z,3*z-4*y,3*w+4*x)
            else:
                vals=(3*x+4*z,3*y+4*w,3*z-4*x,3*w-4*y)
            re[u][j],im[u][j],re[v][j],im[v][j]=vals
        K*=25
    def gram(i,j,w):
        return sum(b*c-a*h if w else a*c+b*h
                   for a,b,c,h in zip(re[i],im[i],re[j],im[j]))
    X,Y=([[gram(i,j,w) for j in range(d)] for i in range(d)] for w in (0,1))
    assert sum(X[i][i] for i in range(d))==r*K
    return X,Y,K


def test(d,r,a,turns,mutate=False):
    X,Y,K=projection(d,r,turns)
    labels=list(product(range(d),repeat=2))
    z=list(square_traces(X,Y))
    assert sum(z)==d*r*K*K
    G=Q(sum(c*c for c in z),d*K**4)
    gamma=G/r**3
    def sign(x):
        return (-1)**x.bit_count()
    b=[]
    row_sum=0
    for h,t in labels:
        # Direct matrix multiplication E X^h Z^t E, with integer components.
        U=[[0]*d for _ in range(d)]
        V=[[0]*d for _ in range(d)]
        for l in range(d):
            u=l^h
            s=sign(t&l)
            for i in range(d):
                x,y=s*X[i][u],s*Y[i][u]
                if x or y:
                    for j in range(d):
                        U[i][j]+=x*X[l][j]-y*Y[l][j]
                        V[i][j]+=x*Y[l][j]+y*X[l][j]
        b2=sum(s*s for A in (U,V) for u in A for s in u)
        b.append(Q(b2,K**4))
        assert b[-1]==Q(sum(sign((l&t)^(h&k))*z[l*d+k] for l,k in labels),d*K**2)
        row=Q(sum(c*c for c in square_traces(U,V)),d*K**8)
        assert row**3<=b[-1]**6*G
        row_sum+=row
    Phi=row_sum/d
    D=d//a
    assert sum((v/a)**2 for v in b)/(D*a*a)==G/a**3
    assert (row_sum/a**3)/(D*a*a)==Phi/a**4
    p=Phi/r**4
    q=Q(r,d)
    assert p**3<=gamma**4
    assert Q(1,d*r)*gamma==G/(d*r**4)
    six=sum(v**3 for v in b)/(d**2*q*r**3)
    assert p<=six
    three=sum(z[i]*z[j]*z[i^j] for i in range(d*d) for j in range(d*d))
    assert six==q*q*three/(K*r)**6
    if (d,r)==(16,9) and not turns:
        assert (Phi,G)==(4209,561)
        assert p>q*gamma and (p-q*gamma)**3>gamma*(gamma-q)**3
        if mutate:
            assert G/(d*r**4)==q*gamma, "incorrect identity row scaling"
    print("d,R,rotations",d,r,len(turns),"Phi",Phi,"Gamma",G)


if __name__=="__main__":
    test(16,9,8,[], "--mutate" in sys.argv)
    if "--base" not in sys.argv:
        test(16,5,4,[(0,15,1),(2,10,0),(10,3,1),(15,11,0)])
        test(16,11,8,[(0,15,0),(2,12,1),(10,14,1)])
        test(32,7,4,[(0,31,1),(1,22,0),(22,4,1)])
