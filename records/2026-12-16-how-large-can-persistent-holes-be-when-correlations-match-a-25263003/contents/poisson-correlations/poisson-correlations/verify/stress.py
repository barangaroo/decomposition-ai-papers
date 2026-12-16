"""Independent finite calculations, boundary cases and rejected changes."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial
from pathlib import Path
import subprocess
import sys
import check


def generating(k):
    # Coefficients of a polynomial in (z_i-1). Cancel the exceptional atom's
    # Taylor terms through total degree k against the exponential series.
    eps = Q(1,10**14)
    marks = (31,25,19)
    means = (Q(1,3),Q(1,4),Q(1,6))
    out = {marks: eps}
    for d in range(k+1):
        for i in range(d+1):
            for j in range(d-i+1):
                p = (i,j,d-i-j)
                exp, atom = Q(1), eps
                for r, rate, n in zip(p,means,marks):
                    exp *= rate**r / factorial(r)
                    atom *= comb(n,r)
                for a in product(*(range(x+1) for x in p)):
                    term = (exp-atom)*(-1)**(d-sum(a))
                    for x,y in zip(p,a):
                        term *= comb(x,y)
                    out[a] = out.get(a,0)+term
    return out


def disk4(points):
    # Four times minimum enclosing squared radius without the side formula.
    def square(x,y):
        return Q(sum((a-b)**2 for a,b in zip(x,y)))
    cand=[]
    for x,y in combinations(points,2):
        centre=tuple(Q(a+b,2) for a,b in zip(x,y))
        if all(4*square(z,centre)<=square(x,y) for z in points):
            cand.append(square(x,y))
    if cand:
        return min(cand)
    (x,y),(u,v),(w,z)=points
    a,b,c,d=u-x,v-y,w-x,z-y
    det=2*(a*d-b*c)
    assert det
    r=a*a+b*b
    t=c*c+d*d
    return 4*(Q(r*d-b*t,det)**2+Q(a*t-r*c,det)**2)


def cohomology(points):
    # Reverse-order coboundary reduction over F3. No calls to check.py.
    # Order ties in the opposite direction to the forward reduction.
    n=len(points)
    d2={(i,j):Q((points[i][0]-points[j][0])**2+
                (points[i][1]-points[j][1])**2)
        for i,j in combinations(range(n),2)}
    edges=sorted(d2,key=lambda e:(d2[e],-e[0],-e[1]),reverse=True)
    tri={}
    for i,j,k in combinations(range(n),3):
        tri[i,j,k]=(disk4([points[i],points[j],points[k]]),
                    max(d2[i,j],d2[i,k],d2[j,k]))
    out=[]
    for f in [0,1]:
        order=sorted(tri,key=lambda t:(tri[t][f],t))
        cols={e:{} for e in edges}
        for h,(i,j,k) in enumerate(order):
            cols[i,j][h]=1
            cols[j,k][h]=1
            cols[i,k][h]=2
        basis={}
        best=Q()
        for e in edges:
            v=cols[e].copy()
            while v:
                pivot=min(v)
                if pivot not in basis:
                    basis[pivot]={r:t*v[pivot]%3 for r,t in v.items()}
                    death=tri[order[pivot]][f]
                    assert death>=d2[e]
                    if death>d2[e]:
                        best=max(best,death/d2[e])
                    break
                a=v[pivot]
                for r,t in basis[pivot].items():
                    v[r]=(v.get(r,0)-t*a)%3
                    if v[r]==0:
                        del v[r]
        assert len(basis)==(n-1)*(n-2)//2
        out.append(best)
    return tuple(out)


def reject(fn,*args):
    try:
        fn(*args)
    except (AssertionError,ValueError):
        return 1
    raise AssertionError('Mutation was accepted')


def main():
    for k in [2,3,4]:
        assert generating(k)==check.finite_law(k)
    for p in [check.circle(n) for n in (1,2,3,4,6)]+[check.slab()]:
        assert cohomology(p[::-1])==check.planar_ratios(p)
    check.verify_geometry([(0,0),(1,0),(2,0)],(0,0))
    check.verify_geometry([(0,0),(2,0),(1,2)],(Q(5,4),0))
    square=check.circle(1)
    check.verify_geometry([(5*x+3,5*y-7) for x,y in square],(2,2))
    law=generating(3)
    law[(1,1,0)]+=Q(1,10**20)
    law[(0,0,0)]-=Q(1,10**20)
    rejected=reject(check.verify_law,3,law)
    broken=generating(4)
    del broken[(0,1,0)]
    rejected+=reject(check.verify_law,4,broken)
    rejected+=reject(check.verify_geometry,check.slab(),(16,16))
    rejected+=reject(check.verify_geometry,square,(2,1))
    rejected+=reject(check.verify_geometry,square+square[:1],(2,2))
    for file in ('check.py','stress.py'):
        r=subprocess.run([sys.executable,'-O',str(Path(__file__).with_name(file))],
                         text=True,capture_output=True)
        assert r.returncode and 'Verification requires assertions' in r.stderr
    assert rejected==5
    print("Independent checks agree. Five mutations and optimized execution rejected.")


if __name__=='__main__':
    main()
