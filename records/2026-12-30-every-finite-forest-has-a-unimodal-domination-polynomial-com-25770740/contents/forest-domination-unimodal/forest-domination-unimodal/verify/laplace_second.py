"""Construct fresh majorants for every target using only the proposed rays."""
import json
import sys
from fractions import Fraction as F
from pathlib import Path

import numpy as np
from scipy.optimize import nnls

if not __debug__:
    raise RuntimeError("assertions required")

ONE = 10**12
TAB = (
    ((1,3),(1,2),(33,40)), ((1,2),(7,10),(4,5)), ((7,10),(22,25),(39,50)),
    ((22,25),(6,5),(153,200)), ((6,5),(9,5),(19,25)),
    ((9,5),(23,10),(39,50)), ((23,10),(3,1),(4,5))
)


def cat(v,w):
    x = [0]*8
    for i in range(3):
        for j in range(3):
            z = 2 if i == 2 or j == 2 else min(i,j)
            x[z] += v[i]*w[j]
    for i,j,k in [(3,6,3),(4,3,3),(4,4,4),(5,7,5),(6,5,5),(6,6,6),(7,7,7)]:
        x[k] += v[i]*w[j]
    return x


def place(v, x, c, support):
    b,d,e,B,D,E,P,R = v
    if support:
        y = x*(1+x)
        a = y*(b+d+e)
        f = x*(b+d)
        A = y*R/(3*c*c)
        F0 = x*P/(c*c)
        assert A+F0 < a+f
        return [a,f,0,A,F0,0,A+F0,A+F0]
    z = [x*(b+d+e),b,d,x*R/c,B/c,D/c]
    V = (x*(B+D+E)+(1-2*x)*B/3)/c
    return z+[V,V+(1-2*x)*D/(3*c)]


def encode(v, t):
    b,d,e,B,D,E,P,R = v
    return (b+t*(d+e), b+d+t*e, b+d+e, -B,-D,-E,-P,-R)


def check_block(row, x, y, h):
    t = x/(1+x)
    s = y/(1+y)
    assert t > 0 and s < 1
    # Compare successive leaf multiplicities. Both endpoints are worst cases.
    for a in (s,t):
        assert 3*h*(1+a-a*a) >= 2-a
        assert h*(1+a-a*a) >= a*(2-a)
    tab = row["rays"]
    rays = [encode(v, t) for v in tab]
    R = np.array(rays, dtype=float)/10**7
    D = np.c_[R.T,np.eye(8)]
    total = 0

    def check(z):
        nonlocal total
        w = encode(z,t)
        assert w[2] > 0
        b = np.array(w, dtype=float)/float(w[2])
        a, err = nnls(D,b-1.e-8, maxiter=500)
        assert err < 1.e-9
        # The fresh combination is checked without floating point.
        coeff = [(round(p*ONE),u) for p,u in zip(a,rays) if p > 0]
        for i in range(8):
            assert sum(k*u[i] for k,u in coeff)*w[2] < 10**7*ONE*w[i]
        total += 1

    for x0 in (x,y):
        check(place([0,1,0,0,1,0,1,1],x0,h,True))
        for v in tab:
            check(place(v,x0,h,False))
            check(place(v,x0,h,True))
    for v in tab:
        for w in tab:
            check(cat(v,w))
    return total


def main():
    last = F(1,3)
    n = 0
    blocks = json.loads(Path(__file__).with_name("laplace.json").read_text())
    if "--mutate" in sys.argv:
        blocks[0]["rays"][0][6] *= 10
    for row in blocks:
        a,b,h = map(lambda t: F(*t),row["range"])
        assert a == last and any(F(*x)<=a<b<=F(*y) and h==F(*z) for x,y,z in TAB)
        n += check_block(row,a,b,h)
        last = b
    assert last == 3 and n == 13742
    print("PASS", n, "independently reconstructed bounds")


if __name__ == "__main__":
    main()
