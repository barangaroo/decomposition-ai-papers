"""Certified mean dimension of a random interval, including degree 0.

Positive-coefficient differentiation, directed (integer) enclosure. Uses
rational inputs. No floating point operations.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as Q
from math import comb

DIMS=(64,256,448,456,472,512,1024)
N=8


def make_input(d,r):
    assert type(d) is int and d>=2 and d%2==0 and type(r) is int and r>0
    b=d//2
    z=[Q(1),Q(4**b*r,2*b*comb(d,b))]
    for i in range(d-1):
        z.append(z[i]*Q((r+i)*(r+i+1),(i+1)*(d-1-i)))
    assert len(z)==d+1 and all(x>0 for x in z)
    return z


def count(z,r,upper,scale):
    d=len(z)-1
    assert type(scale) is int and scale>1 and type(upper) is bool
    round_up=int(upper)
    c=[int(a*scale)+round_up for a in z]
    f=[scale]
    g=[0] # degree in the number of parts, not in ambient dimension
    for n in range(1,d+1):
        a=b=0
        for i in range(1,n+1):
            u=(r*n+d*i)*c[i]
            a+=u*f[n-i]
            b+=u*(f[n-i]+g[n-i])
        den=scale*r*n
        f.append(a//den+round_up)
        g.append(b//den+round_up)
    return f[-1],g[-1]


def limits(d,r=N,bits=235):
    z=make_input(d,r)
    scale=1<<bits
    a,b=count(z,r,False,scale)
    c,e=count(z,r,True,scale)
    assert 0<a<c and 0<b<e
    lo,hi=Q(b,c)-1,Q(e,a)-1
    assert 0<lo<hi<d-1 and hi-lo<Q(1,10**30)
    return lo,hi


def digits(pair,n=16):
    x,y=pair
    assert type(x) is Q and type(y) is Q and 0<x<y and type(n) is int and n>0
    unit=10**n
    assert int(x*unit)==int(y*unit)
    a,b=divmod(int(x*unit),unit)
    return f'{a}.'+str(b).zfill(n)


if __name__=='__main__':
    for d in DIMS:
        print(d,digits(limits(d)))
