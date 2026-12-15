"""A second, separately written symbolic check of the gamma product comparison.

It uses two successive step ratios and only the gamma recurrence. Requires SymPy.
"""
from collections import Counter
from fractions import Fraction
from math import factorial, gcd
from sympy import Symbol, expand

s = Symbol("s", integer=True)

def h(x):
    return x//6 + int(x%6 != 1)

def step(case,r):
    # n=4s+r, r from 5..8 (N>=6).
    n = 4*s+r
    a,b,q,d,e,eta = {5:(0,2,3,1,1,0),6:(1,3,5,2,2,0),7:(5,2,0,1,3,1),8:(3,0,0,-1,5,1),9:(2,1,0,0,2,1)}[case]
    L = 3*n+d
    p = (3*r+d)%2
    N = (L-3*p-6*eta)/2
    N0 = int(N.subs(s,0))
    R = n-e
    u = (r-e)%4
    m = s + (r-e)//4 + 1
    c = (R+4-p)/2
    B = (N+6-3*c)/2
    assert int(B) == B and 0 <= B < 3
    power = 4*b+12*n+18+L+17+2*N-24*m-4*p-8*B-8*c-10*eta
    # Entries are (Gamma argument, power).
    args = []
    affine = []
    def f(v,k):
        args.append((v+1,k))
    def l(v,k):
        affine.append((v,k))
    for j in range(4):
        f(n+j,1)
        f(4*(n+j)+a+q,1)
        f(n+j+q,-1)
        f(4*(n+j)+a,-1)
    for j in range(1,4):
        f(2*N+p+4*j+4*eta,-1)
    if (N0+3*eta)%2 == 0:
        f(N+6+3*eta+p,2*eta-1)
        f(N+3*eta+p,1-2*eta)
    if N0%3 == 0:
        f(2*N/3+p+2*eta+4,-1)
        f(2*N/3+p+2*eta,1)
    if N0%3 == 1:
        f(2*(N-1)/3+p+2*eta+4,1)
        f(2*(N-1)/3+p+2*eta,-1)
    f(L+12,1)
    f(N+6,1)
    f(L,1)
    f(2*N+6*p+12*eta,1)
    f(2*L,-1)
    f(N+3*p+6*eta,-1)
    l(N+5,-1)
    l(2*N+6*p+12*eta+3,1)
    for j in range(12):
        l(2*L+2*j+1, h(N0+j-6)-h(N0))
    f(R+4,1)
    f(2*L+24-R-4,1)
    f(2*L+24,-1)
    for j in range(6):
        f(2*L-u+4+4*j,1)
        f(2*L-R+4*j,-1)
    return power,args,affine

def target(case,r):
    n = 4*s+r
    power = 0
    args = []
    affine = []
    for i in [n+j+1 for j in range(4)]:
        if case == 5:
            args += [(6*i,1), ((i+3)/4,1), (5*i-1,-1), ((5*i+3)/4,-1)]
            affine += [(2*i-1,1),(4*i-3,1),(4*i-1,1),(i,-1),(i+1,-1),(i+2,-1),(3*i-1,-1)]
        elif case == 6:
            power += 3
            args += [(6*i+2,1), ((i+2)/4,1), (5*i+2,-1), ((5*i+6)/4,-1)]
            affine += [(2*i-1,1),(2*i+1,2),(4*i-1,1),(4*i+1,1),(i+1,-1),(i+2,-1),(i+3,-1),(i+4,-1)]
        elif case == 7:
            i += 1
            power -= 3
            args += [(6*i-5,1),(i/4,1),(5*i-4,-1),(5*i/4,-1)]
            affine += [(3*i-2,1)]
        elif case == 8:
            args += [(6*i-1,1),((i+3)/4,1),(5*i,-1),((5*i-1)/4,-1)]
        else:
            power -= 1
            args += [(6*i-1,1),((i+2)/4,1),(5*i-1,-1),((5*i-2)/4,-1)]
            affine += [(2*i-1,-1)]
    return expand(power+0*s),args,affine

def compare(form,target):
    two,args,linear = form
    ref_two,ref_args,ref_linear = target
    power = expand(two-ref_two)
    constant = Fraction(2)**int(power.subs(s,s+1)-power)
    factors=Counter()
    def insert(f,p):
        nonlocal constant
        if p == 0:
            return
        f = expand(f)
        a = Fraction(f.coeff(s))
        b = Fraction(f.subs(s,0))
        if a == 0:
            constant *= b**p
            return
        constant *= a**p
        factors[b/a] += p
    for group,sign in ((args,1),(ref_args,-1)):
        for gamma,p in group:
            gamma = expand(gamma)
            slope = int(gamma.coeff(s))
            assert gamma.coeff(s) == slope and slope >= 0
            for j in range(slope):
                insert(gamma+j,sign*p)
    for group,sign in ((linear,1),(ref_linear,-1)):
        for f,p in group:
            insert(f.subs(s,s+1),sign*p)
            insert(f,-sign*p)
    return constant, {k:v for k,v in factors.items() if v}

if __name__ == "__main__":
    for case in (5,6,7,8,9):
        for r in range(9,13):
            constant, residual = compare(step(case,r),target(case,r))
            assert constant == 1 and not residual,(case,r,constant,residual)
            print(f"{case}, n={r} mod 4: second quotient 1")
