"""Exact cyclotomic evaluation of the leading coefficient product."""
if not __debug__:
    raise SystemExit('Assertions required')
from sympy import QQ, Poly, symbols
z=symbols('z')
mod=Poly(z**4+z**3+z**2+z+1,z,domain=QQ)
def red(x):return Poly(x,z,domain=QQ).rem(mod).as_expr()
def sq(x):return red(x*x.subs(z,z**4))
def main():
    u,v=z**4-z,z**3-z**2
    for k in range(1,5):
        f=red((3*u+v)*(1-z**k)/5-u)
        g=red((3*v-u)*(1-z**((-2*k)%5))/5-v)
        a,b=sq(f),sq(g)
        assert red(a*b)==1 and red(a+b)==(3 if k in (1,4) else 2)
    for s in range(5):
        for i in range(s,25,5):
            for j in range((2*s)%5,25,5):
                assert (3*i+j)%5==0 and (3*j-i)%5==0
    print('distinct ratios 4, exact squared products 1, squared sums 3 2 2 3')
    print('identity check: 3i+j and 3j-i vanish mod 5 whenever j = 2i mod 5 (125 exponent pairs)')
if __name__=='__main__':main()
