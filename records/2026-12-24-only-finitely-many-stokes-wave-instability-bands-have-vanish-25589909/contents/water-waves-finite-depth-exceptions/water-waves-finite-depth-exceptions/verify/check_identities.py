"""Exact symbolic identities used in Sections 4-6 of the paper (SymPy).

Checks: the values of the quartic (5.1) at Y=-1 and Y=-1/q^p; the discriminant of the
collision quadratic (4.1) and its simple-pole residue at U=1; the slope of the auxiliary
branch and the linear coefficient 2c*delta_j; the saturated collision identity and its
solution (6.3) for both signs; the determinant of (1, C_i, 1/C_i); controls showing that
dropping the reciprocal term or the p^2 scale breaks the argument.
It does not test the transcendence input, irreducibility or the identity theorem by sampling.
Usage: python3 check_identities.py [--base | --mutate]
"""
import sys
import sympy as sy
if not __debug__:
    raise RuntimeError("requires assertions")
p,C,Y,X,J,a,m,n,c,u,v,z,s=sy.symbols('p C Y X J a m n c u v z s')
def eq(a,b):
    h=sy.cancel(a-b)
    assert h==0,h
def collision(X,M,N):
    return (p*p*C-X*M-(X+p)*N)**2-4*X*(X+p)*M*N
G=sy.cancel(collision(X,(Y-1)/(Y+1),(J*Y-1)/(J*Y+1))*(Y+1)**2*(J*Y+1)**2)
eq(G.subs(Y,-1),4*X**2*(J-1)**2)
eq(G.subs(Y,-1/J),4*(X+p)**2*(1-1/J)**2)
assert sy.degree(G,Y)==4
F=(p*c-a)**2-(a*a/m+p)*n
eq(sy.discriminant(F,a)/4,p*n/m*(p*c*c+m-n))
# The simple-pole residue at Y=1, including its dependence on p and q.
T=(Y-1)/(Y+1)
Tp=(J*Y-1)/(J*Y+1)
res=sy.cancel((Y-1)*sy.discriminant(F,a).subs({m:T,n:Tp})/4).subs(Y,1)
eq(res,2*p*(J-1)/(J+1)*(p*c*c-(J-1)/(J+1)))
# Auxiliary branch independent expansion. Substitute V=l*z first.
l=sy.symbols('l')
def t(Q):
    return (1-l*z*Q)/(1+l*z*Q)
Fx=(1-p*c*z)**2-(1/t(1)+p*z*z)*t(v)
ll=sy.solve(Fx.diff(z).subs(z,0),l)
assert len(ll)==1
eq(ll[0],-p*c/(1-v))
j=sy.symbols('j')
D=(c*j*z-1)**2-(1/t(1)+j*z*z)*t(u)
eq(D.diff(z).subs(z,0).subs(l,ll[0]),2*c*(p*(1-u)/(1-v)-j))
if '--base' in sys.argv:
    print('endpoint polynomial, residue, discriminant and Laurent slope agree')
    raise SystemExit
for sign in (1,-1):
    rhs=(p*p*C-sign*p)**2-4*sign*p*p*C*X
    eq(collision(X,sign,sign),rhs)
    tail=0 if '--mutate' in sys.argv else sign/(4*C)
    sol=sign*p*p*C/4-p/2+tail
    eq(collision(sol,sign,sign),0)
    # Linearization error has no constant term in either sign and
    # has degree at most 2 when X and p^2 both have degree 1.
    H=sy.Poly(sy.expand(collision(X,sign+m,sign+n)-rhs),m,n)
    assert all(i+j>0 and i+j<=2 for ((i,j),v0) in H.terms())
    for term in H.coeffs():
        assert all(2*i+j<=4 for (i,j),c0 in sy.Poly(term,X,p).terms())
c1,c2,c3=sy.symbols('c1 c2 c3')
test=sy.Matrix([[1,k,1/k] for k in [c1,c2,c3]])
eq(test.det(),(c2-c1)*(c3-c1)*(c3-c2)/(c1*c2*c3))
# Dropping the tail cannot distinguish a rank-2 space from this limit.
assert sy.Matrix([[1,k,p*p*k/4-p/2] for k in [c1,c2,c3]]).det().expand()==0
# Loss of the p^2 scale makes same-sign saturation invalid.
for k in range(1,50):
    J=2**(2*k)
    Y=sy.Rational(1,2**k)
    assert (Y-1)/(Y+1)<0<(J*Y-1)/(J*Y+1)
# If the fixed-degree hypothesis is discarded, arbitrarily large
# denominators really are possible, by Eisenstein on z^r - 2.
for r in range(5,36):
    assert sy.Poly(z**r-2,z).is_irreducible
# Check the positive free branch for C=1/3.
for k in range(4,100):
    t=sy.Rational(k-3,2)
    assert (t*t/3 + k)==(k+3)**2*sy.Rational(1,12)
    eq(collision(t*t/3,1,1).subs({C:sy.Rational(1,3),p:k}),0)
print('exact symbolic identities passed (both signs, branch, reciprocal term, controls)')
