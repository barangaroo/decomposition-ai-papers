"""Exact rational checks of Lemma 1(b) and of the branch coefficient (4.4) in the paper.

Part 1: the signed path sum (2.3) equals the matrix contraction (2.5) on rational data
(interior square roots replaced by rational stand-ins; this tests the algebra only),
and for p=2 both equal the explicit three-term formula.
Part 2: on the auxiliary branch, the linear coefficients 2c*delta_j and the leading
coefficient (2P_1)^p / prod(4 c delta_j) for 124 pairs (c, p).
(The nonvanishing of the quartic (5.1) is checked symbolically in check_identities.py.)
Sources of the formulas: arXiv:2405.05854v3, (5.7)-(5.8), (5.11)-(5.12);
arXiv:2501.01390v1, Section 2.1 (top harmonics for l <= 4).
Usage: python3 check_paths.py [--base | --mutate]
"""
import sys
from fractions import Fraction as Q
from itertools import product
if not __debug__:raise RuntimeError("active assertions required")
mutate='--mutate' in sys.argv
def leading(c):
    # P and A are the highest Fourier coefficients at each degree.
    return {1:(-2/c,-(c*c+c**-2)),
            2:(-(3+c**4)/(2*c**7),(-14*c**4+9*c**8-3)/(4*c**8)),
            3:(-(c**12+17*c**8+51*c**4+27)/(32*c**13),
                (-c**16-98*c**12+252*c**8-318*c**4-27)/(64*c**14)),
            4:((-c**20-39*c**16-366*c**12-850*c**8-657*c**4-135)/(64*c**19*(c**4+5)),
                (9*c**24+238*c**20-233*c**16-1676*c**12+743*c**8-3042*c**4-135)/(128*c**20*(c**4+5)))}
def path(p,c,x,W,L):
    # Direct sign sum normalized by sqrt(Omega0 Omegap)/4. A digit 0 skips that vertex.
    s=0
    for f in product((0,1,-1),repeat=p-1):
        prev=0
        prev_t=-x/W[0]
        v=1
        for j,sg in enumerate(f+(1,),1):
            if not sg:continue
            tj=sg*(x+j)/W[j]
            pl,al=L[j-prev]
            v*=al-pl*(prev_t+tj)
            if j<p:v*=sg*W[j]/(4*(j*c-W[0]-sg*W[j]))
            prev_t=tj
            prev=j
        s+=v
    return s
def merged(p,c,x,W,L):
    # Matrix propagation after summing both possible interior signs.
    vec=[(Q(1),-x/W[0])]
    for j in range(1,p+1):
        A=B=0
        for i,(r,s) in enumerate(vec):
            pl,al=L[j-i]
            A+=al*r-pl*s
            B-=pl*r
        n=x+j
        if j==p:return A+B*n/W[p]
        d=c*j-W[0]
        h=d*n*(-1 if mutate else 1)
        den=2*(d*d-W[j]**2)
        vec.append(((W[j]**2*A+h*B)/den,(h*A+n*n*B)/den))
def test(p,c):
    x=Q(p*p+1,7)
    W=[c/3]+[Q(4*j+7,3) for j in range(1,p)]+[p*c-c/3]
    L=leading(c)
    assert L[1]==(-Q(2,1)/c,-(c**4+1)/c**2)
    assert L[2][0]==-(c**4+3)/(2*c**7)
    for j in range(5,p+1):L[j]=(Q(3*j-2,7),Q(-j*j,13))
    y=path(p,c,x,W,L)
    assert y==merged(p,c,x,W,L)!=0
    if p==2:
        # Explicit b_0-b_minus+b_plus of the second source, no recurrence.
        t,r,s=(n/w for n,w in zip((x,x+1,x+2),W))
        (u,a),(v,b)=L[1],L[2]
        direct=(b+v*(t-s)
            -W[1]*(a+u*(r-s))*(a+u*(r+t))/(4*(c+W[1]-W[0]))
            +W[1]*(a-u*(r+s))*(a+u*(t-r))/(4*(c-W[1]-W[0])))
        assert direct==y
    return y
if '--base' in sys.argv:
    test(2,Q(1,2))
    print('p=2, both signs and the explicit formula agree')
    raise SystemExit
count=0
for c in [Q(1,2),Q(3,5),Q(1,997),Q(37,38)]:
    for p in range(2,9):
        test(p,c)
        count+=3**(p-1)
assert count==4*sum(3**j for j in range(1,8))
# Algebraic branch at a=infinity. Direct composition test of all leading coefficients.
# t=1/a, v=1/u. The coefficient l below is determined by the collision equation.
branches=0
for c in [Q(1,2),Q(12,37),Q(1,20),Q(89,90)]:
    q=(1+c*c)/(1-c*c)
    def T(j):return (q**j-1)/(q**j+1)
    for p in range(2,33):
        assert p*c*c>T(p)>0
        l=-p*c/(1-q**(-p))
        assert -2*p*c==2*l*(1-q**(-p))
        denom=1
        product_rule=1
        for j in range(1,p):
            first=-2*j*c-2*l*(1-q**(-j))
            delta=p*(1-q**(-j))/(1-q**(-p))-j
            assert first==2*c*delta>0
            denom*=4*c*delta
            product_rule*=2*(-2/c)/(2*first)
        assert product_rule*2*(-2/c)==(-4/c)**p/denom!=0
        branches+=1
assert branches==124
print(count,'distinct signed path cases and',branches,'branch coefficients passed')
