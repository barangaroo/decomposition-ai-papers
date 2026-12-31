"""Second check of the constants of Theorem 2 (Section 4), written from the text without using certify49.py.
Integers and fractions only in every test; floats are used for printing and in the last two comparison lines."""
if not __debug__: raise SystemExit("Refusing -O. Assertions are required.")
import json
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path
B=220
def ru(x):                       # dyadic upper bound with B-bit mantissa
    x=F(x)
    if x==0: return x
    e=x.numerator.bit_length()-x.denominator.bit_length()-B
    if e>=0: return F(-(-x.numerator//(x.denominator<<e))<<e)
    return F(-(-(x.numerator<<-e)//x.denominator),1<<-e)
def rd(x): return -rdn(-x) if x<0 else rdn(x)
def rdn(x):
    x=F(x); return F((x.numerator<<B)//x.denominator,1<<B)
def sqrt_up(x):
    x=F(x); 
    if x==0: return x
    k=max(0,B+(x.denominator.bit_length()-x.numerator.bit_length())//2+2)
    n=-(-(x.numerator<<2*k)//x.denominator); r=isqrt(n); r+=r*r<n
    return F(r,1<<k)
def ln(x):                       # (lower, upper) for ln x, atanh series after halving
    x=F(x); k=0
    while x>F(3,2): x/=2;k+=1
    while x<F(3,4): x*=2;k-=1
    def at(z):
        s=F(0);p=z;z2=z*z
        for i in range(70): s+=p/(2*i+1); p=p*z2
        err=abs(p)/(1-z2); return 2*(s-err),2*(s+err)
    a=at((x-1)/(x+1)) if x!=1 else (F(0),F(0)); 
    l2=at(F(1,3)); lo=a[0]+(k*l2[0] if k>=0 else k*l2[1]); hi=a[1]+(k*l2[1] if k>=0 else k*l2[0])
    lo2=F((lo.numerator<<B)//lo.denominator,1<<B); hi2=F(-((-hi.numerator<<B)//hi.denominator),1<<B)
    return lo2,hi2
lam=5;th=5;u=F(26,100);c=F(2361,1000)
def g(l):
    n=l
    # binary search on monotone C(n,l)
    lo,hi=l,8*l+10
    while hi-lo>1:
        q=(lo+hi)//2
        if 2*comb(q,l)>=lam**l: hi=q
        else: lo=q
    return hi
assert g(2)==6 and g(5)==14
m=[0,4,13]
for j in range(3,12): m.append(g(m[-1]+1)-1)
l=[None,2]+[m[j-1]+1 for j in range(2,12)]
print("m",m); assert l[10]==6820
L0=6820
gp=[g(x) for x in range(1,400)]; assert all(a<=b for a,b in zip(gp,gp[1:]))
gap=ln(5)[0]-c*ln(c)[1]+(c-1)*ln(c-1)[0]
print("growth L0*gap",float(L0*gap),"need",float(ln(2)[1])); assert L0*gap>ln(2)[1]
b0=max(j-ln(l[j])[0]/ln(c)[1] for j in range(1,11)); print("b0",float(b0)); assert b0<F(194,1000)
for j in range(10,11): assert l[j+1]>=c*l[j]
def Y(i,cond3):                          # least multiple of 1/1000 satisfying (20); certify49.py uses another choice
    num=5*8*1000//i+1
    while not cond3(F(num,1000)): num+=1; assert num<1000
    return F(num,1000)
def I2(i):
    t=F(i,8)
    e=int(c*L0)                            # floor: q<1 so the bound only grows
    def cond3(y):
        q=(1+1/t)*y
        if not(F(lam)/t<y and q<1 and q**2361<y**2000): return False      # both bases below one, exactly
        return ru((F(lam)/(t*y))**L0)/(2*(1-F(lam)/t))+sqrt_up(th*ru(q**e/y**(2*L0)))<=1
    y=Y(i,cond3); assert cond3(y),("condition (20)",i)
    I=ru(y**L0)
    for j in range(9,1,-1):
        M,k=m[j],m[j-1]
        x=ru(F(comb(M,k+1)*8**(k+1),i**(k+1)))
        sh=F(1)
        S=1<<B; unit=x/S; X=S; tot=0; r=k+1     # fixed point, every term rounded up, no geometric tail
        while r<=M:
            tot+=X
            if X==1: tot+=M-r; break       # later terms are at most one unit (ratio<1)
            assert (M-r)*8<(r+1)*i
            X=-(-X*(M-r)*8//((r+1)*i)); r+=1
        T=tot*unit
        if M<400: K1=sum(F(comb(M,r)*8**r,i**r) for r in range(k+1))
        else: K1=ru(F(i+8,i)**M)
        I=ru((T+sqrt_up(T*T+4*K1*th*I))/2)
    return I
def expneg_up(b):
    s=t=F(1)
    for r in range(1,60): t=t*b/r; s+=t
    return 1/s
rows=json.loads(Path(__file__).resolve().with_name("rows.json").read_text())
assert [F(r[0]) for r in rows]==[F(i,8) for i in range(77,449)]
prev=F(1); f=[]; tight=9
for ts,n,bs in rows:
    t=F(ts);v=F(n,20000);b=F(bs);i=int(8*t); assert 0<v<=prev; prev=v; f.append((t,v))
    I=I2(i); e=1-expneg_up(b); x=b*I
    p=e-x/(v*u); w=min(F(1),th*(u-x/(v*e))); K=(1+1/t)**4-1
    assert p>0 and w>u
    lhs=p*(1-u/w); rhs=K*ln(1/v)[1]; assert lhs>=rhs,(ts,float(lhs),float(rhs)); tight=min(tight,lhs/rhs)
    if i in(77,100,200,448): print("t",ts,"v",float(v),"I2 <=",float(I),"ratio",float(lhs/rhs))
print("condition (19): all",len(rows),"rows; least lhs/rhs",float(tight))
# moments by survival sums:  E T=sum_k r^k sum_steps f*dt etc.  E T^2 = int 2 x P(T>x) dx
R=F(56); r=f[-1][1]; pts=[(F(0),F(1))]+f
a1=sum(v*(pts[k+1][0]-t) for k,(t,v) in enumerate(pts[:-1]))
a2=sum(v*(pts[k+1][0]**2-t**2) for k,(t,v) in enumerate(pts[:-1]))
mu=a1/(1-r); Q=a2/(1-r)+2*R*r/(1-r)**2*a1; V=Q-mu*mu
print("mean",float(mu),"var",float(V)); assert mu<F(12129,1000) and V<F(1801,100)
lc=ln(c)[0]/ln(2)[1]
vals=[5*mu/lc,25*V/lc,25*V*b0,5*mu*b0]; print("constants",[float(x) for x in vals])
for x,b in zip(vals,(49,F(3633,10),87,F(1172,100))): assert x<b
# comparison with (17): 8.6x>=3.24 and radicand smaller for x>=1
assert F(576,10)-49>=F(1172-848,100) and 64*F(775,100)>F(3633,10) and 64*F(57,10)>87
import math
x=1;print("h=2 new",49*x+math.sqrt(363.3*x+87)+11.72,"(17)",57.6*x+8*math.sqrt(7.75*x+5.7)+8.48,"(1)",60)
wins=[k for k in range(1,400) if all(49*z+math.sqrt(363.3*z+87)+11.72<60*k for z in(k,k+1-1e-9))]
print("below (1) on the whole dyadic range [2^k,2^(k+1)) from k =",next(k for k in wins if all(q in wins for q in range(k,400))))
print("ALL PASS")
