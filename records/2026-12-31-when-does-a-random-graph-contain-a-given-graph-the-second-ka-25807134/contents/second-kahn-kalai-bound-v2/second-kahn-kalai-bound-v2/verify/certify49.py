"""Rigorous check of the constants of Theorem 2 (Section 4 of the paper).
Upper bounds use Decimal with ROUND_CEILING; sqrt, ln, exp get an explicit margin. Laws are exact fractions."""
if not __debug__: raise SystemExit("Refusing -O. Assertions are required.")
import sys, json
from pathlib import Path
from decimal import Decimal as D, getcontext, ROUND_CEILING
from fractions import Fraction as F
from math import comb
C=getcontext(); C.prec=50; C.rounding=ROUND_CEILING; C.Emin=-10**9; C.Emax=10**9
UP=1+D(10)**-45
MUT=sys.argv[1] if len(sys.argv)>1 else ""
LAM=5; TH=F(5); U=F(26,100); CP=F(2361,1000); STEP=8; DEN=20000; T0,T1=F(77,8),F(56)
def up(x): x=F(x); return D(x.numerator)/D(x.denominator)      # rounded up
def lo(x): x=F(x); return -(D(-x.numerator)/D(x.denominator))  # rounded down
def frac(x): return F(x)                                       # exact value of a Decimal
def expneg_up(b): return (-lo(b)).exp()*UP
def ln_up(x): return up(x).ln()+D(10)**-40   # ln is correctly rounded; margin covers it and either sign
def g(l,n):  # least n with 2C(n,l)>=LAM^l, searched from a value known to be too small
    x=comb(n,l); R=LAM**l
    assert 2*x<R
    while 2*x<R: x=x*(n+1)//(n+1-l); n+=1
    return n
m=[0,4,13]
assert 13<=g(5,5)-1 and 4<=g(2,2)-1
while m[-1]<16000: m.append(g(m[-1]+1,m[-1]+1)-1)
J=len(m)-1; L0=m[J-1]+1
# growth: g(l)>=CP*l for l>=L0, from C(n,l)<=2^{nH(l/n)} increasing in n
gap=F(D(LAM).ln())-F(D(10)**-40)-CP*F(ln_up(CP))+(CP-1)*(F(lo(CP-1).ln())-F(D(10)**-40))
assert gap>0 and L0*gap>F(ln_up(2)), "growth"
def I2(t):
    """Upper bound for the expected deficit increase at index 2, for every number of levels."""
    c=float(CP); tt=float(t); y=F(round(((LAM/tt)*(1+1/tt)**(-c/(c-2)))**.5*10**6),10**6)
    assert F(LAM)/t<y<1 and (1+1/t)*y<1
    # Lemma 12 at L0 (both terms decrease with l)
    A=ln_up(F(LAM)/(t*y))
    q=(1+1/t)*y
    lnq=F(ln_up(q)); lny=F(ln_up(1/y))        # ln q <= lnq <0 ; ln(1/y)<=lny
    e2=CP/2*lnq+lny
    assert F(A)<0 and e2<0, ("deep",t)
    s=(up(F(A)*L0)).exp()*UP*up(1/(2*(1-F(LAM)/t)))+ up(TH).sqrt()*UP*(up(e2*L0)).exp()*UP
    assert s<=1, ("deep start",t,s)
    I=up(L0*F(ln_up(y))).exp()*UP     # y^{L0} rounded up
    ti=up(1/t)
    for j in range(J-1,1,-1):
        M,k=m[j],m[j-1]
        x=D(comb(M,k+1))*UP
        for _ in range(k+1): x=x*ti
        T=D(0); r=k+1
        while r<=M:
            T+=x; ratio=F(M-r,r+1)/t
            if r>k+60: T+=x*up(ratio/(1-ratio)); break
            x=x*up(ratio); r+=1
        if M<=300:
            K=D(1); x=D(1)
            for r in range(1,k+1): x=x*D(M-r+1)*ti/D(r); K+=x
        else: K=(D(M)*ln_up(1+1/t)).exp()*UP
        I=(T+(T*T+4*K*up(TH)*I).sqrt()*UP)/2
    return I
def ok(t,v,b,I):
    e=lo(1-frac(expneg_up(b))); e=F(e); x=b*F(I)
    p=e-x/(v*U); ws=min(F(1),TH*(U-x/(v*e)))
    K=(1+1/t)**m[1]-1
    return p>0 and ws>U and p*(1-U/ws)>=K*F(ln_up(1/v))
def table():
    rows=[];t=T0
    while t<=T1:
        I=I2(t); lo_,hi=1,DEN-1                       # v in units 1/DEN
        def good(n):
            return next((b for b in BET if ok(t,F(n,DEN),b,I)),None)
        if good(DEN-1):
            while hi-lo_>1:
                q=(hi+lo_)//2
                if good(q): hi=q
                else: lo_=q
            rows.append([str(t),hi,str(good(hi))])
        t+=F(1,STEP)
    return rows
BET=[F(i,16) for i in range(8,120)]
if MUT=="--make":
    json.dump(table(),open("rows.json","w")); raise SystemExit
rows=json.load(open(Path(__file__).with_name("rows.json")))
if MUT=="--mutate": rows[40][1]-=60
f={}
for t,n,b in rows:
    t=F(t); assert ok(t,F(n,DEN),F(b),I2(t)),("row",t); f[t]=F(n,DEN)
ts=sorted(f); assert all(f[a]>=f[b] for a,b in zip(ts,ts[1:])) and all((t*STEP).denominator==1 for t in ts)
R=ts[-1]; r=f[R]; prev=F(1); e1=e2=F(0)
for t in ts: d=prev-f[t]; prev=f[t]; e1+=d*t; e2+=d*t*t
mu=(e1+r*R)/(1-r); Q=(e2+r*(R*R+2*R*mu))/(1-r); V=Q-mu*mu
log2c_lo=(F(D(CP.numerator).ln())-F(D(CP.denominator).ln())-F(D(10)**-40))/F(ln_up(2))
kappa=LAM*mu/log2c_lo
# s <= log_CP(h)+b0
b0=max(j-F(D(max(2,m[j-1]+1)).ln()-D(10)**-40)/(F(ln_up(CP))) for j in range(1,J+1))
print("sizes",m,"L0",L0); print("rows",len(rows),"first",rows[0],"last",rows[-1])
print("mean %.5f variance %.4f kappa %.5f b0 %.4f"%(mu,V,kappa,b0))
assert kappa<49, float(kappa)
assert L0==6820 and J==10 and ts==[F(i,8) for i in range(77,449)]
assert mu<F(12129,1000) and V<F(1801,100) and b0<F(194,1000)
A=LAM*mu*b0; s2=F(LAM)**2*V
print("p_c <= q(49 log2 h + sqrt(%.3f log2 h + %.3f) + %.3f)"%(s2/log2c_lo,s2*b0,A))
assert s2/log2c_lo<F(3633,10) and s2*b0<87 and A<F(1172,100)
# 51.4(1+x) >= 49x + sqrt(363.3x+87) + 11.72 for all real x
qa,qb,qc=F(24,10)**2,2*F(24,10)*F(3968,100)-F(3633,10),F(3968,100)**2-87
assert F(514,10)-49==F(24,10) and F(514,10)-F(1172,100)==F(3968,100) and qa>0 and qb*qb<4*qa*qc
print("coefficient 51.4 for 1+log2 h: discriminant",float(qb*qb-4*qa*qc))
print("CERTIFIED: p_c <= q(49 log2 h + sqrt(363.3 log2 h + 87) + 11.72)")
