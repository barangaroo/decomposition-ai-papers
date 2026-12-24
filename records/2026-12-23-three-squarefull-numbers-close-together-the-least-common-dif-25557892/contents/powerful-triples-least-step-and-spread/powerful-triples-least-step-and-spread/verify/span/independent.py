"""Independent cutoff calculation. Integer/rational lower log table and jumps at reciprocal endpoints."""
if not __debug__:
    raise SystemExit('Assertions required')
from fractions import Fraction as F
from functools import cache
import itertools
from pathlib import Path
@cache
def lg(x):
    x=F(x)
    assert x>0
    if x<1: return -lg(1/x)
    if x>2:return lg(2)+lg(x/2)
    # -ln(1-t) at t<=1/2. Error < 2^(-88) on this interval.
    a=1-1/x
    b=F(0)
    for i in range(90,0,-1):b=a*(b+F(1,i))
    # Keep rational size small. Error < 2e-22 for each such call before power-of-two reduction.
    return F(int(b*10**22),10**22)
def T(x):
    assert x==0 or F(1,10**6)<=x<=10**6
    return x*lg(x) if x else 0
def order(x):
    return sum(a for y,a in zip(P,J) if y<x)
from math import gcd,prod
from sympy import factorint
ROOT=Path(__file__).resolve().parent
# For any chosen double slot the sum is concave in the actual defect e.
# Only e=0 (all zero) and e=delta are needed.
def penalty(p,d):
    frequencies=P
    mass=frequencies[-1]-frequencies[0]+frequencies[2]-frequencies[1]+frequencies[4]-frequencies[3]
    cuts={F(1,p),F(1)}
    for y in frequencies:
        while y<1:
            if y>F(1,p):cuts.add(y)
            y*=p
    fee=F(0)
    c=sorted(cuts)
    for a,b in zip(c,c[1:]):
        weights=[]
        t=(a+b)/2
        k=F(1)
        while t>=frequencies[0]:
            w=sum(1 for v in frequencies if t>v)
            weights.append((k,1+(w%2==0)))
            t/=p;k/=p
        best=0
        with_two=False
        for h,j in weights:
            if j==1:continue
            # Use weighted lower coordinate valuation at each other frequency.
            candidate=h*d
            for w,r in weights:
                if h==w:continue
                v=min(w/2,h/2,h*d)
                candidate-=v
                if r==2:candidate+=max(0,w*d-v)
            if not with_two or candidate<best:best=candidate
            with_two=True
        fee+=max(0,best)*(b-a)
    return fee/mass

J=[1,1,-1,1,-1,-1]
def audit(row):
    global P
    family,q,h,ends,weights=row
    P=[F(1000,t) for t in reversed((1000,*ends))]
    R=-sum(a*x for x,a in zip(P,J))
    L=1-P[0]
    K=3*R-2*L
    C=sum(-a*(2*order(x)+a)*T(x) for x,a in zip(P,J))
    C+=sum(a*b*T(y-x) for (x,a),(y,b) in itertools.combinations(zip(P,J),2))
    # Gamma>2.41507 suffices.
    C=(C-F(241507,100000)*K)/2
    D=sum(a*b*T(y+x) for x,a in zip(P,J) for y,b in zip(P,J))/4
    contacts=F(0)
    for ratio,p in ((2,2),(3,3),(4,2),(8,2),(9,3)):
        points=sorted(set(P+[u/ratio for u in P]))
        for a,b in zip(points,points[1:]):
            x=(a+b)/2
            contacts+=(b-a)*order(x)*order(ratio*x)*lg(p)/2
    E=(C+D+contacts+K*lg(12)/4)/(2*R)
    # Integrate directly in reciprocal frequency. Use the minimizer halfway between each change.
    rates=[]
    for w0,d in zip(weights,(F(1,2),F(2,3),F(1))):
        w=F(w0,100000)
        bends=sorted(set(P+[w/d,w,w/(2-d)]))
        result=-w*lg(2)
        for a,b in zip(bends,bends[1:]):
            t=(a+b)/2
            k=order(t)
            if k==0:continue
            choices=[(0,w),(F(2),-w)]
            if k==2:choices.append((d,F(0)))
            A,B=min(choices,key=lambda pair:pair[0]+pair[1]/t)
            result+=(A*(b-a)+B*lg(b/a))*k/2
        rates.append(result/R-F(1,10**12))
    # lg approximates each log here within 1e-19. All log arguments lie
    # between 1e-6 and 1e6, with under 1000 terms of size factor below 50.
    # 1e-12 absorbs these errors. Use a slightly smaller margin than V4.
    from margins import calculation,w
    total,phi,th,alpha,*costs=calculation(row)
    assert F(R-L,R)==th and E+F(1,10**12)>phi
    assert all(a<b<a+F(1,10**10) for a,b in zip(rates,costs[3:]))
    assert all(penalty(p,d)==w.loss(p,d) for p in [2,3] for d in (F(1,2),F(1),F(3,2)))
    t=min(rates[0]-F(1,12),(3*rates[1]-F(1,4))/(3+q))-F(1,10**6)
    assert 0<t<alpha
    C2=2*penalty(2,F(3,2))
    C3=2*penalty(3,F(1))
    C5=th*F(5,6)
    if family:
        C3=2*penalty(3,F(1,2))
        C5=th
    for m in range(2,41):
        target=(m+(m%2)*q)*t+F(m,12)
        assert rates[m>=3]*m>target
        if family:
            C3=max(C3,target-rates[m>=3]*(m-1)+penalty(3,F(1,2)))
            active=-(penalty(2,F(1,2))*2) if m==2 else F(0) if m==3 else rates[2]*(m-2)
            C2=max(C2,target-active)
    assert min(rates)>t+F(1,12)
    assert all(a<=b for a,b in zip((C2,C3,C5),costs))
    upper=2*E+F(3,1000)+lg(4)/12+C2*lg(2)+C3*lg(3)+C5*lg(5)+F(1,10**10)
    assert upper<h*t*lg(2)
    return total

def audit_all():
    from margins import Z0
    limits=[12063,12267,13450,12027]
    assert [v[:3] for v in Z0]==[(0,0,121),(0,2,123),(0,3,135),(1,3,121)]
    assert all(audit(row)*100<h for row,h in zip(Z0,limits))
    print('Jump integrals, reciprocal slot penalties and four caps agree')

@cache
def factor(n):
    v=factorint(n)
    assert n>0 and prod(p**a for p,a in v.items())==n
    return v
def finite():
    records=set()
    for line in (ROOT/'alternate.hits').read_text().splitlines():
        d,k,n=map(int,line.split())
        assert (d,n) not in records and 2<=d<=5
        assert n>d and gcd(n,d)==1
        z=factor(n)
        assert k==prod(p for p,e in z.items() if e%2)
        assert 1 not in z.values()
        assert all(a>=2 or (p==2 and d%2) for p,a in factor(n+d).items())
        records.add((d,n))
    admissible=set()
    for s in range(1,5):
        for r in range(4):
            if any((u+r)%4==2 for u in (0,s,5)):continue
            shift=s if s in (2,3) or (s,r)==(1,0) else 0
            d=5-shift if shift else (4 if r==3 and s==4 else 5)
            for g,n in records|{(d,m) for m in range(1,d+1)}:
                if g!=d or n<=shift or (n-shift)%4!=r:continue
                admissible.add((n-shift,n-shift+s,n-shift+5))
    survivors=sorted(tup for tup in admissible if all(1 not in factor(z).values() for z in tup))
    assert (len(records),len(admissible))==(75,60)
    assert survivors==[(4,8,9)]
    print('Independent factorization of',len(records),'labels and',len(admissible),'eligible triples. Survivors',survivors)
if __name__=='__main__':
    audit_all()
    finite()
