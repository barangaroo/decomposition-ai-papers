"""Exact rational evaluation of the single-embedding spectral height cutoff."""
if not __debug__:
    raise SystemExit("Assertions required")
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from pathlib import Path

ROOT=Path(__file__).resolve().parent
Z=[Q(t,100) for t in (100,170,485,613,882,968)]
BANDS=tuple(zip(Z,Z[1:],(1,2,1,2,1)))
R=sum(k*(1/u-1/v) for u,v,k in BANDS)
TH=Q(32504,100000)
A=Q(1812,100000)
HEIGHT=Q(1,12)+A
PHI=Q(13646,100000)
ERROR=Q(51,10000)
WEIGHTS=(Q(1787,10000),Q(1891,10000),Q(216,1000))
MINBITS=48

@cache
def small(t):
    assert 1<=t<=2
    y=(t-1)/(t+1)
    approx=2*sum(y**j/j for j in range(1,32,2))
    err=2*y**33/(33*(1-y*y))
    return approx,approx+err

@cache
def logs(t):
    t=Q(t)
    assert t>0
    if t<1:
        a,b=logs(1/t)
        return -b,-a
    n=0
    while t>2:t/=2;n+=1
    return tuple(a+n*b for a,b in zip(small(t),small(Q(2))))

def log(t,upper=False):
    return logs(t)[int(upper)]

def F(t,upper=False):
    if t==0:return Q(0)
    return t*log(t,upper)

def gamma():
    # H_n - log(n) - 1/(2n) < gamma, arctan Machin lower bound.
    n=200
    lo=sum(Q(1,i) for i in range(1,n+1))-log(n,True)-Q(1,2*n)
    pi=16*sum((-1)**j*Q(1, (2*j+1)*5**(2*j+1)) for j in range(6))-Q(4,239)
    assert pi>Q(314159,100000)
    z=lo+log(Q(628318,100000))
    assert z>Q(241508,100000)
    return Q(241508,100000)

def fees():
    assert Z[-1]<10 and Z[0]==1 and R>0
    subs=sorted((1/v,1/u,k) for u,v,k in BANDS)
    g=gamma()
    C=sum(k*k*(F(b,True)-F(a)-F(b-a)-(b-a)*g) for a,b,k in subs)/2
    for (a,b,k),(c,d,j) in combinations(subs,2):
        C-=k*j*(F(d-a)-F(c-a,True)-F(d-b,True)+F(c-b))/2
    D=sum(k*j*(F(b+d,True)-F(a+d)-F(b+c)+F(a+c,True))
          for a,b,k in subs for c,d,j in subs)/4
    # Only ratios 2,4,8,3,9 because 5 and 7 have residue degree 2.
    assert all(all((x*x-3)%p for x in range(p)) for p in (5,7))
    contacts=sum(log(p,True)/2*sum(k*j*max(0,min(b,d/q)-max(a,c/q))
                   for a,b,k in subs for c,d,j in subs)
                 for p,q in ((2,2),(2,4),(2,8),(3,3),(3,9)))
    diff=log(12,True)/8*sum(k*k*(b-a) for a,b,k in subs)
    phi=((C+D+contacts)/2+diff)/R
    th=sum((k-1)*(b-a) for a,b,k in subs)/R
    assert 0<th<=TH and phi<=PHI
    return phi,th

def local(r,t):
    value=-t*log(2,True)
    for a,b,k in BANDS:
        def I(u):
            x=t*u
            return min(x,2-x,r) if k==2 else min(x,2-x)/2
        bends=(1,) if k==1 else (r,2-r)
        cuts=sorted({a,b}|{c/t for c in bends if a*t<c<b*t})
        for u,v in zip(cuts,cuts[1:]):
            m=(I(v)-I(u))/(v-u)
            value+=m*log(v/u,m<0)+(I(u)-m*u)*(1/u-1/v)
    return value/R

def local_checks():
    t2,t3,tmax=WEIGHTS
    g2,g3,gmax=[local(r,t) for r,t in zip((Q(1,2),Q(2,3),Q(1)),WEIGHTS)]
    assert g2>HEIGHT and g3>HEIGHT+A and gmax>g3
    assert 2*HEIGHT-gmax<Q(1,10)
    assert 3*(HEIGHT+A)-2*gmax<Q(1,10)
    assert max(2*HEIGHT-g2,3*(HEIGHT+A)-2*g3)<TH/2
    assert HEIGHT<TH/2
    # Check stability at the left endpoint and by slopes.
    H=19*log(2)
    assert max(WEIGHTS)*(H/12+log(2,True)*Q(7,12)+ERROR)<min(WEIGHTS)*(H-log(18,True))/2
    assert max(WEIGHTS)/12<min(WEIGHTS)/2
    # x>=2^19, x+sqrt(x^2-1)>1.99x, tail .5 exp(-4h)<.0051.
    assert Q(199,100)*2**19>(1/(2*ERROR))**3
    assert 2**38-1>(Q(99,100)*2**19)**2
    assert (23*2**19)**2<=2**MINBITS
    return g2,g3,gmax

def table():
    data=[]
    # l is 1 when g=1, 2 when g is even, 3 when g=9.
    for l,G in ((1,1),(2,4),(3,9)):
        for D in range(1,23//G+1):
            d=D
            cost=PHI+ERROR
            for p in (2,3,5,7,11,13,17,19,23):
                m=0
                while d%p==0:d//=p;m+=1
                if m:
                    loss=TH*max(0,1+Q(p==3,2)-Q(m-int(p==2),6))
                elif p==2:loss=Q(1,12)+(TH if l==2 else Q(1,10))
                elif p==3:loss=TH if l==3 else TH/2
                else:loss=0
                cost+=loss*log(p,True)
            assert d==1
            h=max(MINBITS,int(cost/(A*log(2)))+1)
            assert cost<A*log(2)*h
            data.append((l,D,h))
    assert len(data)==30 and max(h for l,d,h in data)<=104
    return data

def formatted():
    fees()
    local_checks()
    return ''.join('%i %i %i\n'%r for r in table())

if __name__=='__main__':
    import sys
    f=ROOT/'bits.txt'
    s=formatted()
    if sys.argv[1:]==['--make']:f.write_text(s)
    assert s==f.read_text()
    print('Lower rates',*[round(float(x),8) for x in local_checks()])
    print('Upper phi, theta',*[round(float(x),8) for x in fees()])
    print('Cutoff rows',len(table()),'maximum bits',max(h for l,d,h in table()))
