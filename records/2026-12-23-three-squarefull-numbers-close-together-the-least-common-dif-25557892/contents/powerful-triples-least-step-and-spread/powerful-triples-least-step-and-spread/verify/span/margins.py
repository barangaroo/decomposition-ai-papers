"""Choose and validate the profiles for the six diameter-five cases."""
if not __debug__:
    raise SystemExit('Assertions required')
import sys
from pathlib import Path
from fractions import Fraction as Q
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'input'))
import bounds as w
c=w.base
Z0=[
 # family, exponent, height cap, knots scaled by 1000, weights scaled by 100000
 (0,0,121,(1698,4318,7711,9945,10936),(16849,17974,20000)),
 (0,2,123,(1772,4658,7325,9820,10908),(16694,17651,20000)),
 (0,3,135,(1919,5109,6741,9506,10834),(16567,17530,20000)),
 (1,3,121,(1734,4937,6215,9000,9974),(17583,18598,21500)),
]
def install(ends):
    c.Z=[Q(1)]+[Q(u,1000) for u in ends]
    assert c.Z[-1]<11
    c.BANDS=tuple(zip(c.Z,c.Z[1:],(1,2,1,2,1)))
    c.R=sum(k*(1/u-1/v) for u,v,k in c.BANDS)

def fee():
    # The ratio still lies below 11. Only 2,3,4,8,9 can contribute.
    from itertools import combinations
    F=c.F
    subs=sorted((1/v,1/u,k) for u,v,k in c.BANDS)
    g=c.gamma()
    C=sum(k*k*(F(b,True)-F(a)-F(b-a)-(b-a)*g) for a,b,k in subs)/2
    for (a,b,k),(d,e,j) in combinations(subs,2):
        C-=k*j*(F(e-a)-F(d-a,True)-F(e-b,True)+F(d-b))/2
    D=sum(k*j*(F(b+e,True)-F(a+e)-F(b+d)+F(a+d,True))
          for a,b,k in subs for d,e,j in subs)/4
    contacts=sum(c.log(p,True)/2*sum(k*j*max(0,min(b,e/q)-max(a,d/q))
                   for a,b,k in subs for d,e,j in subs)
                 for p,q in ((2,2),(2,4),(2,8),(3,3),(3,9)))
    diff=c.log(12,True)/8*sum(k*k*(b-a) for a,b,k in subs)
    return ((C+D+contacts)/2+diff)/c.R, sum((k-1)*(b-a) for a,b,k in subs)/c.R
def calculation(C):
    model,q,bits,ends,weights=C
    install(ends)
    t2,t3,tm=[Q(s,100000) for s in weights]
    phi,theta=fee()
    ln=c.log
    g2=c.local(Q(1,2),t2)
    g3=c.local(Q(2,3),t3)
    gmax=c.local(Q(1),tm)
    A=min(g2-Q(1,12),(3*g3-Q(1,4))/(3+q))-Q(1,10000000)
    B=Q(1,12)+A
    assert A>0
    assert max(g2,g3,gmax)<Q(14,100)
    z=2*Q(max(weights),min(weights))*Q(14,100)
    assert z<1 and z*ln(2,True)/2<phi
    assert Q(0)<phi and Q(0)<theta<Q(1,2)
    assert g2>B and g3>B+q*A/3
    p2=2*w.loss(2,Q(3,2))
    p3=2*w.loss(3,1)
    p5=Q(5,6)*theta
    if model:
        # For the one even active center.
        l2=max(2*B+2*w.loss(2,Q(1,2)),3*B+q*A,4*B-2*gmax,5*B+q*A-3*gmax)
        l3=max(2*B-g2,3*B+q*A-2*g3)
        assert gmax>B and g3>B
        p2=max(p2,l2)
        p3=w.loss(3,Q(1,2))+max(l3,w.loss(3,Q(1,2)))
        p5=theta
    total=2*phi+Q(3,1000)+ln(4,True)/12+p2*ln(2,True)+p3*ln(3,True)+p5*ln(5,True)
    assert total<bits*ln(2)*A
    return total/(ln(2)*A), phi,theta,A,p2,p3,p5,g2,g3,gmax
def cases(file=ROOT/'classes.txt'):
    rows=[tuple(map(int,line.split())) for line in file.read_text().splitlines()]
    expected=[(s,r) for s in range(1,5) for r in range(4)
              if all((r+i)%4!=2 for i in (0,s,5))]
    assert [(s,r) for s,r,*_ in rows]==expected
    for s,r,i,a,b,d,fam in rows:
        assert sorted((i,i+a,i+b))==[0,s,5] and d in (a,b) and d>0
        assert fam==int(s in (1,4))
        assert (fam==0)==(3 in (abs(a),b))
        assert (r+i)%2==1 or (a,b,r,s)==(4,5,0,4)
        if fam==0:
            assert d in (2,3)
            assert (r+i)%4==(3 if d==2 else 1)
        else:assert (d,(r+i)%4) in [(4,1),(5,3),(5,0),(4,3)]
        if b-a==5:
            for N in range(25):
                if not all((N+u)%5 or (N+u)%25==0 for u in (0,a,b)):continue
                assert (2*N+a+b)%5 and (a+b)%5
                assert (a*b)%5 in (1,4) and (N+a)*(N+b)%5 in (1,4)
    assert (2**58-5)*4>5*20*2**53
    assert Q(1,2**53)<(Q(3,1000)-Q(5,12*2**58))**6
    assert 2*58<min(row[2] for row in Z0)
    return rows
if __name__=='__main__':
    assert len(cases())==6
    for cfg in Z0:print(cfg[:3],*[round(float(x),6) for x in calculation(cfg)])
    print('All four bounds and six positions checked')
