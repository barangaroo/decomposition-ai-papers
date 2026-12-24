"""Rational bounds using all frequencies constrained by one selected double slot."""
if not __debug__:
    raise SystemExit('Assertions required')
from fractions import Fraction as Q
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'input'))
import cutoff as base

def frequencies(p):
    cuts={Q(1),Q(p)}
    for end in base.Z:
        while end>=p:end/=p
        cuts.add(end)
    bounds=sorted(cuts)
    for u,v in zip(bounds,bounds[1:]):
        z=(u+v)/2
        slots=[]
        while z<base.Z[-1]:
            slots.append(next(k for a,b,k in base.BANDS if a<z<b))
            z*=p
        yield u,v,tuple(slots)

def value(p,orders,i,e):
    total=-e/p**i
    for j,k in enumerate(orders):
        if i==j:continue
        q=Q(p)**(j-i)
        x=min(Q(1,2),q/2,q*e)
        total+=(x+(min(0,x-e) if k==2 else 0))/p**j
    return total

def loss(p,delta):
    assert p in (2,3) and delta>=0
    bound=Q(0)
    for u,v,orders in frequencies(p):
        ids=[j for j,k in enumerate(orders) if k==2]
        if not ids:continue
        trials={Q(0),Q(delta)}
        # For q>=1 transitions are 1/(2q) and 1/2, for q<1 only 1/2.
        for j in range(len(orders)):
            t=Q(1,2*p**j)
            if t<=delta:trials.add(t)
        val=max(min(value(p,orders,i,d) for d in trials) for i in ids)
        assert val<=0
        bound-=val*(1/u-1/v)
    return bound/base.R
def positions(path=ROOT/'positions.txt'):
    data=[tuple(map(int,line.split())) for line in path.read_text().splitlines()]
    tested=[(t,s,r) for t in (3,4) for s in range(1,t) if 2*s!=t for r in range(4)
            if all((r+i)%4!=2 for i in (0,s,t))]
    assert [row[:3] for row in data]==tested
    for t,s,r,a,b,g,H in data:
        shift=-min(a,0)
        assert b>a and a*b and sorted((shift,shift+a,shift+b))==[0,s,t]
        assert (r+shift)%2 and g in (a,b) and g>0
        assert b-a in (1,3,4)
        assert H==(96 if b-a==4 else 104)
        assert g==(2 if t==3 else b)
        assert (g in (1,3))==(b-a==4)
        if b-a==3:
            assert (a,b) in ((-1,2),(1,4))
            assert (a+b)%3 and (a*b)%3==1
            for n in range(9):
                if all((n+i)%3!=0 or (n+i)%9==0 for i in (a,b,0)):
                    assert (2*n+a+b)%3 and ((n+a)*(n+b))%3==1
        else:assert 3 in (abs(a),b)
    return data
def rates():
    base.fees()
    x,y,_=base.local_checks()
    # Active odd prime rates, special penalty at 3.
    L=Q(10148,100000); H=Q(11959,100000)
    assert x>L>base.HEIGHT and y>H>base.HEIGHT+base.A
    assert max(2*base.HEIGHT-L,3*(base.HEIGHT+base.A)-2*H)<Q(12,100)
    # Unstable case: the tentative local lower rate is covered by the mark alone plus fee.
    gamma=2*H*base.WEIGHTS[1]/base.WEIGHTS[0]
    assert 0<gamma<1 and gamma*base.log(2,True)/2<base.PHI
    return x,y
def bounds():
    rates()
    L2=loss(2,Q(3,2))
    L31=loss(3,Q(1,2));L32=loss(3,Q(1));L33=loss(3,Q(4,3))
    assert L2<Q(28643,100000)
    assert L31<Q(64,1000) and L32<Q(22354,100000) and L33<Q(332,1000)
    # N>=2^47 gives absolute ratio >=2^42. Tail plus log(1+4/N)/12.
    assert (2**47-4)//16>=2**42
    assert Q(1,128)+Q(4,12*2**47)<Q(8,1000)
    for D,h in [(1,104),(3,104),(4,96)]:
        L3=(L33+max(Q(12,100),L31)) if D==3 else 2*L32
        rhs=2*base.PHI+Q(8,1000)+2*L2*base.log(2,True)+L3*base.log(3,True)
        if D!=4:rhs+=base.log(4,True)/12
        assert rhs<base.A*base.log(2)*h and h>=94
    return L2,L31,L32,L33
if __name__=='__main__':
    data=positions()
    print('Six rows, odd active variable',len(data))
    print('Integrated losses rounded to seven places',*[round(float(z),7) for z in bounds()])
