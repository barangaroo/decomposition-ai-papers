"""Independent scalar and combinatorial boundary checks. Reject weakened proofs."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product, permutations
from math import comb
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run without -O.")

HERE=Path(__file__).resolve().parent


def exact():
    # Compare the four cubic coefficients shown in the text with the original
    # rational differences at more points than the degrees require.
    for h in [F(0), F(1,2), F(1), F(2), F(3), F(10)]:
        x = (F(1,4)+h/3)/(1+h)
        m = (4-28*x+77*x*x-77*x**3)/(21-45*x)
        assert (F(5,64)-m)*24*(7-15*x)*(1+h)**3 == (
            F(39,32)+F(63,16)*h+F(907,288)*h*h+F(85,108)*h**3)
        x = (F(1,3)+3*h/8)/(1+h)
        m = (2-14*x+35*x*x-28*x**3)/(7-12*x)
        assert (F(5,64)-m)*8*(7-12*x)*(1+h)**3 == (
            F(85,216)+F(125,144)*h+F(11,24)*h**2)
        x = (F(3,4)+21*h/25)/(1+h)
        v = 21*x**3-42*x*x+28*x-6
        assert (F(2,5)*x-v)*56*(1+h)**3 == (
            F(147,40)+F(2709,250)*h+F(5166,625)*h**2+F(3864,15625)*h**3)
        x = (F(21,25)+h)/(1+h)
        assert 2*(91*x**3-238*x**2+224*x-74)*(1+h)**3 == (
            F(5102,15625)+F(794,125)*h+F(282,25)*h**2+6*h**3)
    for q,v,t in [(F(7,10),F(3,16),F(5,9)), (F(77,125),F(1,2),F(8,9)**4),
                  (F(77,125),F(4,9),F(20,23)**4),(F(77,125),F(10,23),F(5,9))]:
        assert q*q + v*q*q*(1-q*q)+v*v*(1-q*q)**2 < t
    print("four scalar differences and four detection thresholds checked")


def bases():
    outcomes = [(0,0),(1,0),(2,0),(3,0),(4,0),(4,1),(5,1),(6,3),(7,7),(8,14)]
    def determinant(cols):
        v = 0
        for p in permutations(range(6)):
            val = 1
            for i in range(6):
                val *= cols[i][p[i]]*(-1)**sum(j>p[i] for j in p[:i])
            v += val
        return v
    for z in (F(0), F(3,8), F(3,4), F(1)):
        cols = [[1,k,comb(k,2),comb(k,3),comb(k,4)-b,b*(k-4-4*z)]
                for k,b in outcomes]
        assert determinant([cols[i] for i in (0,1,5,7,8,9)]) == 1568*z
        assert determinant([cols[i] for i in (0,2,3,5,7,9)]) == 192*(7-12*z)
        if z in (F(3,4), F(3,8)):
            a = [0,4*(5*z-3),-6*(4*z-3),3*(7*z-6),6] if z==F(3,4) else [2*z,-4*z,6*z,-4*z-1,2]
            d = 56*z if z==F(3,4) else 8*(7-12*z)
            active=[i for i,r in enumerate(cols) if sum(x*y for x,y in zip(a,r[1:]))==int(i==9)*d]
            assert active == ([0,1,5,7,8,9] if z==F(3,4) else [0,2,3,5,7,9])
    G = lambda t:t**4-(1-t)**4+(1-t)**3
    for i in range(7):
        x=F(i,80)
        assert G(F(3,4))-G(F(3,4)-x)-x**3-14*(F(3,4)-x)*x*x == (
            x*(256*x*x-228*x+25)/16)
    print("active patterns, determinants and strict projection inequality checked")


def samples():
    # Test the unpartitioned max/min inequality, including both endpoints for c.
    checked = 0
    for z,small in [(F(3,4),True),(F(2,3),True),(F(1,2),True),
                    (F(7,8),False),(F(1),False),(F(5,6),False),(F(2,3),False)]:
        p=F(5,16)/z**2 if small else max(F(5,9),F(2,5)/z**2,z**4)
        maxloss=F(3,20) if small else F(24,125)
        for k,t in product(range(1,19),range(17)):
            e=maxloss*k/18
            c=F(t,16)*e*(1-e)
            x=1-e-c
            y=e-c
            j=max(z,1/(2*z*x))
            upper=next(v for v in (F(7,8),F(15,16),F(1)) if v>=min(F(1),j))
            u=x**4*(1-4*upper*(1-upper)*(2*upper-1)**2)
            v=min((1-e)**2*p,u)
            v+=y**4+14*min((x*y)**2,(1-e)*e**2*y)
            v+=28*c**2*((x+y)**2+4*x*y)+16*c**4
            assert v<p
            checked+=1
    assert checked==2142
    print(checked,"rational tests of the unsplit inequality")


def controls():
    programs={'split':'missing fidelity cap','recover':'orthant uncovered',
              'margins':'Pauli threshold','bell':'omitted affine maps'}
    for name,reason in programs.items():
        r=subprocess.run([sys.executable,'-B',name+'.py','--mutate'],
                         cwd=HERE,capture_output=True,text=True,timeout=30)
        assert r.returncode and 'AssertionError' in r.stderr and reason in r.stderr
    for name in [*programs,'stress']:
        r=subprocess.run([sys.executable,'-B','-O',name+'.py'],
                         cwd=HERE,capture_output=True,text=True,timeout=30)
        assert r.returncode and 'without -O' in r.stderr and 'Traceback' not in r.stderr
    print("four mutations and five optimized runs rejected")


if __name__=='__main__':
    exact()
    bases()
    samples()
    controls()
