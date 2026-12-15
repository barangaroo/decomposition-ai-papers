"""A separate exact expansion of S4 and fault tests for S2 and S3."""
if not __debug__:
    raise SystemExit('Assertions required')
import subprocess
import sys
from itertools import product
from tempfile import TemporaryDirectory
from pathlib import Path
from verify import HERE, PRIMES, check


def expect_rejection(function, *args):
    try:
        function(*args)
    except AssertionError:
        return
    raise AssertionError('a mutation was accepted')


def z(i):
    return tuple(int(j == i%5) for j in range(5))


def linear(*terms):
    return tuple(sum(n*v[i] for n,v in terms) for i in range(5))


def multiply(v, w):
    return tuple(sum(v[i]*w[(j-i)%5] for i in range(5)) for j in range(5))


def scalar(v, n):
    # The sole relation is the all-ones vector.
    assert len(set(linear((1,v),(-n,z(0))))) == 1


def scaled_square(i, k, power):
    u = linear((1,z(-i)),(-1,z(i)))
    v = linear((1,z(-2*i)),(-1,z(2*i)))
    main = multiply(linear((power,u),(1,v)),linear((1,z(0)),(-1,z(k))))
    f = linear((1,main),(-5,u))
    return multiply(f,tuple(f[-j] for j in range(5)))


def phases(power=3):
    assert (2*power,2) == (5+1,2)
    seen = [0]*5
    for i,j in product(range(25),repeat=2):
        if (j-2*i)%5:
            continue
        # theta_1 and theta_2 are powers i and j of a primitive 25th root.
        assert (power*i+j)%5 == (power*j-i)%5 == 0
        c = (power*i+j)//5 % 5
        d = 3*((power*j-i)//5) % 5
        assert (5*c-power*i-j)%25 == (10*d-power*j+i)%25 == 0
        k = (d-c)%5
        seen[k] += 1
        if k:
            a = scaled_square(1,k,power)
            b = scaled_square(2,-2*k,power)
            scalar(multiply(a,b),625)
            scalar(linear((1,a),(1,b)),25*(3 if k in (1,4) else 2))
    assert seen == [25]*5


def coverage():
    first = {q:(q,len(range(11,(5*q**4-1)//81+1,10)),0) for q in PRIMES}
    second = {j:{q:len(range(j,first[q][1],16)) for q in PRIMES} for j in range(16)}
    check(first,second)
    expect_rejection(check,{q:v for q,v in first.items() if q!=3},second)
    expect_rejection(check,first,{j:v for j,v in second.items() if j!=15})
    expect_rejection(check,first | {7:(7,first[7][1],1)},second)
    second[0][113] -= 1
    second[1][113] += 1
    expect_rejection(check,first,second)
    assert all(((5*q**4-1)//81-1)//10 == first[q][1] for q in PRIMES)


def edges():
    for row in product(range(8), repeat=5):
        costs = [sum(min((i+h)%8,(-i-h)%8)**2 for i in row) for h in [0,4]]
        assert sum(costs)<=80 and min(costs)<=40
    for a in list(range(2,260))+[9999,10000,10001,10**80]:
        phi = sum((-a)**i for i in range(5))
        assert (a-1)**4 < phi < a**4
        assert phi*(a+1) == a**5+1
        assert a**4 < sum(a**i for i in range(5)) < (a+1)**4
        base = 3*a*a-a
        assert base**3 < 27*sum((-a)**i for i in range(7)) < (base+1)**3
    assert sum((-19)**i for i in range(3)) == 7**3
    assert sum((-1)**i for i in range(5)) == 1
    assert sum(3**i for i in range(5)) == 11**2
    assert all(sum((1+5*j)**i for i in range(5))%25==5 for j in range(5))


if __name__=='__main__':
    for script in ('stress','verify','direct','offaxis','phase'):
        result = subprocess.run([sys.executable,'-O',HERE/(script+'.py')],capture_output=True)
        assert result.returncode and b'Assertions required' in result.stderr
    with TemporaryDirectory() as d:
        src = (HERE/'direct.py').read_text()
        assert src.count('v=fmpz(y)**q') == 1
        path = Path(d)/'wrong.py'
        path.write_text(src.replace('v=fmpz(y)**q','v=fmpz(11 if y==171 else y)**q'))
        probe = subprocess.run([sys.executable,'-c','from wrong import part; part(0,None)'],
                               cwd=d,capture_output=True)
        assert probe.returncode and b'AssertionError: input progression' in probe.stderr
    edges()
    phases()
    expect_rejection(phases,2)
    expect_rejection(scalar,multiply(scaled_square(1,1,3),scaled_square(2,1,3)),625)
    print('S4 cyclic convolution, 25 matching and 100 distinct phases, mutations rejected')
    coverage()
    print('rounding grid 32768, endpoints, missing entries, swapped counts, substituted input, optimized runs checked')
