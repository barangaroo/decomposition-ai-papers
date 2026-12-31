"""All arithmetic after reading the certificate is integral or rational."""
from fractions import Fraction as F
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("assertions required")

BANDS = [
    (F(1,3), F(1,2), F(33,40)),
    (F(1,2), F(7,10), F(4,5)),
    (F(7,10), F(22,25), F(39,50)),
    (F(22,25), F(6,5), F(153,200)),
    (F(6,5), F(9,5), F(19,25)),
    (F(9,5), F(23,10), F(39,50)),
    (F(23,10), F(3), F(4,5)),
]
RAY = 10**7
SCALE = 10**8
EMPTY = [0,RAY,0,0,RAY,0,RAY,RAY]


def multiply(a, b):
    i,j,k,u,v,w,p,r = a
    I,J,K,U,V,W,P,R = b
    return (i*(I+J)+j*I, j*J, k*(I+J+K)+(i+j)*K,
            u*P+v*U, v*V, w*R+p*W, p*P, r*R)


def extend(a, x, h, leaf):
    i,j,k,u,v,w,p,r = a
    if not leaf:
        f = (1+x)/3
        return (x*(i+j+k), i, j,
                x*r/h, u/h, v/h, (f*u+x*(v+w))/h, (f*(u+v)+x*w)/h)
    # Multiply the one-leaf recurrence by the common positive factor 1/x.
    A = (1+x)*r/(3*h*h)
    B = p/(h*h)
    z = ((1+x)*(i+j+k), i+j, 0, A, B, 0, A+B, A+B)
    assert z[6] <= z[0]+z[1]
    return z


def project(z, q):
    i,j,k,*m = z
    a,b = q.numerator,q.denominator
    return [b*i+a*(j+k), b*(i+j)+a*k, i+j+k] + [-t for t in m]


def prove(block, h):
    lo,hi,cert_h = map(lambda r: F(*r), block["range"])
    assert cert_h == h
    q = lo/(1+lo)
    r = hi/(1+hi)
    f = lambda y: (1+y-y*y)/(2-y)
    assert F(1,3) <= h*f(q) and r <= h*f(r)
    assert q >= F(1,4) and r <= F(3,4)
    V = block["rays"]
    assert V and all(len(v) == 8 and min(v) >= 0 and sum(v[:3]) > 0 for v in V)
    U = [project(v, q) for v in V]
    it = iter(block["weights"])
    def covers(z):
        t = project(z, q)
        den = sum(z[:3])
        assert den > 0
        pairs = next(it)
        assert pairs and all(0 <= i < len(U) and a > 0 for i, a in pairs)
        for j in range(8):
            val = sum(a*U[i][j] for i, a in pairs)
            assert val * den < SCALE*RAY*t[j]
    for leaf in (False, True):
        for x in (lo, hi):
            for v in (V + [EMPTY] if leaf else V):
                covers(extend(v, x, h, leaf))
    for a in V:
        for b in V:
            covers(multiply(a, b))
    assert next(it, None) is None
    return len(block["weights"])


def main():
    if "--base" in sys.argv:
        # The edge has two singleton choices and one pair, grouped as x+x(1+x).
        for a,b,h in BANDS:
            for x in (a,b):
                z = extend(EMPTY,x,h,True)
                assert z[6]*h*h/(z[0]+z[1]) == (1+(1+x)/3)/(2+x)
        print("PASS edge")
        return
    data = json.loads(Path(__file__).with_name("laplace.json").read_text())
    if "--mutate" in sys.argv:
        data[0]["weights"][0][0][1] *= 3
    last = F(1,3)
    count = 0
    for block in data:
        lo,hi,h = (F(*p) for p in block["range"])
        assert lo == last and lo < hi
        assert any(a <= lo < hi <= b and cap == h for a,b,cap in BANDS)
        count += prove(block, h)
        last = hi
    assert last == 3
    print("PASS", count, "strict conic dominations across", len(data), "intervals")


if __name__ == "__main__":
    main()
