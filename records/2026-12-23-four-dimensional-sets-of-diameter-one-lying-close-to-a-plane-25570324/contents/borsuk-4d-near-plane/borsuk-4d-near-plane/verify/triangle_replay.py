"""Independent replay of the certificate for Theorem 2 (thickness 11/25), using integer test values.
It imports neither triangle_check.py nor triangle_check2.py."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
source = Path(__file__).resolve().parent / 'data'
raw = (source / 'triangle_cert.json').read_bytes()
assert sha256(raw).hexdigest() == '5c0057762b742d8317a64b99c2d5a7698c83652d294374894ba0f7b90286416e'
data = json.loads(raw)
R = 10_000_000
assert data["zeta"] == [44, 100] and data["mult_scale"] == R and data["wall_scale"] == 1000
W = data["walls"]
assert len(W) == 5 and all(len(row) == 5 and all(type(i) is int for i in row) for row in W)
P = [(2, 0), (-1, 1), (-1, -1)]  # doubled primal coordinates

def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))

def dual(x, y):
    return dot(x, y) + 2*x[0]*y[0]

# Each cell contains a strict winner in the lens. Coordinates are multiplied by 50.
for c, v in enumerate([(50,0,0,0), (-25,25,0,0), (-25,-25,0,0), (0,0,22,0), (0,0,-22,0)]):
    assert v[2]**2 + v[3]**2 <= 22**2
    assert all((v[0]-25*a)**2 + 3*((v[1]-25*b)**2 + v[2]**2 + v[3]**2) <= 7500 for a,b in P)
    scores = [dot(row, (50, *v)) for row in W]
    assert all(scores[c] > scores[k] for k in range(5) if k != c)

def evaluate(u, a, n, c, m):
    # At integral u evaluate 15000 R times the Lagrangian for direction a/n.
    z2 = u[2]**2 + u[3]**2
    out = 15000*R//n * dot(a, u)
    for j, (p, q) in enumerate(P):
        out += (m[j] + (10 if j == 0 else 0)) * (
            15000 - 1250*(2*u[0]-p)**2 - 3750*(2*u[1]-q)**2 - 15000*z2)
    out += m[3]*(2904 - 15000*z2)
    scores = [dot(row, (1, *u)) for row in W]
    for t, j in zip(m[4:], (j for j in range(5) if j != c), strict=True):
        out += 15*t*(scores[c] - scores[j])
    return out

def support(a, n, c, m):
    assert len(m) == 8 and all(type(t) is int and t >= 0 for t in m)
    args = (a, n, c, m)
    u = [0]*4
    h = evaluate(u, *args)
    # The evaluated polynomial has no mixed quadratic terms. Interpolate on axes.
    top, bottom = h, 1
    for j in range(4):
        u[j] = 1
        pos = evaluate(u, *args)
        u[j] = -1
        neg = evaluate(u, *args)
        u[j] = 0
        # d is twice the positive quadratic penalty. pos-neg is twice the slope.
        d = 2*h - pos - neg
        assert d > 0
        top, bottom = 8*d*top + (pos-neg)**2*bottom, 8*d*bottom
    return Fraction(top, bottom*15000*R)

coverage = [bytearray(16**3) for _ in range(4)]
worst = Fraction(0)
nchecks = 0
assert len(data['boxes']) == 1817
for f, i, j, k, n, rec in data['boxes']:
    assert all(type(t) is int for t in (f,i,j,k,n))
    assert f in range(4) and n in (4,8,16) and all(0 <= t < n for t in (i,j,k))
    assert 15000*R % n == 0
    # Paint the atomic 16-by-16-by-16 grid on each face, forbidding overlaps.
    cells = [range(t*16//n, (t+1)*16//n) for t in (i,j,k)]
    for h, r, s in product(*cells):
        at = 256*h + 16*r + s
        assert coverage[f][at] == 0
        coverage[f][at] = 1
    a = [2*t+1-n for t in (i,j,k)]
    a.insert(f, n)
    assert len(rec) == 5
    for c, (plus, minus) in enumerate(rec):
        H = support(a,n,c,plus) + support([-v for v in a],n,c,minus)
        assert H >= 0
        for off in product((-1,1), repeat=3):
            d = list(off)
            d.insert(f,0)
            b = [v+t for v,t in zip(a,d,strict=True)]
            ab = dual(a,b)
            assert ab > 0
            num = (n*H.numerator)**2 * dual(b,b)
            den = (H.denominator*ab)**2
            assert num < den
            if num*worst.denominator > den*worst.numerator:
                worst = Fraction(num,den)
                argmax = (f,i,j,k,n,c,off)
            nchecks += 1
assert all(all(face) for face in coverage) and nchecks == 1817*5*8
print("Cover:", sum(map(sum, coverage)), "atomic cubes. Corner tests:", nchecks)
print("Maximum ratio:", worst, "at", argmax)
print("Maximum times 10^15, rounded down:", worst.numerator*10**15 // worst.denominator)
