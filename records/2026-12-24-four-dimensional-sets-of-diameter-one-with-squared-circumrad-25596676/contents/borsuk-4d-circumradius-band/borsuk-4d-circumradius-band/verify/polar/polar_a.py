from __future__ import annotations
"""Check A for the ordered chamber. Polar coefficient and height routines
adapted from Chucheng Xiang, verification/large.py, revision
769a466e0ec39f24f7e12fab6e4c1cf7fb309b04. MIT, see LICENSE.xiang.
The dyadic cuts, native replay, domain and mutation checks are local.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import ctypes as ct
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from time import monotonic_ns
import json
import math
import sys
import hashlib

ROOT=Path(__file__).resolve().parents[1]
# Xiang's published large-radius score file; needed only by read() and verify(),
# which replay that earlier certificate and are not used by this archive.
CERT=ROOT/"large.json"
EXEC=ct.CDLL(str(ROOT/".build/sorted_a.dylib")).central_a
EXEC.argtypes=[ct.c_int,ct.c_int,ct.POINTER(ct.c_int64),ct.POINTER(ct.c_int64)]
EXEC.restype=ct.c_int
LOW=Q(7327,20000)
HIGH=Q(971,2500)
FOUR=Q(3641,10000)
THETA4=tuple(map(Q,".45379091 .44534610 .24497089 .00350339".split()))
PILOT=LOW+Q(1,1000)
def sqrt_bounds(x, n=10**10):
    assert x >= 0
    x = Q(x)
    y = math.isqrt(x.numerator * n * n // x.denominator)
    return Q(y, n), Q(y + 1, n)


def parts(n, m=6):
    if m == 1:
        yield (n,)
        return
    for i in range(n + 1):
        for z in parts(n - i, m - 1):
            yield (i, *z)


def sqlo(t):
    return sqrt_bounds(t)[0]


def sqhi(t):
    return sqrt_bounds(t)[1]


edges = list(combinations(range(4), 2))


@lru_cache(None)
def expected(count, j):
    # Sum of ordered products without replacement. Each factor is 4 P E.
    if not j:
        return tuple(int(i == k) for i in range(4) for k in range(4))
    out = [0] * 16
    for idx, (u, v) in enumerate(edges):
        w = count[idx]
        if w == 0:
            continue
        L = list(count)
        L[idx] -= 1
        X = expected(tuple(L), j - 1)
        for k in range(4):
            p = w * X[4 * v + k]
            q = w * X[4 * u + k]
            for i in range(4):
                out[4 * i + k] -= p + q
            out[4 * u + k] += 4 * p
            out[4 * v + k] += 4 * q
    return tuple(out)


@lru_cache(None)
def basis(N):
    # Coefficients conditioned on a multiset of N draws from six edges and zero.
    den = []
    co = Q(1)
    f = 1
    for j in range(1, N + 1):
        co *= Q(3 - 2 * j, 2 * j)
        f *= 4 * (N + 1 - j)
        den.append(co / (12 * f))
    # inner products with the first i coordinate partial sums.
    pol = [[] for _ in range(9)]
    for c in parts(N, 7):
        columns = [[] for _ in range(9)]
        for j in range(1, N + 1):
            M = expected(tuple(c[:6]), j)
            sums = [0] * 4
            for i in range(3):
                for k in range(4):
                    sums[k] += M[4 * i + k]
                a = 3 * (2 * j - 1) * sum(sums)
                for k in range(1, 4):
                    columns[3 * (k - 1) + i].append((12 // k) * sum(sums[-k:]) + a)
        for i in range(9):
            pol[i].append(tuple(columns[i]))
    expected.cache_clear()
    return den, [list(set(p)) for p in pol]


@lru_cache(None)
def costs(s, N):
    den, pol = basis(N)
    terms = [d * s ** (j + 1) for j, d in enumerate(den)]
    d = math.lcm(*(t.denominator for t in terms))
    y = [int(t * d) for t in terms]
    return [Q(max(sum(x * z for x, z in zip(row, y)) for row in p), d) for p in pol]


def slope(s, n, V, N):
    # s bounds total edge mass, n bounds ||PDP||, V bounds ||PDe||.
    assert 0 <= s < 1 and 0 <= n < 1
    C = costs(s, N)
    rem = 1 - sqlo(1 - n)
    inv = 1 / sqlo(1 - n)
    f = Q(1)
    for j in range(1, N + 1):
        f *= Q(3 - 2 * j, 2 * j)
        rem -= abs(f) * n**j
        inv -= 2 * j * abs(f) * n ** (j - 1)
    assert rem >= 0 and inv >= 0
    rows = []
    for k in range(1, 4):
        row = []
        for j in range(1, 4):
            err = sqhi(Q(j * (4 - j), 4)) * (rem * sqhi(Q(1, k) - Q(1, 4)) + inv * V)
            z = Q(j, 4) - Q(max(k + j - 4, 0), k) - C[3 * (k - 1) + j - 1] - err
            row.append(Q(math.floor(z * sqrt_bounds(2)[int(z < 0)] * 10**7), 10**7))
        rows.append(row)
    return rows


def data(l, u, a, b, N=5, extra=True):
    # Upper bounds for g, the total edge deficit, and the lightest weight.
    g = 1 - 2 * l
    d = Q(3, 8) - l + b * b
    s = 16 * d / (1 - 8 * d)
    mu = min(Q(1, 5), g / 2 + b * b / (g + 2 * b * b))
    t = a * (1 / mu - 1)
    yl = sqhi(u - t * t)
    n = s
    if a > 0:
        n = min(n, g * (sqhi(u) + a) / a - 1)
    V = n / 4
    F = [(0, 0, 0, 0, -u)]
    hbound = Q(".61") if u <= Q(".371") else Q(".625")
    for c in slope(s, n, V, N):
        F.append((*c, a + b, l - 1 - (b - a) * hbound))
    F.append((-sqhi(3) * yl, -2 * yl, -sqhi(3) * yl, -2 * t, l - 1))
    if extra:
        z = (g / mu - 1) / (4 * sqlo(2)) + yl * (1 - sqlo(1 - n)) * sqhi(Q(3, 4))
        if 2 * z < sqhi(3) * yl:
            F[-1] = (-sqhi(3) * yl, -2 * yl, -2 * z, -2 * t, l - 1)
    return F


def controls():
    # Complete basis of elementary residual graphs for the column-sum norm.
    for bits in product((0, 1), repeat=6):
        rows = [0] * 4
        for m, (i, j) in zip(bits, edges):
            rows[i] += m
            rows[j] += m
        assert 4 * sum(r * r for r in rows) - sum(rows) ** 2 <= 12
    # Before assuming that the projected circumcentre lies inside the tetrahedron:
    # the full-system variance inequality excludes total deficit >=1.
    for x in (Q(0), Q(1, 5)):
        assert (1 - 2 * x) * (Q(3, 8) - Q(".36635")) + Q(3, 8) * x * x < Q(2, 75)
    assert 16 * Q(".156") ** 2 > Q(".3884")
    assert 2 * Q(".156") ** 2 < (1 - 2 * Q(".3884")) ** 2
    assert Q(3, 8) - Q(".3641") < (1 - 3 * (1 - 2 * Q(".3641"))) ** 2
    assert 4 * (1 - Q(".3641")) < 3


def round_cut(row):
    # If a.y+c<=0 and |y_i|<=1, then m.y<= -L*c+sum |m_i-L*a_i|.
    bound=max(map(abs,row))
    assert bound>0
    L=Q(1<<19,1)/bound
    terms=[t*L for t in row]
    m=[round(a) for a in terms[:4]]
    slack=sum(abs(p-v) for p,v in zip(terms,m))
    b=math.ceil((slack-terms[4])*(1<<20))
    if b>(1<<39):
        # Only the upper endpoint at the absolute scaling cap can trigger this.
        L/=2
        terms=[t*L for t in row]
        m=[round(a) for a in terms[:4]]
        slack=sum(abs(p-v) for p,v in zip(terms,m))
        b=math.ceil((slack-terms[4])*(1<<20))
    assert all(-524288<=x<=524288 for x in m) and abs(b)<=1<<39
    return tuple(m+[b])

def tangent(y,f):
    a,b,c,t=y
    v=(3*a+2*b+c,2*a+4*b+2*c,a+2*b+3*c,4*t)
    return round_cut([u/2+x for u,x in zip(v,f)]+[f[4]-sum(i*j for i,j in zip(y,v))/4])

def inspect(c,planes):
    assert c in (0,1)
    arr=(ct.c_int64*(len(planes)*5))(*(x for row in planes for x in row))
    data=(ct.c_int64*9)()
    n=EXEC(c,len(planes),arr,data)
    assert n>0,("native clip failure",n,c)
    d=Q(data[0],1<<56)
    pts=[tuple(Q(round(Q(x,1<<12)),1<<14) for x in data[j:j+4]) for j in [1,5]]
    return d,pts,n

def certify(F,theta,c,anchor=False,extra=()):
    assert len(theta)==4 and all(type(x) in (int,Q) for x in theta)
    for v in [*F,*extra]:
        assert len(v)==5 and all(type(x) in (int,Q) for x in v)
    planes=[tuple(-int(i==j) for i in range(4))+(0,) for j in range(3)]
    planes.extend(round_cut(x) for x in extra)
    if anchor: planes.append((0,0,0,-1,1<<19))
    planes.append(round_cut(tuple((1-2*c)*v for v in [*theta[:3],-1,theta[3]])))
    tries=0
    while len(planes)<245:
        tries+=1
        d,witnesses,vertices=inspect(c,planes)
        if d<Q(99999,100000): return d,len(planes),vertices,tries
        old=len(planes)
        for w in witnesses:
            for f in F:
                row=tangent(w,f)
                if row not in planes and sum(a*x for a,x in zip(row,w))>Q(row[4],1<<20):
                    planes.append(row)
        if len(planes)==old:
            if d<1: return d,len(planes),vertices,tries
            raise AssertionError(("no valid new cuts",c,d,theta,witnesses))
    raise AssertionError("cut budget")

def read():
    raw=CERT.read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="f2cc2471c14b4bd63fddcdb8cb43b7b8c12dffa495fc9017da2757f3cbe51f0e"
    rows=[]
    for l,u,a,b,t in json.loads(raw):
        assert all(type(x) is str for x in (l,u,a,b,t))
        rows.append((*map(Q,(l,u,a,b)),tuple(map(Q,t.split()))))
    assert len(rows)==149
    return rows

def coverage(rows,limit):
    controls()
    H=Q(39,250)
    assert LOW<limit<=HIGH and 16*H*H>HIGH and 15*HIGH>=16*FOUR
    assert HIGH<Q(5,8)**2 and Q(371,1000)<Q(61,100)**2
    for l,u,a,b,t in rows:
        assert LOW<=l<u<=HIGH and 0<a<b<=H and len(t)==4
    rs=sorted({LOW,limit}|{v for r in rows for v in r[:2] if LOW<=v<=limit})
    hs=sorted({Q(0),H}|{v for r in rows for v in r[2:4]})
    counts=[0,0,0]
    for l,u in zip(rs,rs[1:]):
        for a,b in zip(hs,hs[1:]):
            if l-b*b>=FOUR: counts[0]+=1
            elif 16*a*a>u: counts[1]+=1
            else:
                assert any(L<=l<=u<=U and A<=a<=b<=B for L,U,A,B,t in rows),("gap",l,u,a,b)
                counts[2]+=1
    return counts

def verify(pilot=True):
    start=monotonic_ns()
    rows=read()
    limit=PILOT if pilot else HIGH
    rows=[row for row in rows if row[0]<limit]
    counts=coverage(rows,limit)
    if not pilot: assert counts==[91,9,230]
    tables=[(data(FOUR,Q(3,8),Q(0),Q(0),6)[1:4],THETA4)]
    for l,u,a,b,t in rows:
        assert 2*u+u*sqhi(4*u/3)/sqlo(2)<1
        tables.append((data(l,u,a,b,6),t))
    records=[]
    for i,(F,t) in enumerate(tables):
        for c in [0,1]:
            d,cuts,n,calls=certify(F,t,c,anchor=(i==0))
            assert d<1
            records.append((i,c,str(d),cuts,n,calls))
    maximum=max(Q(r[2]) for r in records)
    return dict(verifier="polar A",r=[str(LOW),str(limit)],coverage=counts,rows=len(rows),labels=len(records),
                max_diam_sq_upper=str(maximum),dd_calls=sum(v[5] for v in records),elapsed_ms=(monotonic_ns()-start)//1000000,records=records)

if __name__=="__main__":
    print(json.dumps(verify(pilot=("--full" not in sys.argv)),indent=2))
