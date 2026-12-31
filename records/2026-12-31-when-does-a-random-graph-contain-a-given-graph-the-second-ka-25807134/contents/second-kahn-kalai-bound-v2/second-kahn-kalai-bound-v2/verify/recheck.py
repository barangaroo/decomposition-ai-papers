"""Third check of the arithmetic in Sections 3.4 and 3.6 of the paper.

Written from the paper's text only, without reading verify.py or audit.py.
Exact fractions everywhere except one natural logarithm and one exponential per
row in (12), which use the decimal module at 80 significant digits (each result
within one unit in the last place) with an added margin of 10^-70.
Usage: python3 -B recheck.py [checkpoints.txt] [--mutate]
With --mutate one table entry is halved and the program must stop with an AssertionError.
"""
import sys
from pathlib import Path
if not __debug__:
    raise SystemExit("Refusing -O. Assertions are required.")
from fractions import Fraction as Fr
from decimal import Decimal, getcontext
from math import comb

getcontext().prec = 80
ULP = Decimal(10) ** -70

rows = []
MUTATE = '--mutate' in sys.argv
args = [x for x in sys.argv[1:] if x != '--mutate']
for line in open(args[0] if args else Path(__file__).with_name('checkpoints.txt')):
    p = line.split()
    if not p:
        continue
    i, b0 = int(p[0]), int(p[1])
    vs = [Fr(Decimal(x)) for x in p[2:9]]
    if MUTATE and i == 48:
        vs[1] = vs[1] / 2  # control: halve one failure bound; (11) must then fail
    rows.append((i, b0, vs))
assert len(rows) == 26

m = {0: 1, 1: 3, 2: 7}
for j in range(3, 12):
    m[j] = 2 ** (j + 1)
a = {1: Fr(15032, 10**4), 2: Fr(11875, 10**4), 3: Fr(10841, 10**4), 4: Fr(10244, 10**4),
     5: Fr(10151, 10**4), 6: Fr(10008, 10**4), 7: Fr(10002, 10**4)}
eps = {2: Fr(2100, 10**4), 3: Fr(870, 10**4), 4: Fr(550, 10**4), 5: Fr(90, 10**4),
       6: Fr(140, 10**4), 7: Fr(5, 10**4)}
# (7)
for j in range(2, 8):
    assert a[j] <= (1 - eps[j]) * a[j - 1], j
assert min(a.values()) >= 1
assert a[7] == 1 + 2 * Fr(1, 10**4)  # a_7 = 1 + 2 eps_8, eps_8 = 10^{-4*512/512}

def dec(fr):
    return Decimal(fr.numerator) / Decimal(fr.denominator)

for i, b0, v in rows:
    t = Fr(i, 4)
    v8 = (Fr(25) / (6 * t)) ** 256
    v9 = v8 ** 2
    vv = [None] + v + [v8, v9]
    # item 1
    assert 1 > vv[1] and vv[9] > 0
    assert all(vv[j] >= vv[j + 1] for j in range(1, 9)), i
    # item 2: (11) for 2..7
    for j in range(2, 8):
        mm, k = m[j], m[j - 1]
        T = a[j] * sum(comb(mm, r) * t ** -r for r in range(k + 1, mm + 1))
        K = a[j] * ((1 + 1 / t) ** mm - 1)
        x = eps[j] * vv[j]
        assert x * x >= T * x + (1 + K) * vv[j + 2], (i, j)
    # item 3: (12) at j=1 with V = v3
    K = a[1] * ((1 + 1 / t) ** 3 - 1)
    lhs = dec(K) * ((Decimal(1) / dec(v[0])).ln() + ULP) + dec(b0 * v[2] / v[0])
    rhs = 1 - (Decimal(-b0).exp() + ULP)
    assert lhs + ULP <= rhs, (i, lhs, rhs)
print("26 rows: (7), monotonicity, (11) for j=2..7, (12) at j=1 all hold")

# tail j >= 8 constants
assert (Fr(24, 25)) ** 256 <= Fr(1, 10**4)
assert (Fr(1350, 1587)) ** 512 <= Fr(1, 4 * 10**8)
assert Fr(27, 23) * Fr(50, 69) == Fr(1350, 1587)

# waiting-time laws
ck = [r[0] for r in rows]
R = ck[-1]
assert R == 94
def law(col):
    f = {0: Fr(1)}
    for i, _, v in rows:
        f[i] = v[col]
    d, prev = {}, Fr(1)
    for i in ck:
        d[i] = prev - f[i]
        prev = f[i]
    assert all(x > 0 for x in d.values())
    return d, f[R]

def moments(d, r):
    L = Fr(R, 4)
    mu = (sum(di * Fr(i, 4) for i, di in d.items()) + r * L) / (1 - r)
    Q = (sum(di * Fr(i, 4) ** 2 for i, di in d.items()) + r * (L * L + 2 * L * mu)) / (1 - r)
    return mu, Q - mu * mu

dA, rA = law(0)
dB, rB = law(1)
muA, varA = moments(dA, rA)
muB, varB = moments(dB, rB)
print("A", muA, varA, " B", muB, varB)
assert muA == Fr(31763, 3972) and varA == Fr(35237863, 2629464)
assert muB == Fr(12770955, 1998668) and varB == Fr(1022636769765, 499334221778)
assert muA < 8 and muB < Fr(639, 100) and varA < Fr(1341, 100) and varB < Fr(205, 100)
for s in range(100, 5000):
    ea = (s + 1) // 2
    eb = s // 2
    E = ea * muA + eb * muB
    V = ea * varA + eb * varB
    u = Fr(15, 2) * s - E
    assert u > 0 and u * u > V, s

# exact-ish recurrence with floor rounding at scale 10^30 (independent scale)
SCALE = 10 ** 30
def ints(d, r):
    den = 1
    for x in list(d.values()) + [r]:
        den = den * x.denominator // __import__("math").gcd(den, x.denominator)
    return {i: int(x * den) for i, x in d.items()}, int(r * den), den
iA = ints(dA, rA)
iB = ints(dB, rB)
LMAX = 30 * 99
prev = [SCALE] * (LMAX + 1)
worst = None
for j in range(1, 100):
    di, ri, den = iA if j % 2 == 1 else iB
    cur = [0] * (LMAX + 1)
    for l in range(LMAX + 1):
        acc = 0
        for i, c in di.items():
            if l - i >= 0:
                acc += c * prev[l - i]
        if l - R >= 0:
            acc += ri * cur[l - R]
        cur[l] = acc // den
    val = Fr(cur[30 * j], SCALE)
    if worst is None or val < worst[1]:
        worst = (j, val)
    prev = cur
print("min over j<=99 of lower bound on P(S_j <= 30j):", worst[0], float(worst[1]))
assert worst[1] > Fr(1, 2)
print("ALL CHECKS PASSED")
