"""Self-tests for ivl.py (exact cross-checks; float only for labelled MC)."""
import sys, os, random, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
from decimal import Decimal, getcontext
import ivl

P = 120
S = 10 ** P
mlo, mhi, Blo, Bhi = ivl.moments(P, 60)
# 1. moments: exact rational vs interval, and vs Lean closed form
for h in range(61):
    ex = ivl.moment_exact(h)
    assert Fraction(mlo[h], S) <= ex <= Fraction(mhi[h], S), h
    u = Fraction(1)
    for i in range(h):
        u *= Fraction(1 + i, 1 + Fraction(10, 3) + i)
    lean = u * (81 * h * h + 299 * h + 442) / 442
    assert lean == ex, h
assert ivl.moment_exact(0) == 1
print("moments: exact == Lean closed form u(1,10/3,h)(81h^2+299h+442)/442 for h<=60; intervals contain exact")
print("max moment width (ulps) h<=60:", max(mhi[h] - mlo[h] for h in range(61)))

# 2. rho_j interval vs exact rational sum
q = [ivl.moment_exact(l) ** 2 for l in range(41)]
qlo = [(x * x) // S for x in mlo[:41]]
qhi = [ivl.cdiv(x * x, S) for x in mhi[:41]]
rlo, rhi = ivl.diff_table(qlo, qhi, 40)
for j in range(41):
    ex = sum((-1) ** l * math.comb(j, l) * q[l] for l in range(j + 1))
    assert Fraction(rlo[j], S) <= ex <= Fraction(rhi[j], S), j
print("rho_j: intervals contain exact rational for j<=40")

# 3. exp enclosure vs decimal exp (ROUND_HALF_EVEN, 0.5 ulp) at 200 digits
getcontext().prec = P + 40
B, k = ivl.exp_params(P)
for Y in [0, 1, S // 1000, S // 3, S, 6 * S + 12345, 8 * S]:
    lo, hi = ivl.exp_neg_interval(Y, Y, P, B, k)
    d = (-(Decimal(Y) / Decimal(S))).exp() * S
    assert Decimal(lo) <= d <= Decimal(hi), Y
    assert hi - lo <= 4, (Y, hi - lo)
print("exp: enclosure contains decimal.exp value, width <= 4 ulp at 10^-%d" % P)

# 4. s_h sanity: s_1 = 1 - exp(-a m_1^2) exactly structured; MC check (labelled estimate)
alpha = ivl.ALPHA_V2
slo, shi, _, _ = ivl.side_moments(alpha, P, 30)
a = 1.5 * float(alpha)
random.seed(1)
def sampleR():
    # rejection sampling from rho
    while True:
        r = random.random(); u = random.random()
        if u * 27 <= (1 - r) ** (1 / 3) * (24 - 34 * r + 37 * r * r):
            return r
def poisson(lam):
    L = math.exp(-lam); kk = 0; p = 1.0
    while True:
        p *= random.random()
        if p < L: return kk
        kk += 1
Nmc = 200000
acc = [0.0] * 6
for _ in range(Nmc):
    z = 1.0
    for _ in range(poisson(a)):
        z *= 1 - sampleR() * sampleR()
    for h in range(1, 6):
        acc[h] += (1 - z) ** h
for h in range(1, 6):
    print("s_%d interval mid %.6f   MC estimate %.6f (+-%.4f, labelled estimate)" % (
        h, (slo[h] + shi[h]) / 2 / S, acc[h] / Nmc, 2 / math.sqrt(Nmc)))
print("s_h widths (ulps at 10^-%d) h=10,20,30:" % P, [shi[h] - slo[h] for h in (10, 20, 30)])
