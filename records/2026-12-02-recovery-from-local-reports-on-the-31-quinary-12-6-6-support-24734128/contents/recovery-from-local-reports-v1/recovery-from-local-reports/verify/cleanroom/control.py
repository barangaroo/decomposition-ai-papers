"""Clean-room check of the control-branch tie-break (research-room control/README.md).
Steps come from the D-054 certificate data (minimal polynomial + isolating interval of theta, steps as
polynomials in theta). theta is enclosed by exact rational bisection (width < 2^-200); all variances are
evaluated with interval arithmetic in exact rationals, so every sign below is certified."""
import json
from fractions import Fraction as F
from pathlib import Path
SRC = Path(__file__).resolve().parents[2]/'data'/'obsf_exact_gram_certificates.json'
d = json.load(open(SRC))['schedules']

def enclose(e):
    mp = [F(a, b) for a, b in e['minpoly_coeffs']]; lo, hi = [F(a, b) for a, b in e['root_interval']]
    f = lambda x: sum(c * x**i for i, c in enumerate(mp))
    assert f(lo) * f(hi) < 0
    for _ in range(200):
        m = (lo + hi) / 2
        if f(lo) * f(m) <= 0: hi = m
        else: lo = m
    return lo, hi

def steps_interval(e):
    lo, hi = enclose(e)
    out = []
    for h in e['stepsizes']:
        cs = [F(a, b) for a, b in h]
        # monotone bound: evaluate at both ends and widen by derivative bound (theta in [0.74,0.75], tiny width)
        v1 = sum(c * lo**i for i, c in enumerate(cs)); v2 = sum(c * hi**i for i, c in enumerate(cs))
        D = sum(abs(c) * i for i, c in enumerate(cs))           # |p'(t)| <= sum i|c_i| for |t|<=1
        w = D * (hi - lo)
        out.append((min(v1, v2) - w, max(v1, v2) + w))
    return out

def var_interval(steps, lam, G, U):
    lo = hi = F(0)
    for a, b in steps:
        # V' = (1-lam h)^2 V + h^2 G + U, monotone pieces handled by evaluating corners (h in tiny interval)
        cands = []
        for h in (a, b):
            for V in (lo, hi):
                cands.append((1 - lam * h)**2 * V + h * h * G + U)
        lo, hi = min(cands), max(cands)
    return lo, hi

A = steps_interval(d['N4_A']); B = steps_interval(d['N4_B'])
a, b, c, dd = [float((x + y) / 2) for x, y in A]
print('A steps ~', [round(float((x+y)/2), 9) for x, y in A], ' B steps ~', [round(float((x+y)/2), 9) for x, y in B])
assert abs(B[0][0] - A[1][0]) < F(1, 10**40) and abs(B[1][0] - A[0][0]) < F(1, 10**40) and A[2] == B[2] and A[3] == B[3]
for lam in (F(1, 2), F(1)):
    for name, G, U in (('post-update', F(0), F(1)), ('gradient', F(1), F(0))):
        va, vb = var_interval(A, lam, G, U), var_interval(B, lam, G, U)
        win = 'A' if va[1] < vb[0] else ('B' if vb[1] < va[0] else '?')
        print(f'lambda={lam} {name}: Var(A) in [{float(va[0]):.9f},{float(va[1]):.9f}] Var(B) in [{float(vb[0]):.9f},{float(vb[1]):.9f}] lower={win}')
# switch point at lambda=1/2 from closed form  U(2-lam(a+b)) = 2ab G  -> G/U = (2-(a+b)/2)/(2ab)
print('G/U switch at lambda=1/2 ~ %.6f ; pure update noise favours B below 2/(a+b) ~ %.6f' % ((2 - (a + b) / 2) / (2 * a * b), 2 / (a + b)))
print('relative improvements at lambda=1: update %.2f%%, gradient %.2f%%' % tuple(
    100 * (1 - float(var_interval(A, F(1), G, U)[0] / var_interval(B, F(1), G, U)[0])) for G, U in ((F(0), F(1)), (F(1), F(0)))))
