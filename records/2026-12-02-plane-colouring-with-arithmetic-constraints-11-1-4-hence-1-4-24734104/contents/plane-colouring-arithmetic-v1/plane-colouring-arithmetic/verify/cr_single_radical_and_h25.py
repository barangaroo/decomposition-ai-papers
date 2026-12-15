#!/usr/bin/env python3
"""Packaging note: the gate version used CaDiCaL only for (2). This copy adds an exact
Hoffman ratio-bound check that needs only the standard library, and runs CaDiCaL when
python-sat is installed.

Clean-room checks:
(1) Single-radical bound: for squarefree N <= 400 and integer d <= 90, the colouring of
    L(N) = Z x sqrt(N) Z (x-coordinate only) used in the note is proper at distance d:
    N > 1: pick smallest prime p | N, t = v_p(d), D = d/p^t; every step (a, b sqrt N) with
    a^2 + N b^2 = d^2 has p^t | a and a/p^t = +-D (mod p) != 0; colour floor(x/p^t) mod p
    composed with a proper colouring of Cay(Z_p, {+-D}) (<= 3 colours).
    N = 1: parity colouring of floor(x/2^t)+floor(y/2^t) (y integer here).
    Also: L(3) at d = 30 contains a triangle, so max_N chi(L(N),30) = 3.
(2) H_25 = Cay(F_25^2, {(h, 1/h)}) is not 4-colourable (CaDiCaL), so with the explicit
    5-colouring chi(H_25) = 5.
"""
from math import isqrt


def sqfree(n):
    return all(n % (k * k) for k in range(2, isqrt(n) + 1))


def smallest_prime(n):
    k = 2
    while n % k: k += 1
    return k


def steps(N, d):
    out = []
    for b in range(0, d + 1):
        r = d * d - N * b * b
        if r < 0: break
        a = isqrt(r)
        if a * a == r:
            for sa in {a, -a}:
                for sb in {b, -b}:
                    out.append((sa, sb))
    return out


def check_single(N, d):
    S = steps(N, d)
    if N == 1:
        t = 0
        while d % (2 ** (t + 1)) == 0: t += 1
        m = 2 ** t
        for a, b in S:
            if a % m or b % m: return False
            if ((a // m) + (b // m)) % 2 == 0: return False
        return True
    p = smallest_prime(N)
    t = 0
    while d % (p ** (t + 1)) == 0: t += 1
    m = p ** t
    for a, b in S:
        if a % m: return False
        if (a // m) % p == 0: return False
    return True


bad = [(N, d) for N in range(1, 401) if sqfree(N) for d in range(1, 91) if not check_single(N, d)]
print('single-radical colouring failures (N<=400 squarefree, d<=90):', bad)
assert not bad
assert (30 - 15) ** 2 + 3 * 15 ** 2 == 900 and 30 ** 2 == 900
print('L(3), d=30: triangle (0,0),(30,0),(15,15sqrt3) present')

# (2) H_25
from fractions import Fraction
p, n = 5, 2
els = [(a, b) for a in range(p) for b in range(p)]
mul = lambda x, y: ((x[0] * y[0] + n * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)
inv = {x: y for x in els for y in els if mul(x, y) == (1, 0)}
V = [(x, y) for x in els for y in els]
idx = {v: i for i, v in enumerate(V)}
add = lambda x, y: ((x[0] + y[0]) % p, (x[1] + y[1]) % p)
E = set()
for v in V:
    for h, hi in inv.items():
        w = (add(v[0], h), add(v[1], hi))
        i, j = idx[v], idx[w]
        E.add((min(i, j), max(i, j)))

# (2a) exact Hoffman ratio bound (standard library; added at packaging).
# H_25 is the Cayley graph on F_5^4 with the 24 steps s = (h, 1/h); its eigenvalues are
# lam(k) = sum_s cos(2 pi k.s / 5) = A + B sqrt5 with A = n0 - (n1+n2+n3+n4)/4 and
# B = ((n1+n4) - (n2+n3))/4, n_j = #{s : k.s = j mod 5}.  Hoffman: chi >= 1 - 24/lam_min,
# so lam_min > -8 forces chi >= 5.
S = [(h[0], h[1], hi[0], hi[1]) for h, hi in inv.items()]
assert len(S) == 24 and (0, 0, 0, 0) not in S and all(tuple((-x) % 5 for x in s) in S for s in S)
def sign(x, y):  # sign of x + y sqrt5, x and y rational
    if x >= 0 and y >= 0: return (x > 0 or y > 0)
    if x <= 0 and y <= 0: return -1 if (x < 0 or y < 0) else 0
    d = x * x - 5 * y * y
    return (1 if d > 0 else -1) * (1 if x > 0 else -1) if d != 0 else 0
lam_min = None
for k in [(a, b, c, d) for a in range(5) for b in range(5) for c in range(5) for d in range(5)]:
    cnt = [0] * 5
    for s in S:
        cnt[sum(ki * si for ki, si in zip(k, s)) % 5] += 1
    A = Fraction(cnt[0]) - Fraction(cnt[1] + cnt[2] + cnt[3] + cnt[4], 4)
    B = Fraction(cnt[1] + cnt[4] - cnt[2] - cnt[3], 4)
    if lam_min is None or sign(A - lam_min[0], B - lam_min[1]) == -1:
        lam_min = (A, B)
A, B = lam_min
assert sign(A + 8, B) == 1  # lam_min > -8
print(f'H_25 exact Hoffman bound: lam_max = 24, lam_min = {A} + ({B})*sqrt5 > -8, so chi(H_25) >= 5')

# (2b) CaDiCaL (optional; needs python-sat)
try:
    from pysat.solvers import Cadical153
except ImportError:
    Cadical153 = None
if Cadical153 is None:
    print(f'H_25: {len(V)} vertices, {len(E)} edges; CaDiCaL check skipped (python-sat not installed)')
else:
    K = 4
    s = Cadical153()
    var = lambda v, c: K * v + c + 1
    for v in range(len(V)):
        s.add_clause([var(v, c) for c in range(K)])
    for i, j in E:
        for c in range(K):
            s.add_clause([-var(i, c), -var(j, c)])
    # symmetry: vertex 0 colour 0, a neighbour colour 1 (valid by colour permutation)
    nb = sorted(j for i, j in E if i == 0)[0]
    s.add_clause([var(0, 0)]); s.add_clause([var(nb, 1)])
    r = s.solve()
    print(f'H_25: {len(V)} vertices, {len(E)} edges, 4-colourable: {r}')
    assert r is False
print('SINGLE-RADICAL AND H_25 CHECKS PASS')
