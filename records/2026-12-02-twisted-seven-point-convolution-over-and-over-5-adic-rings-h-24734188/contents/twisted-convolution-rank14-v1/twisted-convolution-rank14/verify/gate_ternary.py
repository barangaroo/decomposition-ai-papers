#!/usr/bin/env python3
"""Clean-room gate check of the ternary group-algebra bounds (written without reading
replay_ternary.py).  Reads the published rational certificates of A_{3,b}=Q[z_1..z_b]/(z_i^3)
and checks, with exact arithmetic:
  1. the certificate is an exact rank-R decomposition over Q of the A_{3,b} multiplication
     (all basis pairs; index i = sum e_t 3^t);
  2. every denominator is prime to 3, so it reduces to F_3;
  3. after the change of basis g_i = 1 + z_i, the reduced terms compute the group-algebra
     product of F_3[(C_3)^b] in the group basis, on all 3^b x 3^b pairs of group elements;
  4. the univariate 5-product formula for F_3[C_3] and the tensor/comparison arithmetic.
"""
import json, sys, itertools
from fractions import Fraction

# Input: the two rational certificates published in P-011 (doi:10.5281/zenodo.24530819).
# Pass either the record's zip (zuiddam-w-state-ranks-certificates.zip) or a folder containing the
# two JSON files.  sha256 of the expected files is checked before use.
import hashlib, os, zipfile
NAMES = {2: 'a32_gf3_R21_p1_EXACT_PURE_Q.json', 3: 'A33_gf3_R102_p1_EXACT_PURE_Q.json'}
SHA = {2: 'ff623a886c8a8ac11e23e017c02d87ce70d35fc3ed38eef6d06852b4fbe2350b',
       3: 'b0e6b55d5671723efd6c71fc5b841e6d9749300281a2579e9ac1b56a2c0039d1'}
if len(sys.argv) < 2:
    sys.exit('usage: gate_ternary.py <P-011 zip or folder with the two certificate JSON files>')
SRC = sys.argv[1]
def load_bytes(b):
    if zipfile.is_zipfile(SRC):
        with zipfile.ZipFile(SRC) as z:
            name = next(n for n in z.namelist() if n.endswith('/' + NAMES[b]) or n == NAMES[b])
            return z.read(name)
    with open(os.path.join(SRC, NAMES[b]), 'rb') as f:
        return f.read()
FILES = {}
for b in (2, 3):
    raw = load_bytes(b)
    assert hashlib.sha256(raw).hexdigest() == SHA[b], ('sha256 mismatch', NAMES[b])
    FILES[b] = raw

def digits(i, b): return [(i // 3 ** t) % 3 for t in range(b)]
def idx(e): return sum(x * 3 ** t for t, x in enumerate(e))

def mono_mult(i, j, b):
    e = [x + y for x, y in zip(digits(i, b), digits(j, b))]
    return None if any(x >= 3 for x in e) else idx(e)

for b, path in FILES.items():
    d = json.loads(path); n = 3 ** b
    T = [{k: [Fraction(x) for x in t[k]] for k in 'abc'} for t in d['terms']]
    R = len(T)
    assert all(len(t[k]) == n for t in T for k in 'abc')
    # 1. exact over Q
    for i in range(n):
        for j in range(n):
            out = [Fraction(0)] * n
            for t in T:
                s = t['a'][i] * t['b'][j]
                if s:
                    for k in range(n): out[k] += s * t['c'][k]
            m = mono_mult(i, j, b)
            exp = [Fraction(int(k == m)) for k in range(n)] if m is not None else [Fraction(0)] * n
            assert out == exp, (b, i, j)
    # 2. denominators
    dens = {x.denominator for t in T for k in 'abc' for x in t[k]}
    assert all(q % 3 for q in dens)
    red = lambda x: x.numerator * pow(x.denominator, -1, 3) % 3
    T3 = [{k: [red(x) for x in t[k]] for k in 'abc'} for t in T]
    # 3. group basis.  P[m][g] = coefficient of monomial z^m in g = prod (1+z_t)^{g_t}
    P = [[0] * n for _ in range(n)]
    for g in range(n):
        ge = digits(g, b)
        for m in range(n):
            me = digits(m, b)
            c = 1
            for gt, mt in zip(ge, me):
                c *= [1, gt, gt * (gt - 1) // 2][mt] if mt <= gt else 0
            P[m][g] = c % 3
    # inverse of P over F3 (it is unitriangular w.r.t. a suitable order; invert generically)
    A = [P[r][:] + [int(r == c) for c in range(n)] for r in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] % 3)
        A[c], A[p] = A[p], A[c]
        iv = pow(A[c][c], -1, 3); A[c] = [x * iv % 3 for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]; A[r] = [(x - f * y) % 3 for x, y in zip(A[r], A[c])]
    Pi = [row[n:] for row in A]
    # group-basis terms: a' = P^T a, b' = P^T b, c' = Pi c
    G = []
    for t in T3:
        a2 = [sum(P[m][g] * t['a'][m] for m in range(n)) % 3 for g in range(n)]
        b2 = [sum(P[m][g] * t['b'][m] for m in range(n)) % 3 for g in range(n)]
        c2 = [sum(Pi[g][m] * t['c'][m] for m in range(n)) % 3 for g in range(n)]
        G.append((a2, b2, c2))
    for g in range(n):
        for h in range(n):
            out = [0] * n
            for a2, b2, c2 in G:
                s = a2[g] * b2[h] % 3
                if s:
                    for k in range(n): out[k] = (out[k] + s * c2[k]) % 3
            gh = idx([(x + y) % 3 for x, y in zip(digits(g, b), digits(h, b))])
            assert out == [int(k == gh) for k in range(n)], (b, g, h)
    print(f'b={b}: certificate rank {R} exact over Q on all {n*n} monomial pairs; denominators {sorted(dens)[:6]}... prime to 3;'
          f' group-basis F3[C3^{b}] product correct on all {n*n} group pairs')

# 4. univariate 5-product formula and arithmetic comparisons
for a in itertools.product(range(3), repeat=3):
    for c in itertools.product(range(3), repeat=3):
        m1, m2, m3 = a[0] * c[0], a[1] * c[1], a[2] * c[2]
        m4 = (a[0] + a[1]) * (c[0] + c[1]); m5 = (a[0] + a[2]) * (c[0] + c[2])
        got = [m1 % 3, (m4 - m1 - m2) % 3, (m5 - m1 - m3 + m2) % 3]
        exp = [a[0] * c[0] % 3, (a[0] * c[1] + a[1] * c[0]) % 3, (a[0] * c[2] + a[1] * c[1] + a[2] * c[0]) % 3]
        assert got == exp
assert 5 * 5 == 25 and 21 * 5 == 105 and 5 ** 3 == 125 and 102 ** 2 > 21 ** 3 and 102 < 105
print('univariate F3[z]/(z^3) 5-product formula OK (all 729 pairs); 25, 105, 125 comparisons and 102^2>21^3 OK')
print('ALL TERNARY GATE CHECKS PASSED')
