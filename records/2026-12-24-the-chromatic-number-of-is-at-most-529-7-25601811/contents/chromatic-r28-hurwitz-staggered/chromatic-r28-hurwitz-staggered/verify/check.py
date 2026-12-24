#!/usr/bin/env python3
"""Exact check of the finite facts behind chi(R^28) <= 529 * 7^12.

Written from the mathematical definitions stated in the paper (Python 3 standard library only,
integers and fractions.Fraction, no floating point). Every verdict line is printed only after the
assertions above it hold. Run with assertions enabled (no -O).

Part A  hexacode, MOG Golay code G24, Leech lattice (scaled by sqrt 8) and the norm-7 similarity M = 3I + W.
Part B  the four deep-hole shifts: the 15 nonzero binary combinations lie in cosets of G24 of minimum weight 4.
Part C  the Hurwitz block: index of qL, the 24-cell outer polytope of 2V, the odd and even gaps.
Part D  the four strict inequalities of the staggered product criterion and the final colour count.
"""
import sys
if not __debug__:
    sys.exit("Verification requires assertions: run without -O")
import itertools
from fractions import Fraction as F

# ---------------------------------------------------------------- Part A
# F4 = {0,1,w,w^2} coded as 0,1,2,3; addition = XOR; multiplication via logs (w^3 = 1, w^2 = 1 + w).
LOG = {1: 0, 2: 1, 3: 2}
EXP = {0: 1, 1: 2, 2: 3}
def f4mul(a, b):
    if a == 0 or b == 0:
        return 0
    return EXP[(LOG[a] + LOG[b]) % 3]
assert f4mul(2, 2) == 3 and (1 ^ 2) == 3            # w^2 = 1 + w
HGEN = [[1, 0, 0, 1, 2, 2], [0, 1, 0, 2, 1, 2], [0, 0, 1, 2, 2, 1]]
hexa = set()
for a, b, c in itertools.product(range(4), repeat=3):
    word = tuple(f4mul(a, HGEN[0][j]) ^ f4mul(b, HGEN[1][j]) ^ f4mul(c, HGEN[2][j]) for j in range(6))
    hexa.add(word)
assert len(hexa) == 64
wd = {}
for h in hexa:
    k = sum(1 for x in h if x)
    wd[k] = wd.get(k, 0) + 1
assert wd == {0: 1, 4: 45, 6: 18}, wd

def score(col):                      # col = (a0,a1,a2,a3); sigma = a1*1 + a2*w + a3*w^2
    return (1 if col[1] else 0) ^ (2 if col[2] else 0) ^ (3 if col[3] else 0)
cols_by = {}
for col in itertools.product((0, 1), repeat=4):
    cols_by.setdefault((sum(col) % 2, score(col)), []).append(col)
assert all(len(v) == 2 for v in cols_by.values()) and len(cols_by) == 8
golay = set()
for p in (0, 1):
    for h in hexa:
        for choice in itertools.product(*[cols_by[(p, h[j])] for j in range(6)]):
            if sum(choice[j][0] for j in range(6)) % 2 != p:      # top row parity
                continue
            bits = 0
            for j in range(6):
                for r in range(4):
                    if choice[j][r]:
                        bits |= 1 << (4 * j + r)                    # coordinate 4j + r
            golay.add(bits)
golay = sorted(golay)
assert len(golay) == 4096
gs = set(golay)
assert all((a ^ b) in gs for a in golay[:64] for b in golay)        # closed under a spanning family (checked below)
wdist = {}
for g in golay:
    w = bin(g).count("1")
    wdist[w] = wdist.get(w, 0) + 1
assert wdist == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}, wdist
# an F2 basis (greedy) and closure / self-orthogonality
basis = []
span = {0}
for g in golay:
    if g not in span:
        basis.append(g)
        span |= {s ^ g for s in span}
assert len(basis) == 12 and span == gs
assert all(bin(a & b).count("1") % 2 == 0 for a in basis for b in basis)   # self-orthogonal, dim 12 => self-dual
print("hexacode: 64 words, weights {0:1, 4:45, 6:18}; MOG Golay code: 4096 words, weights {0:1, 8:759, 12:2576, 16:759, 24:1}, self-dual")

def in_leech(v):                     # v in Z^24, test (L1)-(L3) for sqrt(8)*Leech
    m = v[0] % 2
    if any(x % 2 != m for x in v):
        return False
    bits = 0
    for i, x in enumerate(v):
        if ((x - m) // 2) % 2:
            bits |= 1 << i
    if bits not in gs:
        return False
    return sum(v) % 8 == (4 * m) % 8

def bitvec(g):
    return [(g >> i) & 1 for i in range(24)]
gens = [[2 * x for x in bitvec(g)] for g in basis]
for j in range(1, 24):
    gens.append([4 if i in (0, j) else 0 for i in range(24)])
gens.append([8] + [0] * 23)
gens.append([-3] + [1] * 23)
assert len(gens) == 37 and all(in_leech(v) for v in gens)

def hnf_det(vectors):
    """|det| of the lattice spanned by integer vectors (row echelon by integer gcd steps)."""
    rows = [list(v) for v in vectors]
    n = len(rows[0]); r0 = 0; piv = []
    for c in range(n):
        while True:
            nz = [i for i in range(r0, len(rows)) if rows[i][c] != 0]
            if not nz:
                break
            i = min(nz, key=lambda t: abs(rows[t][c]))
            rows[r0], rows[i] = rows[i], rows[r0]
            done = True
            for t in range(r0 + 1, len(rows)):
                if rows[t][c]:
                    q = rows[t][c] // rows[r0][c]
                    rows[t] = [a - q * b for a, b in zip(rows[t], rows[r0])]
                    if rows[t][c]:
                        done = False
            if done:
                break
        if any(rows[i][c] for i in range(r0, len(rows))):
            piv.append(abs(rows[r0][c])); r0 += 1
    assert r0 == n, "not full rank"
    d = 1
    for x in piv:
        d *= x
    return d, rows[:n]
det, B = hnf_det(gens)
assert det == 8 ** 12, det          # covolume of sqrt(8)*Leech: the 37 vectors generate the whole lattice
# even, unimodular after scaling: Gram/8 integral with even diagonal, det 1
G8 = [[sum(a * b for a, b in zip(x, y)) for y in B] for x in B]
assert all(e % 8 == 0 for row in G8 for e in row) and all(G8[i][i] % 16 == 0 for i in range(24))
print("Leech lattice: 37 generators satisfy (L1)-(L3), span a lattice of covolume 8^12; scaled Gram even")

H4 = [[-1, -1, -1, -1], [1, -1, -1, 1], [1, 1, -1, -1], [1, -1, 1, -1]]
W4 = [[F(x, 2) for x in row] for row in H4]
def mm(A, Bm):
    return [[sum(A[i][k] * Bm[k][j] for k in range(len(Bm))) for j in range(len(Bm[0]))] for i in range(len(A))]
I4 = [[F(int(i == j)) for j in range(4)] for i in range(4)]
WT = [list(r) for r in zip(*W4)]
assert mm(WT, W4) == I4
W2 = mm(W4, W4)
assert all(W2[i][j] + W4[i][j] + I4[i][j] == 0 for i in range(4) for j in range(4))
M4 = [[3 * I4[i][j] + W4[i][j] for j in range(4)] for i in range(4)]
assert mm([list(r) for r in zip(*M4)], M4) == [[7 * I4[i][j] for j in range(4)] for i in range(4)]
def det4(A):
    A = [row[:] for row in A]; d = F(1)
    for c in range(4):
        p = next(r for r in range(c, 4) if A[r][c] != 0)
        if p != c:
            A[c], A[p] = A[p], A[c]; d = -d
        d *= A[c][c]
        for r in range(c + 1, 4):
            f = A[r][c] / A[c][c]
            A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return d
assert det4(M4) == 49 and det4(W4) == 1
def applyW(v):
    out = []
    for blk in range(6):
        x = v[4 * blk: 4 * blk + 4]
        for i in range(4):
            s = sum(W4[i][k] * x[k] for k in range(4))
            assert s.denominator == 1
            out.append(int(s))
    return out
for v in gens:
    assert in_leech(applyW(v))
print("W = I6 (x) H4/2: orthogonal, W^2 + W + I = 0, det 1, maps all 37 generators into the lattice; M = 3I + W: M^T M = 7I, det M = 49^6 = 7^12")

# ---------------------------------------------------------------- Part B
SUPP = [(0, 10, 17, 18), (0, 6, 7, 16), (0, 10, 11, 21), (0, 11, 13, 22)]
U = [sum(1 << i for i in s) for s in SUPP]
for s in SUPP:
    assert in_leech([4 if i in s else 0 for i in range(24)])      # 4 u_k lies in sqrt(8)*Leech
count = 0
for c in itertools.product((0, 1), repeat=4):
    if not any(c):
        continue
    uc = 0
    for k in range(4):
        if c[k]:
            uc ^= U[k]
    assert bin(uc).count("1") % 2 == 0
    mw = min(bin(uc ^ g).count("1") for g in golay)
    assert mw == 4, (c, mw)
    count += 1
assert count == 15
# 22 - 8 sqrt 7 > 8339/10000  <=>  (22 - 8339/10000)^2 > 448
assert F(211661, 10000) ** 2 > 448 and F(211661, 10000) > 0
print("deep-hole shifts: all 15 nonzero combinations of the 4 supports have even weight and coset minimum weight 4 (15 x 4096 distances); (sqrt14 - sqrt8)^2 = 22 - 8 sqrt7 > 8339/10000")

# ---------------------------------------------------------------- Part C
def qmul(a, b):                       # Hamilton product, coordinates (1, i, j, k)
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    return (a0*b0 - a1*b1 - a2*b2 - a3*b3,
            a0*b1 + a1*b0 + a2*b3 - a3*b2,
            a0*b2 - a1*b3 + a2*b0 + a3*b1,
            a0*b3 + a1*b2 - a2*b1 + a3*b0)
I_, J_, K_ = (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
assert qmul(I_, J_) == K_ and qmul(J_, K_) == I_ and qmul(K_, I_) == J_ and qmul(I_, I_) == (-1, 0, 0, 0)
def in_hurwitz(x):
    x2 = [2 * F(t) for t in x]
    if any(t.denominator != 1 for t in x2):
        return False
    par = {int(t) % 2 for t in x2}
    return len(par) == 1
def norm(x):
    return sum(F(t) ** 2 for t in x)
units = [u for u in
         [tuple(F(s) if i == p else F(0) for i in range(4)) for p in range(4) for s in (1, -1)] +
         [tuple(F(s, 2) for s in sg) for sg in itertools.product((1, -1), repeat=4)]]
assert len(units) == 24 and all(norm(u) == 1 and in_hurwitz(u) for u in units)
q = (F(1), F(2), F(3), F(3))
assert in_hurwitz(q) and norm(q) == 23
# a Z-basis of L and the matrix of left multiplication by q in it
Lb = [(F(1, 2), F(1, 2), F(1, 2), F(1, 2)), (F(0), F(1), F(0), F(0)), (F(0), F(0), F(1), F(0)), (F(0), F(0), F(0), F(1))]
def det_rows(rows):
    A = [list(r) for r in rows]; d = F(1)
    for c in range(4):
        p = next((r for r in range(c, 4) if A[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            A[c], A[p] = A[p], A[c]; d = -d
        d *= A[c][c]
        for r in range(c + 1, 4):
            f = A[r][c] / A[c][c]
            A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return d
covL = abs(det_rows(Lb))
assert covL == F(1, 2)
qLb = [qmul(q, b) for b in Lb]
assert all(in_hurwitz(x) for x in qLb)                                  # qL inside L
assert abs(det_rows(qLb)) / covL == 529                                 # index 23^2
# Hurwitz closure under products of basis elements (L is a ring), so qL is a sublattice
assert all(in_hurwitz(qmul(a, b)) for a in Lb for b in Lb)
# outer polytope P of 2V: |y_i| <= 1 (from +-e_i), sum s_i y_i <= 2 (from the 16 half-units)
facets = [([F(s) if i == p else F(0) for i in range(4)], F(1)) for p in range(4) for s in (1, -1)]
facets += [([F(t) for t in sg], F(2)) for sg in itertools.product((1, -1), repeat=4)]
for a, b in facets:                      # each facet comes from a unit l with y.l <= |l|^2 = 1
    l = tuple(t / b for t in a)
    assert in_hurwitz(l) and norm(l) == 1
verts = set()
for S in itertools.combinations(range(len(facets)), 4):
    A = [facets[i][0] for i in S]; rhs = [facets[i][1] for i in S]
    if det_rows(A) == 0:
        continue
    M = [A[i][:] + [rhs[i]] for i in range(4)]
    for c in range(4):
        p = next(r for r in range(c, 4) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        for r in range(4):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    y = tuple(M[i][4] / M[i][i] for i in range(4))
    if all(sum(a[t] * y[t] for t in range(4)) <= b for a, b in facets):
        verts.add(y)
assert len(verts) == 24
assert verts == {tuple(F(s) if i == p else (F(t) if i == r else F(0)) for i in range(4))
                 for p, r in itertools.combinations(range(4), 2) for s in (1, -1) for t in (1, -1)}
maxsq = max(norm(v) for v in verts)
assert maxsq == 2                                    # diam(V)^2 <= max |y|^2 on P = 2
g = (F(1), F(2), F(2), F(2))
assert norm(g) == 13 and sum(a * b for a, b in zip(g, q)) == 17
assert max(sum(a * b for a, b in zip(g, v)) for v in verts) == 4
# right multiplication by a unit permutes the vertex set of P and fixes L
for u in units:
    assert {qmul(v, u) for v in verts} == verts
    assert all(in_hurwitz(qmul(b, u)) for b in Lb)
    f = qmul(g, u); w = qmul(q, u)
    assert norm(f) == 13 and sum(a * b for a, b in zip(f, w)) == 17
    assert max(sum(a * b for a, b in zip(f, v)) for v in verts) == 4    # dist(qu, P)^2 >= (17-4)^2/13 = 13
assert F(17 - 4) ** 2 / 13 == 13
# non-units u (|u|^2 >= 2, integer): |qu| >= sqrt46, so dist >= sqrt46 - sqrt2, and (sqrt46-sqrt2)^2 = 48 - 4 sqrt23 > 13
assert 35 > 0 and 35 ** 2 > 16 * 23
# even vectors 2qu, u != 0: |w| >= 2 sqrt23, dist >= sqrt92 - sqrt2, (.)^2 = 94 - 4 sqrt46 > 49
assert 45 > 0 and 45 ** 2 > 16 * 46
# Hurwitz norms are integers (so a non-unit has norm >= 2)
for x in itertools.product(range(-2, 3), repeat=4):
    for half in (0, 1):
        y = tuple(F(2 * t + half, 2) for t in x)
        assert norm(y).denominator == 1
print("Hurwitz block: qL has index 529 in L; 2V(L) lies in the 24-cell P (24 vertices, max |y|^2 = 2); D_odd^2 >= 13 for all 24 unit multiples and >= 48 - 4 sqrt23 otherwise; D_even^2 >= 94 - 4 sqrt46 > 49")

# ---------------------------------------------------------------- Part D
x, y = F(67, 625), F(711, 10000)
diam1, D1, Del, Dodd, Deven, diam2 = F(8), F(28, 3), F(8339, 10000), F(13), F(49), F(2)
c1 = diam1 * x + diam2 * y
c2 = D1 * x
c3 = Del * x + Dodd * y
c4 = Deven * y
assert c1 == F(9998, 10000) and c1 < 1
assert c2 == F(1876, 1875) and c2 > 1
assert c3 > 1 and c4 > 1 and c2 < c3 < c4
assert c2 / c1 == F(15008, 14997)          # Theorem 1: interval [1, l] avoided for l^2 < c2/c1
K = 7 ** 12 * 529
assert 7 ** 12 == 13841287201 and K == 7322040929329
assert K < 560 * 7 ** 12 < 3 ** 28
print("criterion: 8x+2y = %s < 1, (28/3)x = %s > 1, (8339/10000)x + 13y = %s > 1, 49y = %s > 1" % (c1, c2, c3, c4))
print("chi(R^28) <= 529 * 7^12 = 7322040929329 (all finite checks passed)")
