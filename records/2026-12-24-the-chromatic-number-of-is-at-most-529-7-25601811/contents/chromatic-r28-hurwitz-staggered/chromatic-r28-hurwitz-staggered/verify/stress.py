#!/usr/bin/env python3
"""Stress file: an independently written second check, boundary cases and mutation tests.

Independent of check.py (shares no code with it):
  1. the Golay code is obtained as the F2-null space of the linear conditions (i)-(iii), not by enumeration;
  2. coset minimum weights of the 15 shift combinations are found by syndromes (no codeword list);
  3. Leech membership uses the "x_i = a mod 4" form of the definition; W is tested on a different
     generating family (all 759 octads, all 4(e_i +- e_j), one odd vector) whose span is recomputed;
  4. the odd and even gaps of the Hurwitz block are computed as exact Euclidean distances to the
     24-cell by an active-set quadratic program in rational arithmetic;
  5. the algebra of the norm-7 similarity is tested on 500 lattice vectors;
  6. mutations that must be rejected; check.py must refuse python -O and must fail on a mutated copy.
"""
import sys
if not __debug__:
    sys.exit("Verification requires assertions: run without -O")
import itertools, os, random, subprocess, tempfile, shutil
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------- 1. Golay code as a null space over F2
# F4 elements as pairs (b0, b1) meaning b0*1 + b1*w ; w^2 = 1 + w
def f4(a):            # a in {0,1,w,w^2} coded 0..3 -> pair
    return {0: (0, 0), 1: (1, 0), 2: (0, 1), 3: (1, 1)}[a]
def mul_w(p):         # (b0 + b1 w) * w = b0 w + b1 (1 + w) = b1 + (b0 + b1) w
    return (p[1], p[0] ^ p[1])
# variables: 24 bits, coordinate 4j + r (column j, row r). sigma(col) = a1*1 + a2*w + a3*w^2 = (a1 + a3) + (a2 + a3) w
def sigma_rows(j):
    """return two F2 linear forms (as 24-bit masks) giving the components of sigma(column j)"""
    b0 = (1 << (4 * j + 1)) | (1 << (4 * j + 3))
    b1 = (1 << (4 * j + 2)) | (1 << (4 * j + 3))
    return (b0, b1)
S = [sigma_rows(j) for j in range(6)]
def add(p, q):
    return (p[0] ^ q[0], p[1] ^ q[1])
def mulw_form(p):     # multiply a pair of linear forms by w
    return (p[1], p[0] ^ p[1])
# hexacode: x3 = x0 + w x1 + w x2, x4 = w x0 + x1 + w x2, x5 = w x0 + w x1 + x2  (from the generator rows)
conds = []
for target, combo in ((3, (0, 'w', 1, 'w', 2, None)), (4, (0, 'w0', 1, None, 2, 'w')), (5, (0, 'w0', 1, 'w', 2, None))):
    pass
x0, x1, x2, x3, x4, x5 = S
rhs3 = add(add(x0, mulw_form(x1)), mulw_form(x2))
rhs4 = add(add(mulw_form(x0), x1), mulw_form(x2))
rhs5 = add(add(mulw_form(x0), mulw_form(x1)), x2)
for lhs, rhs in ((x3, rhs3), (x4, rhs4), (x5, rhs5)):
    conds += [lhs[0] ^ rhs[0], lhs[1] ^ rhs[1]]
colpar = [sum(1 << (4 * j + r) for r in range(4)) for j in range(6)]
conds += [colpar[0] ^ colpar[j] for j in range(1, 6)]           # equal column parities
top = sum(1 << (4 * j) for j in range(6))
conds.append(top ^ colpar[0])                                      # top-row parity = column parity
def nullspace(forms, n=24):
    rows = []; pivcols = []
    for f in forms:
        for r, pc in zip(rows, pivcols):
            if (f >> pc) & 1:
                f ^= r
        if f:
            pc = f.bit_length() - 1
            for i in range(len(rows)):
                if (rows[i] >> pc) & 1:
                    rows[i] ^= f
            rows.append(f); pivcols.append(pc)
    free = [c for c in range(n) if c not in pivcols]
    basis = []
    for fc in free:
        v = 1 << fc
        for r, pc in zip(rows, pivcols):
            if (r >> fc) & 1:
                v |= 1 << pc
        basis.append(v)
    return basis
GB = nullspace(conds)
assert len(GB) == 12
for v in GB:
    assert all(bin(v & c).count("1") % 2 == 0 for c in conds)
assert all(bin(a & b).count("1") % 2 == 0 for a in GB for b in GB)    # self-orthogonal => self-dual
code = [0]
for b in GB:
    code += [c ^ b for c in code]
wt = {}
for c in code:
    wt[bin(c).count("1")] = wt.get(bin(c).count("1"), 0) + 1
assert wt == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}
CODE = set(code)
print("1. null-space Golay code: dimension 12, self-dual, weights {0:1, 8:759, 12:2576, 16:759, 24:1}")

# ---------------- 2. coset minimum weights by syndromes
def syn(x):
    return tuple(bin(x & b).count("1") % 2 for b in GB)
low = {}
for w in range(4):
    for pos in itertools.combinations(range(24), w):
        low.setdefault(syn(sum(1 << p for p in pos)), w)
four = set(syn(sum(1 << p for p in pos)) for pos in itertools.combinations(range(24), 4))
SUPP = [(0, 10, 17, 18), (0, 6, 7, 16), (0, 10, 11, 21), (0, 11, 13, 22)]
def coset_min_ok(supports):
    us = [sum(1 << i for i in s) for s in supports]
    for c in itertools.product((0, 1), repeat=len(us)):
        if not any(c):
            continue
        x = 0
        for k, ck in enumerate(c):
            if ck:
                x ^= us[k]
        s = syn(x)
        if bin(x).count("1") % 2 or s in low or s not in four:
            return False
    return True
assert coset_min_ok(SUPP)
print("2. syndromes: all 15 combinations lie in cosets of minimum weight exactly 4 (none meets a vector of weight <= 3)")

# ---------------- 3. Leech membership (mod-4 form) and W on another generating family
def leech(v):
    m = v[0] % 2
    if any(t % 2 != m for t in v) or sum(v) % 8 != (4 * m) % 8:
        return False
    a = 2 if m == 0 else 1
    mask = sum(1 << i for i, t in enumerate(v) if t % 4 == a)
    return mask in CODE
octads = [c for c in code if bin(c).count("1") == 8]
fam = [[2 * ((o >> i) & 1) for i in range(24)] for o in octads]
for i, j in itertools.combinations(range(24), 2):
    for s in (1, -1):
        v = [0] * 24; v[i] = 4; v[j] = 4 * s; fam.append(v)
fam.append([-3] + [1] * 23)
assert all(leech(v) for v in fam)
def lattice_det(vectors):
    """|det| of the integer span: column-wise extended-gcd reduction (different routine from check.py)."""
    rows = [v[:] for v in vectors]; n = 24; basis = []
    for c in range(n):
        piv = None
        rest = []
        for r in rows:
            if r[c] == 0:
                rest.append(r); continue
            if piv is None:
                piv = r; continue
            a, b = piv[c], r[c]
            # extended gcd: x a + y b = g
            x0, y0, g0, x1, y1, g1 = 1, 0, a, 0, 1, b
            while g1:
                qq = g0 // g1
                x0, x1 = x1, x0 - qq * x1; y0, y1 = y1, y0 - qq * y1; g0, g1 = g1, g0 - qq * g1
            newp = [x0 * p + y0 * t for p, t in zip(piv, r)]
            other = [(b // g0) * p - (a // g0) * t for p, t in zip(piv, r)]
            piv = newp
            assert other[c] == 0
            rest.append(other)
        assert piv is not None
        basis.append(piv)
        rows = [r for r in rest if any(r)]
    d = 1
    for i, b in enumerate(basis):
        d *= abs(b[i])
    return d
assert lattice_det(fam) == 8 ** 12
H4 = [[-1, -1, -1, -1], [1, -1, -1, 1], [1, 1, -1, -1], [1, -1, 1, -1]]
def W(v, H=H4):
    out = []
    for blk in range(6):
        x = v[4 * blk:4 * blk + 4]
        for i in range(4):
            s = sum(H[i][k] * x[k] for k in range(4))
            if s % 2:
                return None
            out.append(s // 2)
    return out
assert all(W(v) is not None and leech(W(v)) for v in fam)
print("3. %d generators (octads, 4(e_i +- e_j), one odd vector) span covolume 8^12; W maps every one into the lattice" % len(fam))

# ---------------- 4. exact distances to the 24-cell
def qmul(a, b):
    return (a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3], a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
            a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1], a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0])
facets = [([s if i == p else 0 for i in range(4)], F(1)) for p in range(4) for s in (1, -1)]
facets += [(list(sg), F(2)) for sg in itertools.product((1, -1), repeat=4)]
def dot(a, b):
    return sum(F(x) * F(y) for x, y in zip(a, b))
def solve(A, b):
    n = len(A); M = [list(map(F, A[i])) + [F(b[i])] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]
def dist2(p):
    p = [F(t) for t in p]
    if all(dot(a, p) <= b for a, b in facets):
        return F(0)
    best = None
    for k in range(1, 5):
        for Sx in itertools.combinations(range(len(facets)), k):
            A = [facets[i][0] for i in Sx]; b = [facets[i][1] for i in Sx]
            lam = solve([[dot(A[i], A[j]) for j in range(k)] for i in range(k)], [dot(A[i], p) - b[i] for i in range(k)])
            if lam is None or any(l < 0 for l in lam):
                continue
            yv = [p[t] - sum(lam[i] * A[i][t] for i in range(k)) for t in range(4)]
            if all(dot(a, yv) <= bb for a, bb in facets):
                d = sum((p[t] - yv[t]) ** 2 for t in range(4))
                best = d if best is None or d < best else best
    return best
def hurwitz_of_norm(n):
    out = []
    for v in itertools.product(range(-3, 4), repeat=4):
        if sum(t * t for t in v) == n:
            out.append(tuple(F(t) for t in v))
    for v in itertools.product(range(-3, 3), repeat=4):
        w = tuple(F(2 * t + 1, 2) for t in v)
        if sum(t * t for t in w) == n:
            out.append(w)
    return out
q = (F(1), F(2), F(3), F(3))
U1 = hurwitz_of_norm(1); U2 = hurwitz_of_norm(2)
assert len(U1) == 24 and len(U2) == 24
d_units = {dist2(qmul(q, u)) for u in U1}
assert d_units == {F(13)}, d_units
d_two = min(dist2(qmul(q, u)) for u in U2)
assert d_two >= 13
d_even = min(dist2(qmul(q, (2 * u[0], 2 * u[1], 2 * u[2], 2 * u[3]))) for u in U1)
assert d_even > 49
# norm-2 elements are not in 2L, norm-1 ones neither; elements of norm >= 3 not in 2L: |qu| >= sqrt69, gap >= (sqrt69 - sqrt2)^2 > 13
assert (69 + 2 - 13) ** 2 > 4 * 69 * 2
print("4. exact distances to the 24-cell: dist(qu,2V)^2 = 13 for all 24 units, >= %s for the 24 elements of norm 2, %s for 2u" % (d_two, d_even))

# ---------------- 5. algebra of M = 3I + W on lattice vectors
random.seed(20261224)
for _ in range(500):
    v = [0] * 24
    for gvec in random.sample(fam, 6):
        c = random.randint(-3, 3)
        v = [a + c * b for a, b in zip(v, gvec)]
    if not any(v):
        continue
    Wv = W(v); WWv = W(Wv)
    nv = sum(t * t for t in v)
    assert [a + b + c for a, b, c in zip(WWv, Wv, v)] == [0] * 24
    assert 2 * sum(a * b for a, b in zip(v, Wv)) == -nv
    Mv = [3 * a + b for a, b in zip(v, Wv)]; u = [5 * a + b for a, b in zip(v, Wv)]
    assert sum(t * t for t in Mv) == 7 * nv and sum(t * t for t in u) == 21 * nv
    assert sum(a * b for a, b in zip(u, Mv)) == 12 * nv
    assert leech(Mv) and leech([a + b for a, b in zip(v, Wv)])
print("5. 500 lattice vectors: W^2v + Wv + v = 0, v.Wv = -|v|^2/2, |Mv|^2 = 7|v|^2, |u|^2 = 21|v|^2, u.Mv = 12|v|^2")

# ---------------- 6. mutations and boundary cases
rej = 0
def feasible(Dodd2, Deven2=F(49), x=F(67, 625), y=F(711, 10000), Del=F(8339, 10000)):
    return 8 * x + 2 * y < 1 and F(28, 3) * x > 1 and Del * x + Dodd2 * y > 1 and Deven2 * y > 1
assert feasible(F(13))
for args in [dict(x=F(3, 28)), dict(y=F(1, 14)), dict(Dodd2=F(64, 5)), dict(Del=F(0)), dict(y=F(1, 49), Deven2=F(49))]:
    a = dict(Dodd2=F(13)); a.update(args)
    assert not feasible(**a), args; rej += 1
# any x, y: feasible iff D^2 > 12 sqrt7 - 19, i.e. (D^2 + 19)^2 > 1008 ; q = (1,2,3,2) (norm 18) fails
q2 = (F(1), F(2), F(3), F(2))
d2 = min(dist2(qmul(q2, u)) for u in U1)
assert (d2 + 19) ** 2 <= 1008, d2; rej += 1
assert (F(13) + 19) ** 2 > 1008
# a support set with a weight-2 combination
assert not coset_min_ok([(0, 10, 17, 18), (0, 6, 7, 16), (0, 10, 11, 21), (0, 10, 17, 19)]); rej += 1
# a bound above 22 - 8 sqrt7 must fail the square test
assert not (F(22) - F(8341, 10000)) ** 2 > 448; rej += 1
# a sign flip in H4 breaks W^2 + W + I = 0 or lattice preservation
H4m = [r[:] for r in H4]; H4m[1][3] = -1
bad = any(W(v, H4m) is None or not leech(W(v, H4m)) for v in fam[:800])
assert bad; rej += 1
# check.py: refuses -O, passes, and fails on a copy with q = (1,2,3,2)
r = subprocess.run([sys.executable, "-O", "check.py"], cwd=HERE, capture_output=True, text=True)
assert r.returncode != 0 and "Verification requires assertions" in (r.stdout + r.stderr)
r = subprocess.run([sys.executable, "check.py"], cwd=HERE, capture_output=True, text=True)
assert r.returncode == 0 and "all finite checks passed" in r.stdout
tmp = tempfile.mkdtemp()
try:
    src = open(os.path.join(HERE, "check.py")).read()
    for old, new in [("q = (F(1), F(2), F(3), F(3))", "q = (F(1), F(2), F(3), F(2))"),
                     ("SUPP = [(0, 10, 17, 18), (0, 6, 7, 16), (0, 10, 11, 21), (0, 11, 13, 22)]",
                      "SUPP = [(0, 10, 17, 18), (0, 6, 7, 16), (0, 10, 11, 21), (0, 10, 17, 19)]"),
                     ("x, y = F(67, 625), F(711, 10000)", "x, y = F(3, 28), F(711, 10000)")]:
        assert old in src
        open(os.path.join(tmp, "check.py"), "w").write(src.replace(old, new))
        r = subprocess.run([sys.executable, "check.py"], cwd=tmp, capture_output=True, text=True)
        assert r.returncode != 0, old; rej += 1
finally:
    shutil.rmtree(tmp)
print("6. %d mutations rejected; check.py refuses -O and passes unmodified" % rej)
print("stress: independent recomputation agrees and all false inputs rejected")
