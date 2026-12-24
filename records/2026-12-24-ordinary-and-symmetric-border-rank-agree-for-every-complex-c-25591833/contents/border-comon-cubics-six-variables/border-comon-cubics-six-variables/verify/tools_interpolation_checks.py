#!/usr/bin/env python3
"""Exact checks for the interpolation lemmas of Section 3 (tools).

Pure Python 3 standard library; all arithmetic is over the rationals
(fractions.Fraction), so every rank printed is the rank over Q, hence over C.
Every printed 'ok:' line follows an assertion. Exit code is nonzero on failure.

Checks:
  A. Low-polar theorem: three tangent spans of quinary cubics (ranks 34, 35, 35, 35).
  B. Shared binary interpolation: four tangent spaces plus a fixed binary cubic space
     span all quaternary cubics (rank 20).
  C. Pencil of ternary quadrics: three fixed tangent spaces plus two free cube tangents
     span all quaternary cubics (rank 20).
  D. Two-block bridge (3+3): three tangent spaces plus a^3 span ternary cubics (rank 10).
  E. Four squares in general position: their products with linear forms span ternary
     cubics (rank 10); the four squares are independent (rank 4).
  F. Binary pencil degeneration (d+5 cubes): the eps^0 and eps^1 coefficients vanish and
     the eps^2 coefficient equals the predicted cubic, for d = 1,...,4.
  G. Square-zero smoothing data: the relation among six conic squares has all
     coefficients nonzero and the six squares span the conic's hyperplane (rank 5);
     same for four binary squares (rank 3).
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import sys
import time
from fractions import Fraction
from itertools import combinations_with_replacement

T0 = time.time()


# ---------- polynomials: dict exponent-tuple -> Fraction ----------
def padd(p, q, c=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + c * v
        if r[k] == 0:
            del r[k]
    return r


def pmul(p, q):
    r = {}
    for a, x in p.items():
        for b, y in q.items():
            k = tuple(i + j for i, j in zip(a, b))
            r[k] = r.get(k, 0) + x * y
            if r[k] == 0:
                del r[k]
    return r


def pscale(p, c):
    return {k: v * c for k, v in p.items() if v * c != 0}


def lin(coeffs):
    """Linear form sum coeffs[i] x_i as polynomial."""
    n = len(coeffs)
    p = {}
    for i, c in enumerate(coeffs):
        if c != 0:
            e = [0] * n
            e[i] = 1
            p[tuple(e)] = Fraction(c)
    return p


def monomials(n, deg):
    out = []
    for comb in combinations_with_replacement(range(n), deg):
        e = [0] * n
        for i in comb:
            e[i] += 1
        out.append(tuple(e))
    return out


def vec(p, basis):
    return [Fraction(p.get(m, 0)) for m in basis]


def rank(rows):
    rows = [r[:] for r in rows]
    if not rows:
        return 0
    ncol = len(rows[0])
    rk = 0
    for c in range(ncol):
        piv = None
        for i in range(rk, len(rows)):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = 1 / rows[rk][c]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                f = rows[i][c] * inv
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def ok(msg):
    print("ok:", msg)


def unit(n, i):
    return [1 if j == i else 0 for j in range(n)]


# ---------- A. low-polar spans (quinary) ----------
n = 5
B3 = monomials(n, 3)
E = [unit(n, i) for i in range(n)]
pts = [E[0], E[4]] + [[a ** j for j in range(5)] for a in range(1, 6)]


def tangent(pt, n):
    l = lin(pt)
    sq = pmul(l, l)
    return [pmul(sq, lin(unit(n, i))) for i in range(n)]


rows = [vec(t, B3) for p in pts for t in tangent(p, n)]
r7 = rank(rows)
assert r7 == 34, r7
ok("seven quinary tangent spaces at e0, e4, (1,a,a^2,a^3,a^4) a=1..5 span 34 of 35")
rot = vec(pmul(pmul(lin(E[0]), lin(E[4])), lin(E[2])), B3)
assert rank(rows + [rot]) == 35
ok("adding e0*e2*e4 (rotation direction of the polar pair) gives rank 35")
cube2 = vec(pmul(pmul(lin(E[2]), lin(E[2])), lin(E[2])), B3)
assert rank(rows + [cube2]) == 35
ok("adding e2^3 gives rank 35")
rows8 = rows + [vec(t, B3) for t in tangent(E[2], n)]
assert rank(rows8) == 35
ok("adding the whole tangent space e2^2*W gives rank 35")
# rank-two rotation family: 5 free cubes at moment points, tangent spaces d1^2 W, d2^2 W,
# and the rotation direction d1*d2*(w1-w2) with d1=e0,d2=e4,w1=e2,w2=0 -- same rows as above.
rows_rot = [vec(t, B3) for p in pts[2:] for t in tangent(p, n)]
rows_rot += [vec(t, B3) for t in tangent(E[0], n)] + [vec(t, B3) for t in tangent(E[4], n)]
assert rank(rows_rot + [rot]) == 35
ok("rank-two polar family: differential at the rational point has rank 35")

# ---------- B. shared binary interpolation ----------
n = 4
B3q = monomials(n, 3)
rows = [vec(t, B3q) for i in range(4) for t in tangent(unit(4, i), 4)]
assert rank(rows) == 16
ok("four coordinate tangent spaces in four variables span the 16 monomials with a repeated index")
ts = [0, 1, 2, 3]
Y = lin([1, 1, 1, 1])
Z = lin(ts)
bin_rows = []
# basis of binary cubics in Y,Z: Y^3, Y^2 Z, Y Z^2, Z^3
for k in range(4):
    p = {tuple([0] * 4): Fraction(1)}
    for _ in range(3 - k):
        p = pmul(p, Y)
    for _ in range(k):
        p = pmul(p, Z)
    bin_rows.append(vec(p, B3q))
assert rank(rows + bin_rows) == 20
ok("four tangent spaces plus the binary cubics in (sum u_i, sum t_i u_i), t=0,1,2,3, span all 20 quaternary cubics")

# ---------- C. pencil of ternary quadrics ----------
rows = [vec(t, B3q) for i in range(3) for t in tangent(unit(4, i), 4)]
rows += [vec(t, B3q) for t in tangent(unit(4, 3), 4)]
rows += [vec(t, B3q) for t in tangent([1, 1, 1, 1], 4)]
assert rank(rows) == 20
ok("tangent spaces at u1,u2,u3 (fixed), u4 and u1+u2+u3+u4 span all 20 quaternary cubics")
# the 4x4 block 2(J-I) on squarefree monomials
J = [[2 * (1 if i != j else 0) for j in range(4)] for i in range(4)]
assert rank([[Fraction(x) for x in r] for r in J]) == 4
ok("matrix 2(J-I) on the squarefree monomials is invertible")

# ---------- D. bridge 3+3 ----------
n = 3
B3t = monomials(3, 3)
rows = [vec(t, B3t) for i in range(3) for t in tangent(unit(3, i), 3)]
assert rank(rows) == 9
a = lin([1, 1, 1])
acube = vec(pmul(pmul(a, a), a), B3t)
assert rank(rows + [acube]) == 10
ok("three ternary tangent spaces span 9 monomials; adding (u+v+w)^3 gives all 10")

# ---------- E. four squares ----------
four = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1]]
sq = [vec(pmul(lin(p), lin(p)), monomials(3, 2)) for p in four]
assert rank(sq) == 4
ok("squares of a,b,c,a+b+c are linearly independent")
rows = [vec(pmul(pmul(lin(p), lin(p)), lin(unit(3, i))), B3t) for p in four for i in range(3)]
assert rank(rows) == 10
ok("products of the four squares with linear forms span all ternary cubics")
# the explicit pencil x^2-z^2, y^2-z^2 has base points (+-1,+-1,1), no three collinear
bp = [(s1, s2, 1) for s1 in (1, -1) for s2 in (1, -1)]
for p in bp:
    assert p[0] ** 2 - p[2] ** 2 == 0 and p[1] ** 2 - p[2] ** 2 == 0
from itertools import combinations
for tri in combinations(bp, 3):
    (a1, a2, a3), (b1, b2, b3), (c1, c2, c3) = tri
    det = a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)
    assert det != 0
ok("pencil <x^2-z^2, y^2-z^2> has four base points, no three collinear")

# ---------- F. binary pencil degeneration ----------
def check_binpencil(d):
    N = d + 5
    nodes = list(range(N))
    roots = [-(j + 1) for j in range(d)]
    nv = 2 + d + 1  # variables: x0, x1, z_1..z_d, w (one extra ambient form)
    def poly_at(coeffs, t):
        return sum(Fraction(c) * Fraction(t) ** k for k, c in enumerate(coeffs))
    def p_(t):
        r = Fraction(1)
        for s in nodes:
            r *= (t - s)
        return r
    def h_(t):
        r = Fraction(1)
        for s in roots:
            r *= (t - s)
        return r
    def dprod(lst, t):
        r = Fraction(1)
        for s in lst:
            if s != t:
                r *= (t - s)
        return r
    # g(t): U-valued polynomial of degree d+1, arbitrary integer coefficients
    gco = [[(2 * j + 1 + 3 * k) % 7 - 3 for k in range(d + 2)] for j in range(d)]
    def g_vec(t):
        return [poly_at(gco[j], t) for j in range(d)]
    def lform(t):
        return lin([1, t] + [0] * d + [0])
    def uform(coeffs):
        return lin([0, 0] + list(coeffs) + [0])
    # m_i: arbitrary linear forms in all variables
    ms = [lin([(i + k) % 3 - 1 for k in range(nv)]) for i in range(N)]
    c0, c1, c2 = {}, {}, {}
    for i, t in enumerate(nodes):
        ci = h_(t) / dprod(nodes, t)
        vi = uform([x / h_(t) for x in g_vec(t)])
        l = lform(t)
        # (l + e v + e^2 m)^3: coefficients e^0, e^1, e^2
        l2 = pmul(l, l)
        c0 = padd(c0, pscale(pmul(l2, l), ci))
        c1 = padd(c1, pscale(pmul(l2, vi), 3 * ci))
        c2 = padd(c2, pscale(padd(pmul(l, pmul(vi, vi)), pmul(l2, ms[i])), 3 * ci))
    assert c0 == {}, "eps^0 coefficient nonzero"
    assert c1 == {}, "eps^1 coefficient nonzero"
    pred = {}
    for r in roots:
        coef = Fraction(-3) / (p_(r) * dprod(roots, r))
        gv = uform(g_vec(r))
        pred = padd(pred, pscale(pmul(lform(r), pmul(gv, gv)), coef))
    for i, t in enumerate(nodes):
        ci = h_(t) / dprod(nodes, t)
        l = lform(t)
        pred = padd(pred, pscale(pmul(pmul(l, l), ms[i]), 3 * ci))
    assert padd(c2, pred, -1) == {}, "eps^2 coefficient differs from prediction"


for d in range(1, 5):
    check_binpencil(d)
    ok("binary pencil degeneration with d=%d, %d nodes: eps^0, eps^1 vanish; eps^2 as predicted" % (d, d + 5))

# ---------- G. square-zero data ----------
thetas = [0, 1, 2, 3, 4, 5]
cs = []
for th in thetas:
    c = Fraction(1)
    for s_ in thetas:
        if s_ != th:
            c /= (th - s_)
    cs.append(c)
assert all(c != 0 for c in cs)
B2 = monomials(3, 2)
sqs = []
total = {}
for th, c in zip(thetas, cs):
    a = lin([1, th, th * th])
    s = pmul(a, a)
    sqs.append(vec(s, B2))
    total = padd(total, pscale(s, c))
assert total == {}
assert rank(sqs) == 5
ok("six squares on the conic y^2=xz: relation with all six coefficients nonzero; span has rank 5")
thetas2 = [0, 1, 2, 3]
cs2 = []
tot2 = {}
sq2 = []
for th in thetas2:
    c = Fraction(1)
    for s in thetas2:
        if s != th:
            c /= (th - s)
    cs2.append(c)
    a = lin([1, th])
    s = pmul(a, a)
    sq2.append(vec(s, monomials(2, 2)))
    tot2 = padd(tot2, pscale(s, c))
assert all(c != 0 for c in cs2) and tot2 == {} and rank(sq2) == 3
ok("four binary squares: relation with all coefficients nonzero; they span all binary quadrics")

print("runtime %.2f s" % (time.time() - T0))
print("ALL ASSERTIONS HOLD")
