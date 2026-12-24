#!/usr/bin/env python3
"""Exact checks for the section 'Four singular polars'.

Pure Python 3 standard library, exact rational arithmetic (fractions.Fraction).
Every printed line follows a passed assertion; any failure raises AssertionError
(exit code 1).  Final line: ALL ASSERTIONS HOLD.

Checks:
 (1) Veronese surface: products of the six ternary quadratic monomials span the
     15 ternary quartics, so the quadrics through the Veronese surface in P^5
     form a 6-dimensional space; the six 2x2 cofactors of a symmetric 3x3 matrix
     vanish on rank-one matrices and are linearly independent; the cofactor
     quadrics q_A(X)=tr(adj(X)A) have ranks 3,4,6 for A=diag(1,0,0),
     diag(1,1,0), diag(1,1,1).
 (2) Exterior map Hom(W,V) -> Hom(Lambda^2 W, V^*) (dim W=4, dim V=6): rank 3
     on a product alpha(x)beta(x)gamma and 0 <= rank; inclusion is in the kernel
     for symmetric tensors; so 7 products give kernel dimension >= 24-21 = 3.
 (3) Monomial lists and one-parameter-subgroup weights in the four-space
     compression T(W,U,U)=0 for dim(U cap W)=2,3,4.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from fractions import Fraction
from itertools import combinations_with_replacement, product, combinations
import random, sys

def rank(rows):
    M = [[Fraction(x) for x in r] for r in rows]
    if not M: return 0
    r = 0; ncol = len(M[0])
    for c in range(ncol):
        p = None
        for i in range(r, len(M)):
            if M[i][c] != 0: p = i; break
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f*b for a, b in zip(M[i], M[r])]
        r += 1
        if r == len(M): break
    return r

# ---------- polynomials as dicts exponent-tuple -> Fraction
def pmul(p, q):
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            e = tuple(i+j for i, j in zip(a, b))
            out[e] = out.get(e, 0) + x*y
    return {e: c for e, c in out.items() if c != 0}
def padd(p, q, s=1):
    out = dict(p)
    for e, c in q.items():
        out[e] = out.get(e, 0) + s*c
    return {e: c for e, c in out.items() if c != 0}
def mono(n, idx, c=1):
    e = [0]*n
    for i in idx: e[i] += 1
    return {tuple(e): Fraction(c)}

# (1) Veronese
quad3 = list(combinations_with_replacement(range(3), 2))  # 6 monomials in u0,u1,u2
quartics = list(combinations_with_replacement(range(3), 4))
def evec(p, basis, n):
    keys = []
    for b in basis:
        e = [0]*n
        for i in b: e[i] += 1
        keys.append(tuple(e))
    return [p.get(k, 0) for k in keys]
prods = []
for (i, j) in combinations_with_replacement(range(6), 2):
    p = pmul(mono(3, quad3[i]), mono(3, quad3[j]))
    prods.append(evec(p, quartics, 3))
assert len(quartics) == 15 and rank(prods) == 15
print("ok: 21 products of ternary quadrics span the 15 ternary quartics; dim I_2(Veronese) = 21-15 = 6")

# symmetric matrix coordinates x_ab (a<=b), 6 variables
pairs = list(combinations_with_replacement(range(3), 2))
pidx = {pr: k for k, pr in enumerate(pairs)}
def xv(a, b):
    return mono(6, [pidx[tuple(sorted((a, b)))]])
def cof(i, j):
    # (i,j) cofactor of symmetric X: (-1)^(i+j) det of X with row i, col j removed
    rr = [r for r in range(3) if r != i]; cc = [c for c in range(3) if c != j]
    d = padd(pmul(xv(rr[0], cc[0]), xv(rr[1], cc[1])), pmul(xv(rr[0], cc[1]), xv(rr[1], cc[0])), -1)
    s = (-1)**(i+j)
    return {e: s*c for e, c in d.items()}
quad6 = list(combinations_with_replacement(range(6), 2))
cofs = [cof(i, j) for (i, j) in pairs]
assert rank([evec(c, quad6, 6) for c in cofs]) == 6
print("ok: the six cofactor quadrics are linearly independent")
# vanish on rank-one symmetric matrices X = v v^T: substitute the Veronese map
def subst_veronese(p):
    out = {}
    for e, c in p.items():
        q = {(0, 0, 0): Fraction(c)}
        for k, ex in enumerate(e):
            a, b = pairs[k]
            for _ in range(ex):
                q = pmul(q, mono(3, [a, b]))
        out = padd(out, q)
    return out
for c in cofs:
    assert subst_veronese(c) == {}
print("ok: every cofactor quadric vanishes on the Veronese surface (rank-one symmetric matrices)")

def hessian_rank(p, n):
    H = [[Fraction(0)]*n for _ in range(n)]
    for e, c in p.items():
        for a in range(n):
            for b in range(n):
                f = list(e)
                if f[a] == 0: continue
                k1 = f[a]; f[a] -= 1
                if f[b] == 0: continue
                k2 = f[b]; f[b] -= 1
                if sum(f) == 0:
                    H[a][b] += c*k1*k2
    return rank(H)
def qA(diag):
    out = {}
    for i in range(3):
        if diag[i]:
            out = padd(out, cof(i, i))
    return out
got = [hessian_rank(qA(d), 6) for d in [(1, 0, 0), (1, 1, 0), (1, 1, 1)]]
assert got == [3, 4, 6], got
print("ok: cofactor polars tr(adj(X)A) for A of rank 1,2,3 have quadric ranks 3,4,6 (no rank 5)")

# (2) exterior map
random.seed(1)
W = 4; V = 6
pairsW = list(combinations(range(W), 2))
def ext_matrix(Tfun):
    # columns: M in Hom(W,V) basis E_{v,w} (M e_w = e_v); rows: (pair (w,w'), output v')
    cols = []
    for v in range(V):
        for w in range(W):
            col = []
            for (a, b) in pairsW:
                for vp in range(V):
                    # Phi(M)(a,b)(vp) = T(a, M b, vp) - T(b, M a, vp)
                    val = (Tfun(a, v, vp) if b == w else 0) - (Tfun(b, v, vp) if a == w else 0)
                    col.append(val)
            cols.append(col)
    return [list(r) for r in zip(*cols)]
al = [random.randint(-5, 5) for _ in range(W)]
be = [random.randint(-5, 5) for _ in range(V)]
ga = [random.randint(-5, 5) for _ in range(V)]
r1 = rank(ext_matrix(lambda w, u, v: al[w]*be[u]*ga[v]))
assert r1 == 3, r1
print("ok: a single product alpha x beta x gamma gives exterior rank 3 (dims 24 -> 36)")
# symmetric random tensor: inclusion W -> V (first four coordinates) is in the kernel
S = {}
for t in combinations_with_replacement(range(V), 3):
    S[t] = random.randint(-9, 9)
def Ts(a, b, c): return S[tuple(sorted((a, b, c)))]
Mx = ext_matrix(Ts)
incl = [1 if (v == w) else 0 for v in range(V) for w in range(W)]
img = [sum(r[k]*incl[k] for k in range(len(incl))) for r in Mx]
assert all(x == 0 for x in img)
print("ok: the inclusion W -> V lies in the kernel for a symmetric tensor; 7 products force kernel dim >= 24-21 = 3")

# (3) monomials and weights for T(W,U,U)=0
def allowed(triple, Wset, Uset):
    for i in range(3):
        rest = [triple[j] for j in range(3) if j != i]
        if triple[i] in Wset and all(x in Uset for x in rest):
            return False
    return True
def check_case(labels, Wset, Uset, weights, expect):
    n = len(labels)
    al_ = [t for t in combinations_with_replacement(range(n), 3) if allowed(t, Wset, Uset)]
    assert sum(weights) == 0 and any(x != 0 for x in weights)
    for t in al_:
        assert sum(weights[i] for i in t) >= 0, t
    if expect is not None:
        assert expect(al_, labels), "shape"
    return al_
# dim(U cap W)=2: inputs s1 s2 a1 a2 b1 b2 ; W = s,a ; U = s,b
lab = ['s', 's', 'a', 'a', 'b', 'b']
Wset = {0, 1, 2, 3}; Uset = {0, 1, 4, 5}
al2 = [t for t in combinations_with_replacement(range(6), 3) if allowed(t, Wset, Uset)]
for t in al2:
    ks = [lab[i] for i in t]
    assert ks.count('b') == 3 or ks.count('a') >= 2, ks
print("ok: dim(U cap W)=2: allowed monomials are binary cubics in b and terms with >= 2 a-factors")
# dim 3: s1 s2 s3 a b c ; W = s,a ; U = s,b ; weights on covariables -1,-1,-1,1,0,2
lab = ['s', 's', 's', 'a', 'b', 'c']
def shape3(al_, labels):
    for t in al_:
        ks = [labels[i] for i in t]
        if 'c' in ks: continue
        if ks == ['b', 'b', 'b']: continue
        if ks.count('a') >= 2: continue
        return False
    return True
check_case(lab, {0, 1, 2, 3}, {0, 1, 2, 4}, [-1, -1, -1, 1, 0, 2], shape3)
print("ok: dim(U cap W)=3: F = k b^3 + a^2 m + c Q and weights (-1,-1,-1,1,0,2) are >= 0 on all monomials")
lab = ['s', 's', 's', 's', 'c', 'c']
def shape4(al_, labels):
    return all('c' in [labels[i] for i in t] for t in al_)
check_case(lab, {0, 1, 2, 3}, {0, 1, 2, 3}, [-1, -1, -1, -1, 2, 2], shape4)
print("ok: U = W: every monomial contains a complementary covariable; weights (-1,-1,-1,-1,2,2) >= 0")
print("ALL ASSERTIONS HOLD")
