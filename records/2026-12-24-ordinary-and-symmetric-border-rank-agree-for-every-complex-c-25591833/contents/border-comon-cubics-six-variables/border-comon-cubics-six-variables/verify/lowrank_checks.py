#!/usr/bin/env python3
"""Exact checks for the section on minimal border rank, the first rank above it,
and five variables.  Pure Python 3 standard library; exact rational arithmetic
(fractions.Fraction) and exact integer arithmetic.  Every printed 'ok' line is
printed only after the corresponding assertion has succeeded.  Exit code 0 means
every assertion held; any failure raises AssertionError (exit code 1).

Checks:
 1. Five-term Perazzo degeneration: the relation sum c_i L_i^3 = 0 with all c_i
    nonzero, linear forms H_i with 3 sum c_i L_i^2 H_i = P, and the expansion
    sum (c_i/eps)(L_i+eps H_i)^3 = P + O(eps).
 2. Four-square construction for the four-coefficient seven-variable normal form:
    for the pencil <Y1^2-Y3^2, Y2^2-Y3^2> the squares of the four base points are
    independent and apolar to the pencil.
 3. Eight-cube construction for X_1Q_1+...+X_5Q_5+H(a,b,c): the squares l(i)^2,
    l(s)=a+s b+s^2 c, i=0..7, span a five-dimensional space W; W times linear forms
    in a,b,c spans all ten ternary cubics; sum_i (-1)^i C(7,i) l(i)^3 = 0; and an
    explicit eight-cube degeneration of a random member of the family.
 4. Ottaviani's operator: for the exterior map K_T: Hom(V,L2V) -> Hom(L2V,V)
    (dim V = 5), a single product a(x)b(x)c has rank 6; the universal subspace
    {w -> v ^ w} lies in the kernel for symmetric T; a random integer cubic has
    rank 45 modulo a prime (illustration of genericity, not used in a proof).
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import sys
import random
from fractions import Fraction
from itertools import combinations, permutations
from math import comb


def ok(msg):
    print("ok:", msg)


# ---------- polynomials as dict: exponent tuple -> Fraction ----------
def padd(p, q, c=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + c * v
        if r[k] == 0:
            del r[k]
    return r


def pmul(p, q):
    r = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            r[k] = r.get(k, 0) + v1 * v2
            if r[k] == 0:
                del r[k]
    return r


def pscale(p, c):
    return {k: c * v for k, v in p.items() if c * v != 0}


def lin(coeffs):
    n = len(coeffs)
    p = {}
    for i, c in enumerate(coeffs):
        if c != 0:
            e = [0] * n
            e[i] = 1
            p[tuple(e)] = Fraction(c)
    return p


def ppow(p, k, n):
    r = {tuple([0] * n): Fraction(1)}
    for _ in range(k):
        r = pmul(r, p)
    return r


# ---------- exact linear algebra ----------
def rank_frac(rows):
    m = [[Fraction(x) for x in r] for r in rows]
    rk = 0
    ncols = len(m[0]) if m else 0
    for c in range(ncols):
        piv = None
        for i in range(rk, len(m)):
            if m[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for i in range(len(m)):
            if i != rk and m[i][c] != 0:
                f = m[i][c] / m[rk][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
        rk += 1
    return rk


def rank_mod(rows, p):
    m = [[x % p for x in r] for r in rows]
    rk = 0
    ncols = len(m[0]) if m else 0
    for c in range(ncols):
        piv = None
        for i in range(rk, len(m)):
            if m[i][c]:
                piv = i
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = pow(m[rk][c], p - 2, p)
        m[rk] = [(x * inv) % p for x in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][c]:
                f = m[i][c]
                m[i] = [(a - f * b) % p for a, b in zip(m[i], m[rk])]
        rk += 1
    return rk


def solve_frac(A, b):
    """Solve A x = b exactly (A square or overdetermined consistent); return x."""
    n = len(A[0])
    M = [[Fraction(x) for x in r] + [Fraction(bb)] for r, bb in zip(A, b)]
    rk = 0
    piv_cols = []
    for c in range(n):
        piv = None
        for i in range(rk, len(M)):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        f0 = M[rk][c]
        M[rk] = [x / f0 for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * bb for a, bb in zip(M[i], M[rk])]
        piv_cols.append(c)
        rk += 1
    for i in range(rk, len(M)):
        assert M[i][n] == 0, "inconsistent system"
    x = [Fraction(0)] * n
    for i, c in enumerate(piv_cols):
        x[c] = M[i][n]
    return x


def monomials(nvars, deg):
    if nvars == 1:
        return [(deg,)]
    out = []
    for i in range(deg, -1, -1):
        for rest in monomials(nvars - 1, deg - i):
            out.append((i,) + rest)
    return out


def coeff_vector(p, mons):
    return [p.get(m, Fraction(0)) for m in mons]


# ============ 1. five-term Perazzo degeneration ============
def check_perazzo():
    # variables: x,y,z,u,v  (indices 0..4)
    n = 5
    slopes = [(1, 0), (0, 1), (1, 1), (1, 2), (1, -1)]  # L = alpha u + beta v
    L = [lin([0, 0, 0, a, b]) for a, b in slopes]
    cubes = [ppow(l, 3, n) for l in L]
    mons3 = monomials(n, 3)
    # relation sum c_i L_i^3 = 0: nullspace of 4x5 system in binary cubic coefficients
    rows = [[cubes[i].get(m, 0) for i in range(5)] for m in mons3]
    assert rank_frac(rows) == 4
    # c = (-3, 6, 3, -1, 1) as stated
    c = [Fraction(-3), Fraction(6), Fraction(3), Fraction(-1), Fraction(1)]
    tot = {}
    for ci, cu in zip(c, cubes):
        tot = padd(tot, cu, ci)
    assert tot == {}
    assert all(ci != 0 for ci in c)
    ok("five binary cubes u,v,u+v,u+2v,u-v satisfy the unique relation c=(-3,6,3,-1,1), all c_i nonzero")
    # H_i linear in x,y,z with 3 sum c_i L_i^2 H_i = P = x u^2 + y u v + z v^2
    x, y, z, u, v = (lin([1 if j == i else 0 for j in range(5)]) for i in range(5))
    P = padd(padd(pmul(x, pmul(u, u)), pmul(y, pmul(u, v))), pmul(z, pmul(v, v)))
    sq = [pmul(l, l) for l in L]
    bq = [(2, 0), (1, 1), (0, 2)]  # u^2, uv, v^2 exponents in (u,v)
    def binc(p, e):
        return p.get((0, 0, 0) + e, Fraction(0))
    A = [[binc(sq[i], e) for i in range(5)] for e in bq]
    # express u^2, uv, v^2 as combos of L_i^2 (choose a solution)
    combos = []
    for target in bq:
        b = [Fraction(1) if e == target else Fraction(0) for e in bq]
        combos.append(solve_frac(A, b))
    H = []
    for i in range(5):
        hi = padd(padd(pscale(x, combos[0][i]), pscale(y, combos[1][i])), pscale(z, combos[2][i]))
        H.append(pscale(hi, Fraction(1, 3) / c[i]))
    S = {}
    for i in range(5):
        S = padd(S, pmul(pscale(sq[i], 3 * c[i]), H[i]))
    assert S == P
    ok("linear forms H_i in x,y,z with 3 sum c_i L_i^2 H_i = x u^2 + y u v + z v^2 found exactly")
    # expansion in eps: use extra variable e (index 5)
    n2 = 6
    def ext(p):
        return {k + (0,): v for k, v in p.items()}
    epsv = lin([0, 0, 0, 0, 0, 1])
    total = {}
    for i in range(5):
        t = padd(ext(L[i]), pmul(epsv, ext(H[i])))
        total = padd(total, pscale(ppow(t, 3, n2), c[i]))
    # total = sum c_i (L_i + e H_i)^3 ; coefficient of e^0 must vanish, of e^1 equals P
    e0 = {k: v for k, v in total.items() if k[5] == 0}
    e1 = {k[:5]: v for k, v in total.items() if k[5] == 1}
    assert e0 == {}
    assert e1 == P
    ok("sum (c_i/eps)(L_i+eps H_i)^3 = P + O(eps) exactly (eps^0 term zero, eps^1 term P)")


# ============ 2. four squares for the pencil <Y1^2-Y3^2, Y2^2-Y3^2> ============
def check_four_squares():
    pts = [(1, 1, 1), (1, -1, 1), (-1, 1, 1), (-1, -1, 1)]
    n = 3
    mons2 = monomials(n, 2)
    sqs = [pmul(lin(p), lin(p)) for p in pts]
    assert rank_frac([coeff_vector(s, mons2) for s in sqs]) == 4
    # apolarity of l^2 with a conic q in the dual variables is q(l)
    for p in pts:
        a, b, cc = p
        assert a * a - cc * cc == 0 and b * b - cc * cc == 0
    ok("squares of the four base points (+-1,+-1,1) are independent and apolar to the pencil")


# ============ 3. eight cubes for X_1Q_1+...+X_5Q_5+H(a,b,c) ============
def check_eight():
    n = 3  # a,b,c
    mons2 = monomials(n, 2)
    mons3 = monomials(n, 3)
    l = lambda s: lin([1, s, s * s])
    sqs = [pmul(l(i), l(i)) for i in range(8)]
    assert rank_frac([coeff_vector(q, mons2) for q in sqs]) == 5
    ok("the eight squares l(i)^2, i=0..7, span a five-dimensional space W")
    prods = [pmul(q, lin(e)) for q in sqs for e in ([1, 0, 0], [0, 1, 0], [0, 0, 1])]
    assert rank_frac([coeff_vector(p, mons3) for p in prods]) == 10
    ok("W times linear forms in a,b,c spans all 10 ternary cubics")
    w = [Fraction((-1) ** i * comb(7, i)) for i in range(8)]
    tot = {}
    for i in range(8):
        tot = padd(tot, pscale(ppow(l(i), 3, n), w[i]))
    assert tot == {}
    ok("sum_i (-1)^i C(7,i) l(i)^3 = 0 (seventh finite difference of a degree-6 curve)")
    # explicit degeneration for a random member: 8 variables X1..X5,a,b,c
    random.seed(20261205)
    N = 8
    def emb(p):  # embed ternary poly in a,b,c into 8 vars (positions 5,6,7)
        return {(0, 0, 0, 0, 0) + k: v for k, v in p.items()}
    Wbasis = [emb(q) for q in sqs[:5]]
    # random F = sum X_i Q_i + H with Q_i in W (5 random combos), H random cubic
    F = {}
    for i in range(5):
        Qi = {}
        for q in Wbasis:
            Qi = padd(Qi, q, Fraction(random.randint(-5, 5)))
        Xi = lin([1 if j == i else 0 for j in range(N)])
        F = padd(F, pmul(Xi, Qi))
    for m in mons3:
        F = padd(F, {(0, 0, 0, 0, 0) + m: Fraction(random.randint(-5, 5))})
    # find linear forms M_i in 8 vars with F = sum_i l(i)^2 M_i  (solve linear system)
    mons8 = monomials(N, 3)
    unknowns = []  # (i, var)
    cols = []
    for i in range(8):
        for vv in range(N):
            unknowns.append((i, vv))
            e = [0] * N
            e[vv] = 1
            cols.append(pmul(emb(sqs[i]), lin(e)))
    A = [[col.get(m, Fraction(0)) for col in cols] for m in mons8]
    b = [F.get(m, Fraction(0)) for m in mons8]
    sol = solve_frac(A, b)
    M = [[Fraction(0)] * N for _ in range(8)]
    for (i, vv), val in zip(unknowns, sol):
        M[i][vv] = val
    chk = {}
    for i in range(8):
        chk = padd(chk, pmul(emb(sqs[i]), lin(M[i])))
    assert chk == F
    # L_i = M_i / (3 w_i); sum w_i (l(i) + eps L_i)^3 = eps*F + O(eps^2)
    NE = N + 1
    def ext(p):
        return {k + (0,): v for k, v in p.items()}
    epsv = lin([0] * N + [1])
    total = {}
    for i in range(8):
        Li = [x / (3 * w[i]) for x in M[i]]
        t = padd(ext(emb(l(i))), pmul(epsv, ext(lin(Li))))
        total = padd(total, pscale(ppow(t, 3, NE), w[i]))
    e0 = {k: v for k, v in total.items() if k[N] == 0}
    e1 = {k[:N]: v for k, v in total.items() if k[N] == 1}
    assert e0 == {} and e1 == F
    ok("explicit eight-cube degeneration (1/eps) sum w_i (l(i)+eps L_i)^3 -> F for a random member")


# ============ 4. Ottaviani's exterior operator in five variables ============
def check_ottaviani():
    n = 5
    pairs = list(combinations(range(n), 2))  # basis of L2V (10)
    # domain Hom(V, L2V): basis (j, pair) meaning e_j^* (x) e_pair  (50)
    dom = [(j, pr) for j in range(n) for pr in pairs]
    # target Hom(L2V, V): (pair, k)  (50)
    tgt = [(pr, k) for pr in pairs for k in range(n)]
    tidx = {t: i for i, t in enumerate(tgt)}

    def wedge_sign(idx):
        # sign of sorting idx (distinct) -> 0 if repeated
        if len(set(idx)) < len(idx):
            return 0
        s = 1
        idx = list(idx)
        for i in range(len(idx)):
            for j in range(i + 1, len(idx)):
                if idx[i] > idx[j]:
                    s = -s
        return s

    def K_product(a, b, c, mod=None):
        # K_{a(x)b(x)c}(M)(v1^v2) = vol(M(a) ^ b ^ v1 ^ v2) c
        mat = [[0] * len(dom) for _ in range(len(tgt))]
        for di, (j, pr) in enumerate(dom):
            if a[j] == 0:
                continue
            # M = e_j^* (x) e_pr ; M(a) = a_j e_pr
            for kb in range(n):
                if b[kb] == 0:
                    continue
                for qr in pairs:
                    sgn = wedge_sign(pr + (kb,) + qr)
                    if sgn == 0:
                        continue
                    val = a[j] * b[kb] * sgn
                    for kc in range(n):
                        if c[kc]:
                            mat[tidx[(qr, kc)]][di] += val * c[kc]
        if mod:
            mat = [[x % mod for x in r] for r in mat]
        return mat

    random.seed(5)
    a = [random.randint(-4, 4) for _ in range(n)]
    b = [random.randint(-4, 4) for _ in range(n)]
    c = [random.randint(-4, 4) for _ in range(n)]
    assert any(a) and any(b) and any(c)
    assert rank_frac(K_product(a, b, c)) == 6
    ok("the exterior operator of a single product a(x)b(x)c in five variables has rank 6")
    # symmetric tensor of a random integer cubic: sum over monomials of symmetrized products
    p = 1000003
    total = [[0] * len(dom) for _ in range(len(tgt))]
    basis = [[1 if i == k else 0 for i in range(n)] for k in range(n)]
    sym = {}
    for i in range(n):
        for j in range(i, n):
            for k in range(j, n):
                sym[(i, j, k)] = random.randint(-9, 9)
    for (i, j, k), coef in sym.items():
        # symmetric tensor entry coef at all permutations (tensor T with T_ijk = coef)
        for perm in set(permutations((i, j, k))):
            mat = K_product(basis[perm[0]], basis[perm[1]], basis[perm[2]])
            for r in range(len(tgt)):
                for cc in range(len(dom)):
                    if mat[r][cc]:
                        total[r][cc] = (total[r][cc] + coef * mat[r][cc]) % p
    # universal kernel: M_v(w) = v ^ w, i.e. M = sum_j e_j^* (x) (v ^ e_j)
    for vk in range(n):
        vec = [0] * len(dom)
        for j in range(n):
            if j == vk:
                continue
            pr = tuple(sorted((vk, j)))
            sgn = 1 if (vk, j) == pr else -1
            vec[dom.index((j, pr))] = sgn
        img = [sum(total[r][cc] * vec[cc] for cc in range(len(dom))) % p for r in range(len(tgt))]
        assert all(x == 0 for x in img)
    ok("for a symmetric tensor the five maps w -> v ^ w lie in the kernel of the exterior operator")
    assert rank_mod(total, p) == 45
    ok("a random integer quinary cubic gives rank 45 modulo 1000003 (illustration only)")


def main():
    check_perazzo()
    check_four_squares()
    check_eight()
    check_ottaviani()
    print("ALL ASSERTIONS HOLD")


if __name__ == "__main__":
    main()
