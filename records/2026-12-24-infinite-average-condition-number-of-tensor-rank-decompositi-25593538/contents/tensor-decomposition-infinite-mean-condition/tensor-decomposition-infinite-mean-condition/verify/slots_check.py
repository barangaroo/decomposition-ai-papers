"""Exact checks of finite steps and instances for Sections 7-9 (version 2).

1. Lemma 19 (triple transfer) and the pair transfer of Lemma 7: the subspaces X_iota at t = 0
   have the stated dimensions, and at a nonzero rational t the columns of the group span a space
   of dimension (n+b) times the number of labels.
2. Proposition 17: the slot configuration has dim W = D-1 for 3x3x3x3 at rank 6 (s = 2) and
   2x5x5x5 at rank 8 (s = 4); Proposition 18: the triple configuration has dim W = D-1 for
   8x6x6 at rank 11; Lemma 16(b): a configuration of 4x4x4x4 at rank 12 with one pair and one
   triple transfer has dim W = D-1 at t = 1/5.
3. The local columns of a two-dimensional block in the proof of Theorem 21: the special corner
   (seven of eight coordinates), the local dimension k(b+2) - 1 - w, and the transfer of w
   directions from a group to another block.

Ranks are computed modulo the prime 2^31 - 1 with integer points; a full rank modulo a prime
gives a nonzero integer minor.  Rational parameters t are reduced modulo the prime.  These are
checks of instances and of finite steps.  They do not check the proofs of Lemma 16 to
Theorem 21.  Standard library only.
"""
import hashlib
from itertools import product

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")

PR = 2147483647


def inv(x):
    return pow(x % PR, PR - 2, PR)


def rank(rows):
    """Rank modulo PR by elimination on the first nonzero coordinate."""
    basis = {}
    r = 0
    for v in rows:
        v = [x % PR for x in v]
        while True:
            piv = next((i for i, x in enumerate(v) if x), None)
            if piv is None:
                break
            if piv not in basis:
                c = inv(v[piv])
                basis[piv] = [x * c % PR for x in v]
                r += 1
                break
            w, c = basis[piv], v[piv]
            v = [(x - c * y) % PR for x, y in zip(v, w)]
    return r


def kron(*vs):
    out = [1]
    for v in vs:
        out = [x * y % PR for x in out for y in v]
    return out


def unit(n, i):
    v = [0] * n
    v[i] = 1
    return v


def add(*vs):
    return [sum(xs) % PR for xs in zip(*vs)]


def scale(c, v):
    return [c * x % PR for x in v]


class Stream:
    """Deterministic small integers from SHAKE128 on a label."""

    def __init__(self, label):
        self.buf = hashlib.shake_128(label.encode()).digest(1 << 16)
        self.i = 0

    def small(self):
        x = self.buf[self.i] % 7 - 3
        self.i += 1
        return x

    def vec(self, n):
        return [self.small() for _ in range(n)]


# ------------------------------------------------------------------ rank-one geometry
def star(factors):
    """Spanning vectors of the affine tangent space at the rank-one tensor of `factors`."""
    out = [kron(*factors)]
    for k, w in enumerate(factors):
        for i in range(len(w)):
            fs = list(factors)
            fs[k] = unit(len(w), i)
            out.append(kron(*fs))
    return out


def boundary_space(A, P, v, ordinary):
    """Spanning vectors of W(P, v; P_3, ..., P_r) for P = alpha x y (y given by the factor list
    `P[1]`), velocity v = (alpha_c, u) and ordinary labels (alpha_j, factors_j); A = dim of the
    first factor.  Uses the formulas of Section 4: W contains A x <y, y'>, alpha_a x T_y, the
    coupled vectors alpha_c x Dy(z) + alpha_a x D^2y(u,z), and A x y_j + alpha_j x T_{y_j}."""
    alpha_a, ys = P
    alpha_c, us = v
    rows = []
    y = kron(*ys)
    dy_u = add(*[kron(*[us[k] if k == l else ys[k] for k in range(len(ys))]) for l in range(len(ys))])
    for i in range(A):
        rows.append(kron(unit(A, i), y))
        rows.append(kron(unit(A, i), dy_u))
    rows += [kron(alpha_a, s) for s in star(ys)]
    for l in range(len(ys)):
        for i in range(len(ys[l])):
            z = unit(len(ys[l]), i)
            dyz = kron(*[z if k == l else ys[k] for k in range(len(ys))])
            d2 = [0] * len(y)
            for k in range(len(ys)):
                if k == l:
                    continue
                d2 = add(d2, kron(*[us[m] if m == k else (z if m == l else ys[m]) for m in range(len(ys))]))
            rows.append(add(kron(alpha_c, dyz), kron(alpha_a, d2)))
    for alpha, fs in ordinary:
        yj = kron(*fs)
        for i in range(A):
            rows.append(kron(unit(A, i), yj))
        rows += [kron(alpha, s) for s in star(fs)]
    return rows


def check_full(A, sizes, P, v, ordinary, label):
    D = (len(ordinary) + 2) * (A + sum(x - 1 for x in sizes))
    rk = rank(boundary_space(A, P, v, ordinary))
    assert rk == D - 1, (label, rk, D - 1)
    return rk


def general_point(st, sizes):
    return [st.vec(x) for x in sizes]


# ------------------------------------------------------------------ 1. transfer gadgets
def triple_gadget(n=4, sizes=(3, 3, 3), t=None):
    """Lemma 19 in A = C^n, Y = Segre of `sizes` (three factors, basis points)."""
    b = sum(x - 1 for x in sizes)
    p = {}
    for bits in product((0, 1), repeat=3):
        p[bits] = [unit(sizes[k], bits[k]) for k in range(3)]
    centers = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    T = [star(p[c]) for c in centers]
    # X spaces at t = 0
    Xd = rank(T[0] + T[1] + T[2])
    Xr = rank([kron(*p[c]) for c in centers + [(0, 0, 0), (1, 1, 0), (0, 1, 1)]])
    Xs = rank([kron(*p[c]) for c in centers + [(0, 0, 0), (1, 0, 1)]])
    assert (Xd, Xr, Xs) == (3 * b - 2, 6, 5)
    assert Xd + Xr + Xs + 3 * (n - 3) == 3 * (n + b)
    # at a nonzero t the three labels span dimension 3(n+b) in A x B
    tt = 3 * inv(7) % PR if t is None else t
    d, r_, s_ = unit(n, 0), unit(n, 1), unit(n, 2)
    coeffs = [d, add(d, scale(tt, r_)), add(d, scale(tt * tt, s_))]
    rows = []
    for c, Tc, cen in zip(coeffs, T, centers):
        rows += [kron(unit(n, i), kron(*p[cen])) for i in range(n)]
        rows += [kron(c, x) for x in Tc]
    return rank(rows), 3 * (n + b), (Xd, Xr, Xs)


def pair_gadget(n=3, sizes=(3, 3, 3)):
    b = sum(x - 1 for x in sizes)
    rest = [unit(x, 0) for x in sizes[2:]]
    p = {(i, j): [unit(sizes[0], i), unit(sizes[1], j)] + rest for i in (0, 1) for j in (0, 1)}
    T0, T1 = star(p[0, 0]), star(p[1, 1])
    Xd = rank(T0 + T1)
    Xr = rank([kron(*p[k]) for k in p])
    assert (Xd, Xr) == (2 * b, 4) and Xd + Xr + 2 * (n - 2) == 2 * (n + b)
    tt = 5 * inv(11) % PR
    d, r_ = unit(n, 0), unit(n, 1)
    rows = []
    for c, Tc, cen in ((d, T0, (0, 0)), (add(d, scale(tt, r_)), T1, (1, 1))):
        rows += [kron(unit(n, i), kron(*p[cen])) for i in range(n)]
        rows += [kron(c, x) for x in Tc]
    return rank(rows), 2 * (n + b)


# ------------------------------------------------------------------ 2. instances
def prop17_instance(n, sizes, r, label):
    """Slots e_1..e_n, at most s = ceil(r/n) labels per slot, a in slot 0 and c in slot 1."""
    st = Stream(label)
    slots = [i % n for i in range(r)]          # label 0 = a, label 1 = c, then ordinary
    assert slots[0] != slots[1] and max(slots.count(i) for i in range(n)) == -(-r // n)
    ys, us = general_point(st, sizes), general_point(st, sizes)
    ordinary = [(unit(n, slots[j]), general_point(st, sizes)) for j in range(2, r)]
    return check_full(n, sizes, (unit(n, slots[0]), ys), (unit(n, slots[1]), us), ordinary, label)


def prop18_instance(label="prop18 8x6x6 r=11"):
    n, sizes, r = 8, (6, 6), 11
    st = Stream(label)
    ys, us = general_point(st, sizes), general_point(st, sizes)
    ordinary = []
    for blk in range(3):                       # blocks <e_{2+2blk}, e_{3+2blk}>
        e, f = unit(n, 2 + 2 * blk), unit(n, 3 + 2 * blk)
        for coef in (e, f, add(e, f)):
            ordinary.append((coef, general_point(st, sizes)))
    assert len(ordinary) == r - 2 and r - n == 3 and 3 * 3 <= r - 2 and 3 * 3 >= r - 3
    return check_full(n, sizes, (unit(n, 0), ys), (unit(n, 1), us), ordinary, label)


def transfer_instance(label="lemma16b 4x4x4x4 r=12"):
    """One triple (donor slot 2, receivers 3 and 1) and one pair (donor 3, receiver 0)."""
    n, sizes, r = 4, (4, 4, 4), 12
    st = Stream(label)
    tt = inv(5)

    def translate(fs, g):
        return [[sum(g[k][i][j] * f[j] for j in range(len(f))) % PR for i in range(len(f))]
                for k, f in enumerate(fs)]

    def rand_g():
        return [[st.vec(x) for _ in range(x)] for x in sizes]

    ordinary = []
    g = rand_g()
    e = lambda i: unit(n, i)
    for bits, coef in (((1, 0, 0), e(2)), ((0, 1, 0), add(e(2), scale(tt, e(3)))),
                       ((0, 0, 1), add(e(2), scale(tt * tt, e(1))))):
        ordinary.append((coef, translate([unit(4, x) for x in bits], g)))
    g = rand_g()
    for bits, coef in (((0, 0, 0), e(3)), ((1, 1, 0), add(e(3), scale(tt, e(0))))):
        ordinary.append((coef, translate([unit(4, x) for x in bits], g)))
    for j in range(r - 2 - 5):                 # single labels spread over the slots
        ordinary.append((e(j % n), general_point(st, sizes)))
    ys, us = general_point(st, sizes), general_point(st, sizes)
    return check_full(n, sizes, (e(0), ys), (e(1), us), ordinary, label)


# ------------------------------------------------------------------ 3. matrix blocks
def mat(p, q, i, j):
    return [1 if (a == i and c == j) else 0 for a in range(p) for c in range(q)]


def matrix_star(p, q, i, j):
    return [mat(p, q, i, c) for c in range(q)] + [mat(p, q, a, j) for a in range(p) if a != i]


def special_corner():
    """U = <e,f>, y = E11, u = (e_2, f_2): columns in the 2x2 corner span 7 of 8 coordinates."""
    p = q = 4
    e, f = [1, 0], [0, 1]
    y, y1 = mat(p, q, 0, 0), add(mat(p, q, 0, 1), mat(p, q, 1, 0))
    rows = [kron(c, m) for c in (e, f) for m in (y, y1)]
    rows += [kron(e, m) for m in matrix_star(p, q, 0, 0)]
    for i in range(p):                         # base variation in the first factor
        rows.append(add(kron(f, mat(p, q, i, 0)), kron(e, mat(p, q, i, 1))))
    for j in range(q):                         # base variation in the second factor
        rows.append(add(kron(f, mat(p, q, 0, j)), kron(e, mat(p, q, 1, j))))
    corner = [(a, c) for a in (0, 1) for c in (0, 1)]
    proj = [[row[s * p * q + a * q + c] for s in (0, 1) for a, c in corner] for row in rows]
    rk = rank(proj)
    missing = [0] * 8
    missing[1 * 4 + 3] = 1                     # f x E22
    assert rk == 7 and rank(proj + [missing]) == 8
    return rk


def block_local(p=10, q=10, k=6, group=(3, 4, 5), other_block=True, ungrouped_line=None):
    """Local columns of the special block (indices 0,1 special, 2..k-1 ordinary, `group`
    sharing one coefficient line): dimension k(b+2) - 1 - w.  With other_block, the group's
    coefficients are a + eps b_j with b_j in a second block, and the rank rises by w."""
    st = Stream("block %d %d %d" % (p, q, k))
    b = p + q - 2
    g = len(group)
    w = g * (g - 1)
    na = 4 if other_block else 2
    e, f = unit(na, 0), unit(na, 1)
    a_group = [2, -3]                          # a line different from e and from the others
    eps = 2 * inv(13) % PR

    def coef(j, with_eps):
        if j in group:
            base = a_group + [0] * (na - 2)
            if with_eps:
                bj = [0, 0] + [st.small() or 1, st.small() or 1]
                return add(base, scale(eps, bj))
            return base
        if ungrouped_line is not None:
            return list(ungrouped_line) + [0] * (na - 2)
        return [1, 10 + j] + [0] * (na - 2)    # pairwise nonproportional, not on the line of e

    def columns(with_eps):
        rows = []
        y, y1 = mat(p, q, 0, 0), add(mat(p, q, 0, 1), mat(p, q, 1, 0))
        U = [unit(na, i) for i in range(na)]      # A x <y, y', centers> for the whole of A
        rows += [kron(c, m) for c in U for m in (y, y1)]
        rows += [kron(e, m) for m in matrix_star(p, q, 0, 0)]
        for i in range(p):
            rows.append(add(kron(f, mat(p, q, i, 0)), kron(e, mat(p, q, i, 1))))
        for j in range(q):
            rows.append(add(kron(f, mat(p, q, 0, j)), kron(e, mat(p, q, 1, j))))
        for j in range(2, k):
            rows += [kron(c, mat(p, q, j, j)) for c in U]
            cj = coef(j, with_eps)
            rows += [kron(cj, m) for m in matrix_star(p, q, j, j)]
        return rows

    base = rank(columns(False))
    local = base - (na - 2) * k                # the second block holds only U' x <y, y', centers>
    assert local == k * (b + 2) - 1 - w, (local, k * (b + 2) - 1 - w)
    if not other_block:
        return local, None
    moved = rank(columns(True))
    assert moved == base + w, (moved, base + w)
    return local, moved - (na - 2) * k


def main():
    tg, tg_expect, X = triple_gadget()
    assert tg == tg_expect
    tg5, tg5_expect, _ = triple_gadget(n=5, sizes=(3, 4, 3))
    assert tg5 == tg5_expect
    pg, pg_expect = pair_gadget()
    assert pg == pg_expect
    r1 = prop17_instance(3, (3, 3, 3), 6, "prop17 3x3x3x3 r=6")
    r2 = prop17_instance(2, (5, 5, 5), 8, "prop17 2x5x5x5 r=8")
    r3 = prop18_instance()
    r4 = transfer_instance()
    sc = special_corner()
    bl, bm = block_local()
    print("Lemma 19: X dimensions (3b-2, 6, 5) = %s; group rank %d = 3(n+b) at t = 3/7" % (X, tg))
    print("pair transfer: group rank %d = 2(n+b) at t = 5/11" % pg)
    print("Proposition 17: dim W = D-1 = %d (3x3x3x3, r=6) and %d (2x5x5x5, r=8)" % (r1, r2))
    print("Proposition 18: dim W = D-1 = %d (8x6x6, r=11)" % r3)
    print("Lemma 16(b): dim W = D-1 = %d with a pair and a triple (4x4x4x4, r=12, t=1/5)" % r4)
    print("Theorem 21 blocks: special corner rank %d of 8; local rank %d = k(b+2)-1-w; "
          "with transfer %d = local + w" % (sc, bl, bm))
    print("finite steps and instances of Sections 7-9 checked (rank modulo 2^31-1)")


if __name__ == "__main__":
    main()
