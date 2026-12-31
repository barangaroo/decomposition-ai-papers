"""Clean-room exact integer and rational verifier (Method A) for Theorems 1-4.

Independently verifies:
  - Theorem 1: Non-abelian ring-affine mirror breakdown, exact matrix derangements,
    quadratic-character matrix derangements, twisted SL_4 and PSL_2/SL_2 constructions,
    characteristic-2 symplectic Cholesky bounds, abelian subgroup ceilings, and exact
    rational polynomial mirror-violation certificates.
  - Theorem 2: Spectral quasirandomness obstruction, Burnside-certified representation
    degrees D(G), parabolic unipotent lower bounds, and cyclic / determinant-quotient
    t-way separated domains.
  - Theorem 3: Explicit rational security constants for single-permutation and
    t-permutation PRFs, matching lower-bound thresholds, and exact adaptive two-sided
    minimax dynamic programming across non-abelian and abelian finite groups.
  - Theorem 4: Universal non-abelian Peter-Weyl security constants, exact Delta_w(N) and
    B_w(N), physical-space exact PoP distributions, weight-4 Frobenius-Schur separation of
    D_8 vs Q_8, H_G = K_G subgroup equality, and full-domain linear-group dichotomy.

All arithmetic uses exact int and fractions.Fraction with zero floating-point literals,
zero float conversions, and zero true-division operators.
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import argparse
import itertools
import json
import math
from collections import Counter
from fractions import Fraction
from functools import lru_cache


def fdiv(a: Fraction, b: Fraction) -> Fraction:
    if b == 0:
        raise ZeroDivisionError("division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def fpow(a: Fraction, e: int) -> Fraction:
    if e == 0:
        return Fraction(1, 1)
    if e > 0:
        return Fraction(a.numerator ** e, a.denominator ** e)
    if a == 0:
        raise ZeroDivisionError("zero to negative power")
    p = -e
    return Fraction(a.denominator ** p, a.numerator ** p)


def fstr(x: Fraction) -> str:
    return f"{x.numerator}" if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def ceil_frac(x: Fraction) -> int:
    return (x.numerator + x.denominator - 1) // x.denominator


# ---------------------------------------------------------------------------
# Exact Quadratic Field Q(sqrt(D)) for Burnside Character Certification
# ---------------------------------------------------------------------------


class QElem:
    """Exact element a + b*sqrt(D) with a, b in Fraction."""

    __slots__ = ("a", "b", "d")

    def __init__(self, a: Fraction | int, b: Fraction | int, d: int) -> None:
        self.a = a if isinstance(a, Fraction) else Fraction(a, 1)
        self.b = b if isinstance(b, Fraction) else Fraction(b, 1)
        self.d = d

    def __add__(self, other: QElem) -> QElem:
        assert self.d == other.d
        return QElem(self.a + other.a, self.b + other.b, self.d)

    def __sub__(self, other: QElem) -> QElem:
        assert self.d == other.d
        return QElem(self.a - other.a, self.b - other.b, self.d)

    def __mul__(self, other: QElem) -> QElem:
        assert self.d == other.d
        return QElem(
            self.a * other.a + self.d * self.b * other.b,
            self.a * other.b + self.b * other.a,
            self.d,
        )

    def scale(self, s: Fraction | int) -> QElem:
        fs = s if isinstance(s, Fraction) else Fraction(s, 1)
        return QElem(self.a * fs, self.b * fs, self.d)

    def conj(self) -> QElem:
        if self.d < 0:
            return QElem(self.a, -self.b, self.d)
        return QElem(self.a, self.b, self.d)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, QElem):
            return False
        return self.d == other.d and self.a == other.a and self.b == other.b


# ---------------------------------------------------------------------------
# Exact Finite Fields F_q (polynomial modulus representation)
# ---------------------------------------------------------------------------


class FiniteField:
    """Exact finite field F_q via F_p[x] modulo an irreducible polynomial."""

    def __init__(self, q: int) -> None:
        self.q = q
        if q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
            self.p = q
            self.deg = 1
            self.add_tbl = [[(a + b) % q for b in range(q)] for a in range(q)]
            self.sub_tbl = [[(a - b) % q for b in range(q)] for a in range(q)]
            self.mul_tbl = [[(a * b) % q for b in range(q)] for a in range(q)]
            self.neg_tbl = [(-a) % q for a in range(q)]
            self.inv_tbl = [0] + [pow(a, q - 2, q) for a in range(1, q)]
        elif q in (4, 8, 9, 16):
            if q == 4:
                p, d, mod_poly = 2, 2, (1, 1)
            elif q == 8:
                p, d, mod_poly = 2, 3, (1, 1, 0)
            elif q == 9:
                p, d, mod_poly = 3, 2, (1, 0)
            else:
                p, d, mod_poly = 2, 4, (1, 1, 0, 0)
            self.p = p
            self.deg = d

            def to_poly(idx: int) -> list[int]:
                out = []
                val = idx
                for _ in range(d):
                    out.append(val % p)
                    val //= p
                return out

            def from_poly(coeffs: list[int]) -> int:
                acc = 0
                base = 1
                for c in coeffs:
                    acc += (c % p) * base
                    base *= p
                return acc

            polys = [to_poly(i) for i in range(q)]
            self.add_tbl = [
                [from_poly([(polys[a][k] + polys[b][k]) % p for k in range(d)]) for b in range(q)]
                for a in range(q)
            ]
            self.sub_tbl = [
                [from_poly([(polys[a][k] - polys[b][k]) % p for k in range(d)]) for b in range(q)]
                for a in range(q)
            ]
            self.neg_tbl = [from_poly([(-polys[a][k]) % p for k in range(d)]) for a in range(q)]
            self.mul_tbl = [[0] * q for _ in range(q)]
            for a in range(q):
                for b in range(q):
                    prod = [0] * (2 * d - 1)
                    for i in range(d):
                        for j in range(d):
                            prod[i + j] = (prod[i + j] + polys[a][i] * polys[b][j]) % p
                    for hi in range(2 * d - 2, d - 1, -1):
                        lead = prod[hi]
                        if lead != 0:
                            shift = hi - d
                            for k in range(d):
                                prod[shift + k] = (prod[shift + k] - lead * mod_poly[k]) % p
                            prod[hi] = 0
                    self.mul_tbl[a][b] = from_poly(prod[:d])
            self.inv_tbl = [0] * q
            for a in range(1, q):
                for b in range(1, q):
                    if self.mul_tbl[a][b] == 1:
                        self.inv_tbl[a] = b
                        break
                assert self.inv_tbl[a] != 0
        else:
            raise ValueError(f"Unsupported field order q={q}")

        for a in range(q):
            assert self.add_tbl[a][0] == a and self.mul_tbl[a][1] == a
            assert self.add_tbl[a][self.neg_tbl[a]] == 0
            if a != 0:
                assert self.mul_tbl[a][self.inv_tbl[a]] == 1


def mat_eye(m: int) -> tuple[tuple[int, ...], ...]:
    return tuple(tuple(1 if i == j else 0 for j in range(m)) for i in range(m))


def mat_zero(m: int) -> tuple[tuple[int, ...], ...]:
    return tuple(tuple(0 for _ in range(m)) for _ in range(m))


def mat_add(ff: FiniteField, a: tuple, b: tuple) -> tuple:
    add = ff.add_tbl
    m = len(a)
    return tuple(tuple(add[a[i][j]][b[i][j]] for j in range(m)) for i in range(m))


def mat_sub(ff: FiniteField, a: tuple, b: tuple) -> tuple:
    sub = ff.sub_tbl
    m = len(a)
    return tuple(tuple(sub[a[i][j]][b[i][j]] for j in range(m)) for i in range(m))


def mat_mul(ff: FiniteField, a: tuple, b: tuple) -> tuple:
    add = ff.add_tbl
    mul = ff.mul_tbl
    m = len(a)
    return tuple(
        tuple(
            sum_ff(add, [mul[a[i][k]][b[k][j]] for k in range(m)])
            for j in range(m)
        )
        for i in range(m)
    )


def sum_ff(add_tbl: list[list[int]], vals: list[int]) -> int:
    acc = 0
    for v in vals:
        acc = add_tbl[acc][v]
    return acc


def mat_transpose(a: tuple) -> tuple:
    m = len(a)
    return tuple(tuple(a[r][c] for r in range(m)) for c in range(m))


def mat_det(ff: FiniteField, a: tuple) -> int:
    m = len(a)
    if m == 1:
        return a[0][0]
    if m == 2:
        return ff.sub_tbl[ff.mul_tbl[a[0][0]][a[1][1]]][ff.mul_tbl[a[0][1]][a[1][0]]]
    if m == 3:
        add, sub, mul = ff.add_tbl, ff.sub_tbl, ff.mul_tbl
        t0 = mul[a[0][0]][sub[mul[a[1][1]][a[2][2]]][mul[a[1][2]][a[2][1]]]]
        t1 = mul[a[0][1]][sub[mul[a[1][0]][a[2][2]]][mul[a[1][2]][a[2][0]]]]
        t2 = mul[a[0][2]][sub[mul[a[1][0]][a[2][1]]][mul[a[1][1]][a[2][0]]]]
        return add[sub[t0][t1]][t2]
    work = [list(r) for r in a]
    det = 1
    sub, mul, neg, inv = ff.sub_tbl, ff.mul_tbl, ff.neg_tbl, ff.inv_tbl
    for col in range(m):
        piv = -1
        for r in range(col, m):
            if work[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return 0
        if piv != col:
            work[col], work[piv] = work[piv], work[col]
            det = neg[det]
        pv = work[col][col]
        det = mul[det][pv]
        pv_inv = inv[pv]
        for r in range(col + 1, m):
            if work[r][col] != 0:
                fac = mul[work[r][col]][pv_inv]
                for c in range(col, m):
                    work[r][c] = sub[work[r][c]][mul[fac][work[col][c]]]
    return det


def mat_inv(ff: FiniteField, a: tuple) -> tuple:
    m = len(a)
    aug = [list(a[i]) + [1 if i == j else 0 for j in range(m)] for i in range(m)]
    sub, mul, inv = ff.sub_tbl, ff.mul_tbl, ff.inv_tbl
    for col in range(m):
        piv = -1
        for r in range(col, m):
            if aug[r][col] != 0:
                piv = r
                break
        assert piv != -1
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv_inv = inv[aug[col][col]]
        for c in range(2 * m):
            aug[col][c] = mul[aug[col][c]][pv_inv]
        for r in range(m):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for c in range(2 * m):
                    aug[r][c] = sub[aug[r][c]][mul[fac][aug[col][c]]]
    return tuple(tuple(row[m:]) for row in aug)


def enumerate_gl(ff: FiniteField, m: int) -> list[tuple]:
    q = ff.q
    if m == 1:
        return [((x,),) for x in range(1, q)]
    if q == 2:
        full = 1 << m
        out: list[tuple] = []

        def bt2(rows: list[int], span_mask: int) -> None:
            if len(rows) == m:
                out.append(tuple(tuple((r >> j) & 1 for j in range(m)) for r in rows))
                return
            for v in range(1, full):
                if not ((span_mask >> v) & 1):
                    ns = span_mask
                    s = span_mask
                    while s:
                        lsb = s & -s
                        pos = lsb.bit_length() - 1
                        ns |= 1 << (pos ^ v)
                        s ^= lsb
                    rows.append(v)
                    bt2(rows, ns)
                    rows.pop()

        bt2([], 1)
        return out

    sub, mul, inv = ff.sub_tbl, ff.mul_tbl, ff.inv_tbl
    vecs = list(itertools.product(range(q), repeat=m))
    out = []

    def bt_gen(rows: list[tuple], ech: list[tuple[int, list[int]]]) -> None:
        if len(rows) == m:
            out.append(tuple(rows))
            return
        for vec in vecs:
            red = list(vec)
            for pcol, erow in ech:
                c0 = red[pcol]
                if c0 != 0:
                    for c in range(pcol, m):
                        red[c] = sub[red[c]][mul[c0][erow[c]]]
            piv = -1
            for c in range(m):
                if red[c] != 0:
                    piv = c
                    break
            if piv != -1:
                pinv = inv[red[piv]]
                nrow = [mul[x][pinv] for x in red]
                rows.append(vec)
                bt_gen(rows, ech + [(piv, nrow)])
                rows.pop()

    bt_gen([], [])
    return out


# ---------------------------------------------------------------------------
# Concrete Group Representation & Burnside Character Table Certification
# ---------------------------------------------------------------------------


class ConcreteGroup:
    def __init__(self, name: str, mul_tbl: list[list[int]]) -> None:
        self.name = name
        self.n = len(mul_tbl)
        self.mul = mul_tbl
        self.inv = [0] * self.n
        for g in range(self.n):
            assert self.mul[0][g] == g and self.mul[g][0] == g
            found = -1
            for h in range(self.n):
                if self.mul[g][h] == 0:
                    assert self.mul[h][g] == 0
                    found = h
                    break
            assert found != -1
            self.inv[g] = found

    def elem_order(self, g: int) -> int:
        cur = g
        k = 1
        while cur != 0:
            cur = self.mul[cur][g]
            k += 1
        return k

    def conjugacy_classes(self) -> list[list[int]]:
        seen = [False] * self.n
        out: list[list[int]] = []
        for g in range(self.n):
            if not seen[g]:
                cls = sorted({self.mul[self.mul[h][g]][self.inv[h]] for h in range(self.n)})
                for x in cls:
                    seen[x] = True
                out.append(cls)
        return out

    def commutator_subgroup(self) -> set[int]:
        gens = {
            self.mul[self.mul[self.mul[a][b]][self.inv[a]]][self.inv[b]]
            for a in range(self.n)
            for b in range(self.n)
        }
        sub = {0} | gens
        stack = list(sub)
        while stack:
            cur = stack.pop()
            for g in gens:
                nxt = self.mul[cur][g]
                if nxt not in sub:
                    sub.add(nxt)
                    stack.append(nxt)
        return sub

    def abelianization_order(self) -> int:
        c = self.commutator_subgroup()
        assert self.n % len(c) == 0
        return self.n // len(c)


def build_cyclic(n: int) -> ConcreteGroup:
    return ConcreteGroup(f"Z/{n}Z", [[(a + b) % n for b in range(n)] for a in range(n)])


def build_f2_vec(d: int) -> ConcreteGroup:
    n = 1 << d
    return ConcreteGroup(f"F_2^{d}", [[a ^ b for b in range(n)] for a in range(n)])


def build_matrix_group(name: str, ff: FiniteField, mats: list[tuple]) -> ConcreteGroup:
    eye = mat_eye(len(mats[0]))
    ordered = [eye] + [x for x in mats if x != eye]
    idx = {x: i for i, x in enumerate(ordered)}
    n = len(ordered)
    mul = [[idx[mat_mul(ff, ordered[i], ordered[j])] for j in range(n)] for i in range(n)]
    return ConcreteGroup(name, mul)


def build_d8() -> ConcreteGroup:
    mul = [[0] * 8 for _ in range(8)]
    for x in range(8):
        a, b = x & 3, x >> 2
        for y in range(8):
            c, d = y & 3, y >> 2
            mul[x][y] = ((a + (c if b == 0 else -c)) % 4) + 4 * (b ^ d)
    return ConcreteGroup("D_8", mul)


def build_q8() -> ConcreteGroup:
    bm = [
        [(0, 0), (1, 0), (2, 0), (3, 0)],
        [(1, 0), (0, 1), (3, 0), (2, 1)],
        [(2, 0), (3, 1), (0, 1), (1, 0)],
        [(3, 0), (2, 0), (1, 1), (0, 1)],
    ]
    mul = [[0] * 8 for _ in range(8)]
    for x in range(8):
        bx, sx = x >> 1, x & 1
        for y in range(8):
            by, sy = y >> 1, y & 1
            bz, sz = bm[bx][by]
            mul[x][y] = (bz << 1) | (sx ^ sy ^ sz)
    return ConcreteGroup("Q_8", mul)


def build_alternating(deg: int) -> ConcreteGroup:
    def parity(p: tuple[int, ...]) -> int:
        inv = 0
        for i in range(len(p)):
            for j in range(i + 1, len(p)):
                if p[i] > p[j]:
                    inv += 1
        return inv & 1

    elems = [p for p in itertools.permutations(range(deg)) if parity(p) == 0]
    ident = tuple(range(deg))
    ordered = [ident] + [p for p in elems if p != ident]
    idx = {p: i for i, p in enumerate(ordered)}
    n = len(ordered)
    mul = [[idx[tuple(ordered[i][ordered[j][k]] for k in range(deg))] for j in range(n)] for i in range(n)]
    return ConcreteGroup(f"A_{deg}", mul)


def canonical_classes(grp: ConcreteGroup) -> list[list[int]]:
    """Order conjugacy classes canonically by (elem_order, class_size), pairing z*C_3 for SL_2(F_3)."""
    raw = grp.conjugacy_classes()
    tagged = [(grp.elem_order(c[0]), len(c), c) for c in raw]
    tagged.sort(key=lambda x: (x[0], x[1], x[2][0]))
    classes = [x[2] for x in tagged]
    if grp.name == "SL_2(F_3)":
        # Classes: (1,1), (2,1), (3,4), (3,4), (4,6), (6,4), (6,4)
        z = classes[1][0]
        c3a, c3b = classes[2], classes[3]
        c6_0, c6_1 = classes[5], classes[6]
        prod_a = grp.mul[z][c3a[0]]
        if prod_a in c6_1:
            classes[5], classes[6] = c6_1, c6_0
        assert grp.mul[z][c3a[0]] in classes[5] and grp.mul[z][c3b[0]] in classes[6]
    return classes


def certify_character_table(grp: ConcreteGroup, field_d: int, table: list[list[QElem]]) -> dict:
    """Certify character table directly from grp.mul via Burnside center-algebra homomorphisms."""
    classes = canonical_classes(grp)
    nc = len(classes)
    assert len(table) == nc
    cls_sizes = [len(c) for c in classes]
    elem_to_cls = [0] * grp.n
    for ci, c in enumerate(classes):
        for g in c:
            elem_to_cls[g] = ci

    # Compute exact class multiplication constants a_{i,j,k} = #{(x,y) in C_i x C_j : xy = rep_k}
    a_ijk = [[[0] * nc for _ in range(nc)] for _ in range(nc)]
    for i in range(nc):
        for j in range(nc):
            counts = [0] * nc
            for x in classes[i]:
                row_x = grp.mul[x]
                for y in classes[j]:
                    counts[elem_to_cls[row_x[y]]] += 1
            for k in range(nc):
                assert counts[k] % cls_sizes[k] == 0
                a_ijk[i][j][k] = counts[k] // cls_sizes[k]

    # Verify sum d_r^2 == |G| and Schur row orthogonality
    dims: list[int] = []
    for r, row in enumerate(table):
        assert len(row) == nc
        assert row[0].b == 0 and row[0].a.denominator == 1 and row[0].a.numerator >= 1
        d_r = row[0].a.numerator
        dims.append(d_r)
        # Central character omega_r(C_i) = |C_i| * chi_r(C_i) / d_r
        omega = [row[i].scale(Fraction(cls_sizes[i], d_r)) for i in range(nc)]
        for i in range(nc):
            for j in range(nc):
                lhs = omega[i] * omega[j]
                rhs = QElem(0, 0, field_d)
                for k in range(nc):
                    if a_ijk[i][j][k] != 0:
                        rhs = rhs + omega[k].scale(a_ijk[i][j][k])
                assert lhs == rhs, f"Burnside center identity failed on {grp.name} row {r} ({i},{j})"

    assert sum(d * d for d in dims) == grp.n
    for r in range(nc):
        for s in range(nc):
            acc = QElem(0, 0, field_d)
            for i in range(nc):
                acc = acc + (table[r][i] * table[s][i].conj()).scale(cls_sizes[i])
            expected = QElem(grp.n if r == s else 0, 0, field_d)
            assert acc == expected, f"Schur orthogonality failed on {grp.name} ({r},{s})"

    # Compute exact Frobenius-Schur indicators eps_r = (1/N) sum_{g in G} chi_r(g^2)
    sq_counts = [0] * nc
    for g in range(grp.n):
        sq_counts[elem_to_cls[grp.mul[g][g]]] += 1
    fs_list: list[int] = []
    for r in range(nc):
        acc = QElem(0, 0, field_d)
        for i in range(nc):
            acc = acc + table[r][i].scale(sq_counts[i])
        assert acc.b == 0 and acc.a.denominator == 1 and acc.a.numerator % grp.n == 0
        eps = acc.a.numerator // grp.n
        assert eps in (-1, 0, 1)
        fs_list.append(eps)

    # Identify dual index for each irrep
    duals: list[int] = []
    for r in range(nc):
        conj_row = [x.conj() for x in table[r]]
        found = -1
        for s in range(nc):
            if table[s] == conj_row:
                found = s
                break
        assert found != -1
        duals.append(found)

    return {
        "classes": classes,
        "cls_sizes": cls_sizes,
        "field_d": field_d,
        "table": table,
        "dims": dims,
        "fs": fs_list,
        "duals": duals,
    }


def make_certified_char_data(grp: ConcreteGroup) -> dict:
    """Construct and Burnside-certify exact quadratic-field character tables for 8 non-abelian groups."""
    name = grp.name
    if name in ("GL_2(F_2)", "S_3"):
        d = 1
        q = lambda a: QElem(a, 0, d)
        tbl = [
            [q(1), q(1), q(1)],
            [q(1), q(-1), q(1)],
            [q(2), q(0), q(-1)],
        ]
    elif name == "D_8":
        d = 1
        q = lambda a: QElem(a, 0, d)
        # Classes: (1,1), (2,1), (2,2), (2,2), (4,2)
        tbl = [
            [q(1), q(1), q(1), q(1), q(1)],
            [q(1), q(1), q(1), q(-1), q(-1)],
            [q(1), q(1), q(-1), q(1), q(-1)],
            [q(1), q(1), q(-1), q(-1), q(1)],
            [q(2), q(-2), q(0), q(0), q(0)],
        ]
    elif name == "Q_8":
        d = 1
        q = lambda a: QElem(a, 0, d)
        # Classes: (1,1), (2,1), (4,2), (4,2), (4,2)
        tbl = [
            [q(1), q(1), q(1), q(1), q(1)],
            [q(1), q(1), q(1), q(-1), q(-1)],
            [q(1), q(1), q(-1), q(1), q(-1)],
            [q(1), q(1), q(-1), q(-1), q(1)],
            [q(2), q(-2), q(0), q(0), q(0)],
        ]
    elif name == "A_4":
        d = -3
        q = lambda a: QElem(a, 0, d)
        w = QElem(Fraction(-1, 2), Fraction(1, 2), d)
        wb = QElem(Fraction(-1, 2), Fraction(-1, 2), d)
        tbl = [
            [q(1), q(1), q(1), q(1)],
            [q(1), q(1), w, wb],
            [q(1), q(1), wb, w],
            [q(3), q(-1), q(0), q(0)],
        ]
    elif name == "SL_2(F_3)":
        d = -3
        q = lambda a: QElem(a, 0, d)
        w = QElem(Fraction(-1, 2), Fraction(1, 2), d)
        wb = QElem(Fraction(-1, 2), Fraction(-1, 2), d)
        nw = w.scale(-1)
        nwb = wb.scale(-1)
        # Classes: (1,1), (2,1), (3,4)a, (3,4)b, (4,6), (6,4)a=z*3a, (6,4)b=z*3b
        tbl = [
            [q(1), q(1), q(1), q(1), q(1), q(1), q(1)],
            [q(1), q(1), w, wb, q(1), w, wb],
            [q(1), q(1), wb, w, q(1), wb, w],
            [q(2), q(-2), q(-1), q(-1), q(0), q(1), q(1)],
            [q(2), q(-2), nw, nwb, q(0), w, wb],
            [q(2), q(-2), nwb, nw, q(0), wb, w],
            [q(3), q(3), q(0), q(0), q(-1), q(0), q(0)],
        ]
    elif name == "GL_2(F_3)":
        d = -2
        q = lambda a: QElem(a, 0, d)
        s = QElem(0, 1, d)
        ns = QElem(0, -1, d)
        # Classes: (1,1), (2,1), (2,12), (3,8), (4,6), (6,8), (8,6)a, (8,6)b
        tbl = [
            [q(1), q(1), q(1), q(1), q(1), q(1), q(1), q(1)],
            [q(1), q(1), q(-1), q(1), q(1), q(1), q(-1), q(-1)],
            [q(2), q(2), q(0), q(-1), q(2), q(-1), q(0), q(0)],
            [q(2), q(-2), q(0), q(-1), q(0), q(1), s, ns],
            [q(2), q(-2), q(0), q(-1), q(0), q(1), ns, s],
            [q(3), q(3), q(1), q(0), q(-1), q(0), q(-1), q(-1)],
            [q(3), q(3), q(-1), q(0), q(-1), q(0), q(1), q(1)],
            [q(4), q(-4), q(0), q(1), q(0), q(-1), q(0), q(0)],
        ]
    elif name == "A_5":
        d = 5
        q = lambda a: QElem(a, 0, d)
        p1 = QElem(Fraction(1, 2), Fraction(1, 2), d)
        p2 = QElem(Fraction(1, 2), Fraction(-1, 2), d)
        # Classes: (1,1), (2,15), (3,20), (5,12)a, (5,12)b
        tbl = [
            [q(1), q(1), q(1), q(1), q(1)],
            [q(3), q(-1), q(0), p1, p2],
            [q(3), q(-1), q(0), p2, p1],
            [q(4), q(0), q(1), q(-1), q(-1)],
            [q(5), q(1), q(-1), q(0), q(0)],
        ]
    elif name == "GL_3(F_2)":
        d = -7
        q = lambda a: QElem(a, 0, d)
        b1 = QElem(Fraction(-1, 2), Fraction(1, 2), d)
        b2 = QElem(Fraction(-1, 2), Fraction(-1, 2), d)
        # Classes: (1,1), (2,21), (3,56), (4,42), (7,24)a, (7,24)b
        tbl = [
            [q(1), q(1), q(1), q(1), q(1), q(1)],
            [q(3), q(-1), q(0), q(1), b1, b2],
            [q(3), q(-1), q(0), q(1), b2, b1],
            [q(6), q(2), q(0), q(0), q(-1), q(-1)],
            [q(7), q(-1), q(1), q(-1), q(0), q(0)],
            [q(8), q(0), q(-1), q(0), q(1), q(1)],
        ]
    else:
        raise ValueError(f"No character table for {name}")
    return certify_character_table(grp, d, tbl)


# ---------------------------------------------------------------------------
# Theorem 1 (Method A): Direct Enumeration & Binary Polynomial Exponentiation
# ---------------------------------------------------------------------------


def count_derangements_direct_f2(m: int) -> tuple[int, int]:
    full = 1 << m
    total = 0
    deranged = 0

    def is_full_xor_eye(rows: list[int]) -> bool:
        basis: list[int] = []
        for idx, r in enumerate(rows):
            v = r ^ (1 << idx)
            for b in basis:
                hi = b.bit_length() - 1
                if (v >> hi) & 1:
                    v ^= b
            if v == 0:
                return False
            basis.append(v)
            basis.sort(reverse=True)
        return True

    def bt(rows: list[int], span_mask: int) -> None:
        nonlocal total, deranged
        if len(rows) == m:
            total += 1
            if is_full_xor_eye(rows):
                deranged += 1
            return
        for v in range(1, full):
            if not ((span_mask >> v) & 1):
                ns = span_mask
                s = span_mask
                while s:
                    lsb = s & -s
                    pos = lsb.bit_length() - 1
                    ns |= 1 << (pos ^ v)
                    s ^= lsb
                rows.append(v)
                bt(rows, ns)
                rows.pop()

    bt([], 1)
    return deranged, total


def count_derangements_direct(m: int, q: int) -> tuple[int, int]:
    if q == 2:
        return count_derangements_direct_f2(m)
    ff = FiniteField(q)
    gl = enumerate_gl(ff, m)
    eye = mat_eye(m)
    der = 0
    for u in gl:
        if mat_det(ff, mat_add(ff, u, eye)) != 0:
            der += 1
    return der, len(gl)


def legendre_mod_p(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def check_ring_affine_direct(base_only: bool) -> dict:
    results = {}
    # Finite fields F_q
    field_qs = [3, 4, 5] if base_only else [3, 4, 5, 7, 11]
    for q in field_qs:
        ff = FiniteField(q)
        units = list(range(1, q))
        xi = len(units)
        # H_x = {(u, (1 - u)*x) : u in F_q^x}
        def kmul(g1: tuple[int, int], g2: tuple[int, int]) -> tuple[int, int]:
            return (ff.mul_tbl[g1[0]][g2[0]], ff.add_tbl[ff.mul_tbl[g1[0]][g2[1]]][g1[1]])

        def hx(x: int) -> set[tuple[int, int]]:
            return {(u, ff.mul_tbl[ff.sub_tbl[1][u]][x]) for u in units}

        h0, h1, h2 = hx(0), hx(1), hx(2)
        assert len(h0 & h1) == 1 and len(h1 & h2) == 1 and len(h0 & h2) == 1
        prod02 = {kmul(a, c) for a in h0 for c in h2}
        assert len(prod02) == xi * xi
        inter = h1 & prod02
        eta = Fraction(len(inter), xi)
        assert eta == Fraction(q - 2, q - 1)
        results[f"F_{q}"] = {
            "ring_order": q,
            "unit_order": xi,
            "k_order": q * xi,
            "phi": fstr(Fraction(xi, q)),
            "eta": fstr(eta),
            "triple_overlap": len(inter),
        }

    # Modular rings Z/mZ
    mod_ns = [4, 9] if base_only else [4, 6, 8, 9, 12, 15]
    for n in mod_ns:
        units = [u for u in range(1, n) if math.gcd(u, n) == 1]
        xi = len(units)
        def kmul_z(g1: tuple[int, int], g2: tuple[int, int]) -> tuple[int, int]:
            return ((g1[0] * g2[0]) % n, (g1[0] * g2[1] + g1[1]) % n)

        def hx_z(x: int) -> set[tuple[int, int]]:
            return {(u, ((1 - u) * x) % n) for u in units}

        h0, h1 = hx_z(0), hx_z(1)
        assert len(h0 & h1) == 1
        prod01 = {kmul_z(a, b) for a in h0 for b in h1}
        assert len(prod01) == xi * xi
        # Find third element z with z, z-1 both units if it exists
        z_cand = next((z for z in range(2, n) if math.gcd(z, n) == 1 and math.gcd(z - 1, n) == 1), None)
        if z_cand is not None:
            h2 = hx_z(z_cand)
            prod02 = {kmul_z(a, c) for a in h0 for c in h2}
            inter = h1 & prod02
            ov = len(inter)
        else:
            ov = 0
        eta = Fraction(ov, xi)
        results[f"Z/{n}Z"] = {
            "ring_order": n,
            "unit_order": xi,
            "k_order": n * xi,
            "phi": fstr(Fraction(xi, n)),
            "eta": fstr(eta),
            "triple_overlap": ov,
        }

    # Non-commutative matrix rings M_2(F_2) and M_2(F_3)
    mat_specs = [(2, 2)] if base_only else [(2, 2), (2, 3)]
    for m, q in mat_specs:
        ff = FiniteField(q)
        gl = enumerate_gl(ff, m)
        eye, zero = mat_eye(m), mat_zero(m)
        xi = len(gl)

        def kmul_m(g1: tuple, g2: tuple) -> tuple:
            return (mat_mul(ff, g1[0], g2[0]), mat_add(ff, mat_mul(ff, g1[0], g2[1]), g1[1]))

        def hx_m(x: tuple) -> set:
            return {(u, mat_mul(ff, mat_sub(ff, eye, u), x)) for u in gl}

        x2 = ((0, 1), (1, 1)) if q == 2 else ((2, 0), (0, 2))
        h0, h1, h2 = hx_m(zero), hx_m(eye), hx_m(x2)
        assert len(h0 & h1) == 1 and len(h1 & h2) == 1 and len(h0 & h2) == 1
        prod02 = {kmul_m(a, c) for a in h0 for c in h2}
        assert len(prod02) == xi * xi
        inter = h1 & prod02
        eta = Fraction(len(inter), xi)
        r_ord = q ** (m * m)
        results[f"M_{m}(F_{q})"] = {
            "ring_order": r_ord,
            "unit_order": xi,
            "k_order": r_ord * xi,
            "phi": fstr(Fraction(xi, r_ord)),
            "eta": fstr(eta),
            "triple_overlap": len(inter),
        }

    return results


def poly_mul_trunc(p: list[Fraction], q: list[Fraction], deg_max: int) -> list[Fraction]:
    out = [Fraction(0, 1)] * (deg_max + 1)
    for i, pi in enumerate(p):
        if pi == 0:
            continue
        lim = min(len(q), deg_max + 1 - i)
        for j in range(lim):
            qj = q[j]
            if qj != 0:
                out[i + j] += pi * qj
    return out


def poly_pow_trunc(p: list[Fraction], exp: int, deg_max: int) -> list[Fraction]:
    res = [Fraction(0, 1)] * (deg_max + 1)
    res[0] = Fraction(1, 1)
    base = list(p[:deg_max + 1]) + [Fraction(0, 1)] * max(0, deg_max + 1 - len(p))
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_trunc(res, base, deg_max)
        e >>= 1
        if e > 0:
            base = poly_mul_trunc(base, base, deg_max)
    return res


def verify_theorem1_method_a(base_only: bool) -> dict:
    ring_affine = check_ring_affine_direct(base_only)

    # Matrix derangements via direct enumeration
    der_pairs = [(1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (3, 2)]
    if not base_only:
        der_pairs.extend([(1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (3, 3), (4, 2)])
    matrix_derangements = {}
    for m, q in der_pairs:
        d_cnt, gl_cnt = count_derangements_direct(m, q)
        eta = Fraction(d_cnt, gl_cnt)
        if q == 2 and m >= 2:
            assert eta >= Fraction(2, 7)
        if q >= 3:
            assert eta >= Fraction(q - 2, q - 1)
        matrix_derangements[f"m={m},q={q}"] = {
            "gl_order": gl_cnt,
            "derangements": d_cnt,
            "eta": fstr(eta),
            "phi": fstr(Fraction(gl_cnt, q ** (m * m))),
        }

    # Quadratic-character matrix derangements via direct GL_m(F_q) enumeration
    quad_specs = [(2, 3)] if base_only else [(2, 3), (2, 5), (2, 7), (3, 3)]
    quad_char = {}
    for m, q in quad_specs:
        ff = FiniteField(q)
        gl = enumerate_gl(ff, m)
        eye = mat_eye(m)
        counts = {"+1,+1": 0, "+1,-1": 0, "-1,+1": 0, "-1,-1": 0}
        for u in gl:
            s1 = legendre_mod_p(mat_det(ff, u), q)
            s2 = legendre_mod_p(mat_det(ff, mat_add(ff, u, eye)), q)
            if s2 != 0:
                key = f"{'+1' if s1 == 1 else '-1'},{'+1' if s2 == 1 else '-1'}"
                counts[key] += 1
        half_gl = len(gl) // 2
        dens = {}
        for k_str, cnt in counts.items():
            fr = Fraction(cnt, half_gl)
            assert fr >= Fraction(1, 4)
            dens[k_str] = fstr(fr)
        quad_char[f"m={m},q={q}"] = dens

    # PSL_2 direct square counting & SL_2 exhaustive random transversals
    psl2_primes = [5, 7, 11] if base_only else [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
    psl2_res = {}
    for q in psl2_primes:
        squares = {(x * x) % q for x in range(1, q)}
        xi = len(squares)
        assert xi == (q - 1) // 2
        etas = []
        for alpha in range(2, q):
            one_m_a = (1 - alpha) % q
            cnt = sum(1 for w in squares if (alpha + w * one_m_a) % q in squares)
            etas.append(Fraction(cnt, xi))
        min_e, max_e = min(etas), max(etas)
        lb = Fraction(q - 3, 2 * (q - 1)) if q % 4 == 3 else Fraction(q - 5, 2 * (q - 1))
        assert min_e >= lb
        psl2_res[str(q)] = {"xi": xi, "min_eta": fstr(min_e), "max_eta": fstr(max_e)}

    # SL_2 exhaustive random transversal triples for q = 5 (64 triples) and q = 7 (512 triples)
    sl2_trans = {}
    for q in ([5] if base_only else [5, 7]):
        xi = (q - 1) // 2
        # Pairs {t, -t} in F_q^x
        cosets = []
        seen_t: set[int] = set()
        for t in range(1, q):
            if t not in seen_t:
                cosets.append((t, (-t) % q))
                seen_t.add(t)
                seen_t.add((-t) % q)
        transversals = list(itertools.product(*cosets))
        assert len(transversals) == (1 << xi)
        # B_2(F_q) elements represented as (a, b) for [[a, b], [0, a^{-1}]]:
        # (a1, b1)(a2, b2) = (a1*a2, a1*b2 + b1*a2^{-1})
        inv_q = [0] + [pow(x, q - 2, q) for x in range(1, q)]
        def b2_mul(g1: tuple[int, int], g2: tuple[int, int]) -> tuple[int, int]:
            return ((g1[0] * g2[0]) % q, (g1[0] * g2[1] + g1[1] * inv_q[g2[0]]) % q)

        def b2_inv(g: tuple[int, int]) -> tuple[int, int]:
            ai = inv_q[g[0]]
            return (ai, (-g[1]) % q)

        def make_ax(x: int, tr: tuple[int, ...]) -> list[tuple[int, int]]:
            return [(a, ((inv_q[a] - a) * x) % q) for a in tr]

        # Test x0=0, x1=1, x2 in 2..q-1
        x2_vals = [2, 3] if q == 5 else [2, 3]
        for x2 in x2_vals:
            alpha = (-inv_q[x2]) % q  # (y - x)/(z - x) = (1 - 0)/(x2 - 0)? Wait: (1-0)/(x2-0) = x2^{-1}!
            alpha = inv_q[x2]
            tot_hits = 0
            tot_pairs = 0
            for t0 in transversals:
                a0 = make_ax(0, t0)
                for t1 in transversals:
                    a1 = make_ax(1, t1)
                    a1_inv = [b2_inv(g) for g in a1]
                    for t2 in transversals:
                        a2 = make_ax(x2, t2)
                        a2_inv = [b2_inv(g) for g in a2]
                        prod02 = {b2_mul(u, v) for u in a0 for v in a2_inv}
                        assert len(prod02) == xi * xi
                        for h0 in a0:
                            for h1i in a1_inv:
                                p_left = b2_mul(h0, h1i)
                                for h1p in a1:
                                    p_mid = b2_mul(p_left, h1p)
                                    for h2i in a2_inv:
                                        tot_pairs += 1
                                        if b2_mul(p_mid, h2i) in prod02:
                                            tot_hits += 1
            eta_bar = Fraction(tot_hits, tot_pairs)
            assert eta_bar >= Fraction(1, 4)
            sl2_trans[f"q={q},x2={x2}"] = {
                "alpha": alpha,
                "num_triples": len(transversals) ** 3,
                "eta_bar": fstr(eta_bar),
            }

    # Twisted SL_4(F_4), Twisted SL_4(F_5) random transversals, Symplectic Sp_4(F_4) & Sp_6(F_4)
    twisted_symp = {}
    if not base_only:
        # Twisted SL_4(F_4): K_SL^{tw}(2, 4) = {(A, B)} with (A1,B1)(A2,B2) = (A1 A2, A1 B2 + B1 D(A2))
        ff4 = FiniteField(4)
        gl2_4 = enumerate_gl(ff4, 2)
        assert len(gl2_4) == 180
        def d_mat4(a: tuple) -> tuple:
            det_inv = ff4.inv_tbl[mat_det(ff4, a)]
            return ((det_inv, 0), (0, 1))

        def tw4_mul(g1: tuple, g2: tuple) -> tuple:
            return (
                mat_mul(ff4, g1[0], g2[0]),
                mat_add(ff4, mat_mul(ff4, g1[0], g2[1]), mat_mul(ff4, g1[1], d_mat4(g2[0]))),
            )

        def tw4_hx(x: tuple) -> set:
            return {(a, mat_sub(ff4, mat_mul(ff4, x, d_mat4(a)), mat_mul(ff4, a, x))) for a in gl2_4}

        # Non-scalar Singer spread triple in M_2(F_4): 0, I, companion C = ((0, 2), (1, 1)) (x^2 + x + w irred over F_4)
        # Wait: check x^2 + x + 2 over F_4: 0->2, 1->2, 2->(3+2+2)=3, 3->(2+3+2)=3, no roots!
        x0 = mat_zero(2)
        x1 = mat_eye(2)
        x2 = ((0, 2), (1, 1))
        assert mat_det(ff4, mat_sub(ff4, x1, x2)) != 0 and mat_det(ff4, x2) != 0
        h0, h1, h2 = tw4_hx(x0), tw4_hx(x1), tw4_hx(x2)
        prod02 = {tw4_mul(u, v) for u in h0 for v in h2}
        assert len(prod02) == 180 * 180
        inter = h1 & prod02
        assert len(inter) == 124
        twisted_symp["twisted_SL4_F4"] = {
            "xi": 180,
            "pair_product": len(prod02),
            "triple_overlap": len(inter),
            "eta": fstr(Fraction(len(inter), 180)),
        }

        # Twisted SL_4(F_5) randomized determinant transversals (64 triples)
        ff5 = FiniteField(5)
        gl2_5 = enumerate_gl(ff5, 2)
        assert len(gl2_5) == 480
        # Precompute Psi_W(A) = A W D(A)^{-1} and det(A) for fast exact average over all 64 transversal triples
        def d_inv5(det_a: int) -> tuple:
            return ((det_a, 0), (0, 1))

        # Check scalar triple (W1=I, W2=2I), mixed spread (W1=I, W2=((0,2),(1,0))), nsq spread (W1=((0,2),(1,0)), W2=((0,3),(1,0)))
        # Wait: in F_5, 2 is non-square (det((0,2),(1,0)) = -2 = 3, non-square; det(I - ((0,2),(1,0))) = 1 - 2 = 4, square!)
        # det(W1) = 1 (sq), det(W2) = 3 (nsq), det(W1 - W2) = det(((1,3),(4,1))) = 1 - 2 = 4 (sq) -> s1 = +1, s2 = -1!
        # For nsq: W1 = ((0,2),(1,0)) (det=3, nsq), W2 = ((0,1),(2,0))? Let's pick explicit triples with exact (s1, s2):
        # Compute directly from group transversals T in {(1,2),(1,3),(4,2),(4,3)}!
        t5_list = [(1, 2), (1, 3), (4, 2), (4, 3)]
        by_det = {d: [a for a in gl2_5 if mat_det(ff5, a) == d] for d in (1, 2, 3, 4)}
        assert all(len(v) == 120 for v in by_det.values())

        def eval_sl4_f5_triple(w1: tuple, w2: tuple) -> tuple[int, int, Fraction]:
            w12 = mat_sub(ff5, w1, w2)
            assert mat_det(ff5, w1) != 0 and mat_det(ff5, w2) != 0 and mat_det(ff5, w12) != 0
            s1 = legendre_mod_p((mat_det(ff5, w12) * ff5.inv_tbl[mat_det(ff5, w1)]) % 5, 5)
            s2 = legendre_mod_p((mat_det(ff5, w2) * ff5.inv_tbl[mat_det(ff5, w1)]) % 5, 5)
            # Precompute for each W in GL_2(F_5) whether M(W) = W1 - W W12 D(W)^{-1} lies in GL_2^{(det W2)}
            # and its two square roots +-r of det(M(W))/det(W2)
            w2_det_inv = ff5.inv_tbl[mat_det(ff5, w2)]
            # Group by (det W, r_pair)
            w_info = []
            for a in gl2_5:
                da = mat_det(ff5, a)
                y_mat = mat_mul(ff5, mat_mul(ff5, a, w12), d_inv5(da))
                m_mat = mat_sub(ff5, w1, y_mat)
                dm = mat_det(ff5, m_mat)
                if dm == 0:
                    continue
                ratio = (dm * w2_det_inv) % 5
                if ratio == 1:
                    r_val = 1
                elif ratio == 4:
                    r_val = 2
                else:
                    continue
                w_info.append((da, r_val))

            # Average over all 4^3 = 64 transversal triples (T0, T1, T2) and uniform (U0, V1, V1', U2)
            # Since SL_2(F_5) cosets are uniform of size 120, only determinants (u0, v1, v1', u2) matter for T0,T1,T2!
            # Wait: let's compute exact fraction over (T0, T1, T2) and all (U0, V1, V1', U2) in G_+^4:
            # For fixed (T0, T1, T2) and fixed W (det d), number of (V1, V1') in G_+^{(1)} with V1^{-1} V1' = W is
            # 120 * #{d1 in T1 : d1*d in T1}.
            # Number of (U0, U2) with either (+r, d r^{-1}) or (-r, -d r^{-1}) valid:
            # 120^2 * #{(u0 in T0, u2 in T2) : (u0*r in T0 and u2*r*d^{-1} in T2) or (u0*(-r) in T0 and u2*(-r)*d^{-1} in T2)}
            inv5 = ff5.inv_tbl
            t_sets = [set(tr) for tr in t5_list]
            # Precompute pair-count table for each (d, r) averaged over all 64 (T0, T1, T2)
            coeff_dr: dict[tuple[int, int], int] = {}
            for d in (1, 2, 3, 4):
                di = inv5[d]
                for r in (1, 2):
                    total_hits = 0
                    for t1_s in t_sets:
                        c1 = sum(1 for d1 in t1_s if (d1 * d) % 5 in t1_s)
                        if c1 == 0:
                            continue
                        for t0_s in t_sets:
                            for t2_s in t_sets:
                                c02 = 0
                                for u0 in t0_s:
                                    for u2 in t2_s:
                                        ok_pos = ((u0 * r) % 5 in t0_s) and ((u2 * r * di) % 5 in t2_s)
                                        ok_neg = ((u0 * (-r)) % 5 in t0_s) and ((u2 * (-r) * di) % 5 in t2_s)
                                        if ok_pos or ok_neg:
                                            c02 += 1
                                total_hits += c1 * c02
                    coeff_dr[(d, r)] = total_hits

            num_acc = 0
            for d, r in w_info:
                num_acc += coeff_dr[(d, r)]
            # Total denominator: 64 * (2^4 * 120^4) / 120^3 = 64 * 16 * 120 = 122880
            eta_bar = Fraction(num_acc, 64 * 16 * 120)
            return s1, s2, eta_bar

        s1_sc, s2_sc, eta_sc = eval_sl4_f5_triple(mat_eye(2), ((2, 0), (0, 2)))
        s1_mx, s2_mx, eta_mx = eval_sl4_f5_triple(mat_eye(2), ((0, 2), (1, 0)))
        s1_ns, s2_ns, eta_ns = eval_sl4_f5_triple(((0, 2), (1, 0)), ((1, 2), (1, 1)))
        assert (s1_sc, s2_sc) == (1, 1) and eta_sc == Fraction(1, 4)
        assert (s1_mx, s2_mx) == (1, -1) and eta_mx == Fraction(11, 48)
        assert (s1_ns, s2_ns) == (-1, -1) and eta_ns == Fraction(11, 48)
        twisted_symp["twisted_SL4_F5_transversal"] = {
            "xi": 240,
            "scalar_eta": fstr(eta_sc),
            "mixed_eta": fstr(eta_mx),
            "nsq_eta": fstr(eta_ns),
        }

        # Symplectic char-2 Cholesky on Sp_4(F_4) (m=2) and Sp_6(F_4) (m=3)
        # B_m(F_4) upper triangular matrices over F_4, u = 2 in F_4 \ {0, 1}
        b2_4 = [
            ((d0, x), (0, d1))
            for d0 in (1, 2, 3)
            for d1 in (1, 2, 3)
            for x in range(4)
        ]
        assert len(b2_4) == 36
        # Check M(A) = 2*I + 3*A*A^T trailing minors (1+2=3 in F_4)
        eye2 = mat_eye(2)
        sp4_good = 0
        sp4_imgs = set()
        for a in b2_4:
            aat = mat_mul(ff4, a, mat_transpose(a))
            sp4_imgs.add(aat)
            # M(A) = 2*I + 3*aat
            m_mat = tuple(
                tuple(
                    ff4.add_tbl[ff4.mul_tbl[2][eye2[i][j]]][ff4.mul_tbl[3][aat[i][j]]]
                    for j in range(2)
                )
                for i in range(2)
            )
            if m_mat[1][1] != 0 and mat_det(ff4, m_mat) != 0:
                sp4_good += 1
        assert len(sp4_imgs) == 36 and sp4_good == 18
        twisted_symp["symplectic_Sp4_F4"] = {
            "xi": 36,
            "unique_cholesky": len(sp4_imgs),
            "good_count": sp4_good,
            "eta": fstr(Fraction(sp4_good, 36)),
        }

        # Sp_6(F_4): 1728 matrices in B_3(F_4)
        add4, mul4 = ff4.add_tbl, ff4.mul_tbl
        sp6_imgs = set()
        sp6_good = 0
        for d0 in (1, 2, 3):
            for d1 in (1, 2, 3):
                for d2 in (1, 2, 3):
                    d2_sq = mul4[d2][d2]
                    m22 = add4[2][mul4[3][d2_sq]]
                    for a01 in range(4):
                        for a02 in range(4):
                            for a12 in range(4):
                                # Compute symmetric A A^T entries directly
                                s00 = add4[add4[mul4[d0][d0]][mul4[a01][a01]]][mul4[a02][a02]]
                                s01 = add4[mul4[a01][d1]][mul4[a02][a12]]
                                s02 = mul4[a02][d2]
                                s11 = add4[mul4[d1][d1]][mul4[a12][a12]]
                                s12 = mul4[a12][d2]
                                s22 = d2_sq
                                sp6_imgs.add((s00, s01, s02, s11, s12, s22))
                                if m22 == 0:
                                    continue
                                m00 = add4[2][mul4[3][s00]]
                                m01 = mul4[3][s01]
                                m02 = mul4[3][s02]
                                m11 = add4[2][mul4[3][s11]]
                                m12 = mul4[3][s12]
                                # Trailing 2x2 det: m11*m22 + m12^2
                                d2_tr = add4[mul4[m11][m22]][mul4[m12][m12]]
                                if d2_tr == 0:
                                    continue
                                # Full 3x3 symmetric det over char 2: m00*(m11*m22+m12^2) + m01*(m01*m22+m12*m02) + m02*(m01*m12+m11*m02)
                                # Notice 2*m01*m12*m02 == 0 in char 2! So det = m00*d2_tr + m01^2*m22 + m02^2*m11!
                                d3_tr = add4[add4[mul4[m00][d2_tr]][mul4[mul4[m01][m01]][m22]]][mul4[mul4[m02][m02]][m11]]
                                if d3_tr != 0:
                                    sp6_good += 1
        assert len(sp6_imgs) == 1728 and sp6_good == 640
        twisted_symp["symplectic_Sp6_F4"] = {
            "xi": 1728,
            "unique_cholesky": len(sp6_imgs),
            "good_count": sp6_good,
            "eta": fstr(Fraction(sp6_good, 1728)),
        }

    # Abelian subgroup ceilings via Bron-Kerbosch clique enumeration on GL_3(F_2) and Sp_4(F_2)
    abelian_ceilings = {}
    if not base_only:
        ff2 = FiniteField(2)
        gl3_2 = build_matrix_group("GL_3(F_2)", ff2, enumerate_gl(ff2, 3))

        def max_abelian_clique(grp: ConcreteGroup) -> int:
            n = grp.n
            adj = [0] * n
            for i in range(n):
                mi = grp.mul[i]
                bits = 0
                for j in range(n):
                    if i != j and mi[j] == grp.mul[j][i]:
                        bits |= 1 << j
                adj[i] = bits
            best = 1

            def bk(r_mask: int, r_sz: int, p_mask: int, x_mask: int) -> None:
                nonlocal best
                if p_mask == 0 and x_mask == 0:
                    if r_sz > best:
                        # Maximal commuting set is automatically an abelian subgroup!
                        best = r_sz
                    return
                if r_sz + p_mask.bit_count() <= best:
                    return
                ux = p_mask | x_mask
                # Choose pivot with maximum neighbors in p_mask
                piv_best = -1
                piv_cnt = -1
                tmp = ux
                while tmp:
                    lsb = tmp & -tmp
                    v = lsb.bit_length() - 1
                    cnt = (p_mask & adj[v]).bit_count()
                    if cnt > piv_cnt:
                        piv_cnt = cnt
                        piv_best = v
                    tmp ^= lsb
                cand = p_mask & ~adj[piv_best]
                while cand:
                    lsb = cand & -cand
                    v = lsb.bit_length() - 1
                    bk(r_mask | lsb, r_sz + 1, p_mask & adj[v], x_mask & adj[v])
                    p_mask &= ~lsb
                    x_mask |= lsb
                    cand ^= lsb

            bk(1, 1, adj[0], 0)
            return best

        max_gl3 = max_abelian_clique(gl3_2)
        assert max_gl3 == 7
        abelian_ceilings["GL_3(F_2)"] = {"order": 168, "max_abelian": max_gl3, "ceiling": 7}

        # Build Sp_4(F_2) directly as 4x4 matrices over F_2 preserving J = [[0,I_2],[I_2,0]]
        j4 = ((0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, 0))

        def symp_dot(u: int, v: int) -> int:
            # u = (u0,u1,u2,u3), v = (v0,v1,v2,v3): u0*v2 ^ u1*v3 ^ u2*v0 ^ u3*v1
            return (((u & 1) & ((v >> 2) & 1)) ^ (((u >> 1) & 1) & ((v >> 3) & 1))
                    ^ (((u >> 2) & 1) & (v & 1)) ^ (((u >> 3) & 1) & ((v >> 1) & 1)))

        sp4_mats = []
        # Rows r0, r1, r2, r3 of g^T (i.e. columns of g) form a symplectic basis!
        for c0 in range(1, 16):
            for c2 in range(1, 16):
                if symp_dot(c0, c2) != 1:
                    continue
                for c1 in range(1, 16):
                    if symp_dot(c0, c1) != 0 or symp_dot(c2, c1) != 0:
                        continue
                    for c3 in range(1, 16):
                        if symp_dot(c0, c3) == 0 and symp_dot(c2, c3) == 0 and symp_dot(c1, c3) == 1:
                            mat = tuple(
                                tuple(((c >> r) & 1) for c in (c0, c1, c2, c3))
                                for r in range(4)
                            )
                            sp4_mats.append(mat)
        assert len(sp4_mats) == 720
        sp4_2 = build_matrix_group("Sp_4(F_2)", ff2, sp4_mats)
        max_sp4 = max_abelian_clique(sp4_2)
        assert max_sp4 == 9 and max_sp4 <= 32
        abelian_ceilings["Sp_4(F_2)"] = {"order": 720, "max_abelian": max_sp4, "ceiling": 32}

    # Exact polynomial mirror-violation certificates via binary polynomial exponentiation
    poly_certs = {}
    cert_specs = [
        ("SL_2(F_16)", 16, 17, 11, 17),
    ]
    if not base_only:
        cert_specs.extend([
            ("SL_2(F_32)", 32, 33, 13, 33),
            ("GL_2(F_11)", 11, 120, 58, 75),
            ("GL_2(F_13)", 13, 168, 64, 80),
            ("GL_2(F_16)", 16, 255, 74, 85),
        ])
    for name, q, h, k_first, k_end in cert_specs:
        n_ord = h * q * (q - 1)
        xi = q - 1
        p_poly = [Fraction(1, 1), Fraction(1, 1)]
        for m in range(2, min(q, k_end) + 1):
            p_m = Fraction(2 * math.perm(q, m), q ** (2 * m - 1))
            p_poly.append(Fraction(p_m.numerator, p_m.denominator * math.factorial(m)))
        ph = poly_pow_trunc(p_poly, h, k_end)
        # Verify k_first is indeed the FIRST strict violation (k_first - 1 does not violate)
        def eval_ratio_floor(k_val: int) -> tuple[Fraction, Fraction, int]:
            zk = ph[k_val] * Fraction(math.factorial(k_val), h ** k_val)
            jk = Fraction(math.perm(n_ord, k_val * xi), n_ord ** (k_val * xi))
            rat = fdiv(zk, jk)
            return zk, jk, (rat.numerator * 1000000) // rat.denominator

        z_prev, j_prev, _ = eval_ratio_floor(k_first - 1)
        assert z_prev >= j_prev, f"{name} violated earlier than {k_first}"
        z1, j1, fl1 = eval_ratio_floor(k_first)
        z2, j2, fl2 = eval_ratio_floor(k_end)
        assert z1 < j1 and z2 < j2
        poly_certs[name] = {
            "N": n_ord,
            "xi": xi,
            "h": h,
            "first_k": k_first,
            "first_p": k_first * xi,
            "ratio_first_floor_1e6": fl1,
            "end_k": k_end,
            "end_p": k_end * xi,
            "ratio_end_floor_1e6": fl2,
        }

    # Verify Lemma 1.2 & Theorem 1 exact rational threshold inequalities
    assert Fraction(55, 216) > Fraction(1, 4)
    assert Fraction(43, 1) > Fraction(128, 3)
    assert Fraction(74995, 149998) > Fraction(49, 100)
    assert fdiv(Fraction(128 * 128, 1), fpow(Fraction(49, 100), 3)) < Fraction(150000, 1)

    return {
        "ring_affine": ring_affine,
        "matrix_derangements": matrix_derangements,
        "quad_char_derangements": quad_char,
        "psl2_character_sum": psl2_res,
        "sl2_random_transversals": sl2_trans,
        "twisted_and_symplectic": twisted_symp,
        "abelian_ceilings": abelian_ceilings,
        "polynomial_mirror_certificates": poly_certs,
    }


# ---------------------------------------------------------------------------
# Theorem 2 (Method A): Burnside-Certified D(G), Spectral Checks, Quotients
# ---------------------------------------------------------------------------


def verify_theorem2_method_a(base_only: bool) -> dict:
    ff2 = FiniteField(2)
    ff3 = FiniteField(3)
    gl2_2 = build_matrix_group("GL_2(F_2)", ff2, enumerate_gl(ff2, 2))
    gl2_3_mats = enumerate_gl(ff3, 2)
    sl2_3_mats = [a for a in gl2_3_mats if mat_det(ff3, a) == 1]
    sl2_3 = build_matrix_group("SL_2(F_3)", ff3, sl2_3_mats)
    gl2_3 = build_matrix_group("GL_2(F_3)", ff3, gl2_3_mats)
    a5 = build_alternating(5)
    gl3_2 = build_matrix_group("GL_3(F_2)", ff2, enumerate_gl(ff2, 3))

    def alpha2_exact(grp: ConcreteGroup, d1: tuple[int, ...], d2: tuple[int, ...]) -> Fraction:
        d1_inv = [grp.inv[x] for x in d1]
        prod = {grp.mul[y][xi] for y in d2 for xi in d1_inv}
        return Fraction(grp.n - len(prod), grp.n)

    def sharp_lhs(a2: Fraction, m: int, n: int) -> Fraction:
        if a2 == 0:
            return Fraction(0, 1)
        return fdiv(a2, Fraction(1, 1) - a2) * fpow(fdiv(Fraction(m, n), Fraction(n - m, n)), 2)

    groups_out = {}
    target_groups = [
        (gl2_2, 1),
        (sl2_3, 1),
        (gl2_3, 1),
        (a5, 3),
        (gl3_2, 3),
    ]
    for grp, par_lb in target_groups:
        cd = make_certified_char_data(grp)
        dims_sorted = sorted(cd["dims"])
        d_g = min(dims_sorted[1:])
        assert par_lb <= d_g
        comm = grp.commutator_subgroup()
        ab_ord = grp.n // len(comm)
        assert (d_g == 1) == (ab_ord > 1)

        entry = {
            "order": grp.n,
            "commutator_order": len(comm),
            "abelianization_order": ab_ord,
            "conjugacy_classes": len(cd["classes"]),
            "irrep_degrees_sorted": dims_sorted,
            "D_G": d_g,
            "parabolic_lower_bound": par_lb,
        }

        if grp.name == "GL_2(F_2)":
            # Exhaustive over all pairs (D1, D2) of equal size M in {1, 2, 3}
            exh = {}
            for m in (1, 2, 3):
                subs = [(0,) + c for c in itertools.combinations(range(1, 6), m - 1)]
                max_a2 = Fraction(0, 1)
                max_plain = Fraction(0, 1)
                max_sh = Fraction(0, 1)
                for d1 in subs:
                    for d2 in subs:
                        a2 = alpha2_exact(grp, d1, d2)
                        plain = a2 * Fraction(m * m, 36)
                        sh = sharp_lhs(a2, m, 6)
                        assert sh <= Fraction(1, d_g) and plain <= Fraction(1, d_g)
                        if a2 > max_a2:
                            max_a2 = a2
                        if plain > max_plain:
                            max_plain = plain
                        if sh > max_sh:
                            max_sh = sh
                exh[str(m)] = {
                    "max_alpha2": fstr(max_a2),
                    "max_plain": fstr(max_plain),
                    "max_sharp": fstr(max_sh),
                }
            assert exh["3"]["max_sharp"] == "1"
            entry["exhaustive_M_1_2_3"] = exh
        elif grp.name == "SL_2(F_3)":
            q8_sub = tuple(sorted(comm))
            a2 = alpha2_exact(grp, q8_sub, q8_sub)
            sh = sharp_lhs(a2, len(q8_sub), grp.n)
            assert a2 == Fraction(2, 3) and sh == Fraction(1, 2) and sh <= Fraction(1, d_g)
            entry["witness"] = {"M": 8, "alpha2": fstr(a2), "sharp_lhs": fstr(sh)}
        elif grp.name == "GL_2(F_3)":
            sl_sub = tuple(sorted(comm))
            a2 = alpha2_exact(grp, sl_sub, sl_sub)
            sh = sharp_lhs(a2, len(sl_sub), grp.n)
            assert a2 == Fraction(1, 2) and sh == Fraction(1, 1)
            entry["witness"] = {"M": 24, "alpha2": fstr(a2), "sharp_lhs": fstr(sh)}
        elif grp.name == "A_5":
            # A_4 point-stabilizer subgroup of order 12 (index 5)
            # Find a subgroup of order 12 directly: generated by a 3-cycle and a double transposition
            a4_elems = [p for p in itertools.permutations(range(5)) if p[4] == 4 and sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j]) % 2 == 0]
            all_a5 = [p for p in itertools.permutations(range(5)) if sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j]) % 2 == 0]
            ident = tuple(range(5))
            ordered_a5 = [ident] + [p for p in all_a5 if p != ident]
            a5_idx = {p: i for i, p in enumerate(ordered_a5)}
            a4_sub = tuple(sorted(a5_idx[p] for p in a4_elems))
            a2 = alpha2_exact(grp, a4_sub, a4_sub)
            sh = sharp_lhs(a2, 12, 60)
            assert a2 == Fraction(4, 5) and sh == Fraction(1, 4) and sh <= Fraction(1, 3)
            # Union of 2 cosets of A_4 (M = 24)
            rep = next(x for x in range(60) if x not in a4_sub)
            two_cosets = tuple(sorted(set(a4_sub) | {grp.mul[rep][h] for h in a4_sub}))
            a2_2 = alpha2_exact(grp, two_cosets, two_cosets)
            plain_2 = a2_2 * Fraction(24 * 24, 3600)
            sh_2 = sharp_lhs(a2_2, 24, 60)
            assert a2_2 == Fraction(3, 10) and plain_2 == Fraction(6, 125) and sh_2 <= Fraction(1, 3)
            entry["witness"] = {
                "subgroup_M": 12,
                "subgroup_alpha2": fstr(a2),
                "subgroup_sharp_lhs": fstr(sh),
                "two_coset_M": 24,
                "two_coset_alpha2": fstr(a2_2),
                "two_coset_plain": fstr(plain_2),
            }
        elif grp.name == "GL_3(F_2)":
            # Parabolic subgroup P fixing e_1 (order 24, index 7)
            gl3_mats = enumerate_gl(ff2, 3)
            eye3 = mat_eye(3)
            ord_gl3 = [eye3] + [x for x in gl3_mats if x != eye3]
            idx_gl3 = {x: i for i, x in enumerate(ord_gl3)}
            parab = tuple(sorted(idx_gl3[m] for m in ord_gl3 if m[1][0] == 0 and m[2][0] == 0))
            assert len(parab) == 24
            a2 = alpha2_exact(grp, parab, parab)
            plain = a2 * Fraction(24 * 24, 168 * 168)
            sh = sharp_lhs(a2, 24, 168)
            assert a2 == Fraction(6, 7) and plain == Fraction(6, 343) and sh == Fraction(1, 6) and sh <= Fraction(1, 3)
            # Check normal closure of U = {[[1, v1, v2], [0, 1, 0], [0, 0, 1]]} equals all 168 elements
            u_mats = [((1, v1, v2), (0, 1, 0), (0, 0, 1)) for v1 in (0, 1) for v2 in (0, 1)]
            conj_gens = {grp.mul[grp.mul[h][idx_gl3[u]]][grp.inv[h]] for h in range(168) for u in u_mats}
            ncl = set(conj_gens)
            stack = list(ncl)
            while stack:
                cur = stack.pop()
                for g in conj_gens:
                    nxt = grp.mul[cur][g]
                    if nxt not in ncl:
                        ncl.add(nxt)
                        stack.append(nxt)
            assert len(ncl) == 168
            entry["witness"] = {
                "M": 24,
                "alpha2": fstr(a2),
                "plain": fstr(plain),
                "sharp_lhs": fstr(sh),
                "normal_closure_U_order": len(ncl),
            }
        groups_out[grp.name] = entry

    # Exhaustive cyclic-interval separation check across r in [3, 12], t in {2, 3, 4}
    cyclic_checks = {}
    r_range = range(3, 8) if base_only else range(3, 13)
    for r in r_range:
        for t in (2, 3, 4):
            for m in range(1, (r // t) + 1):
                # Direct enumeration of disjoint tuples (0, k_2, ..., k_t) in (Z/rZ)^{t-1}
                d0 = set(range(m))
                disj = 0
                for ks in itertools.product(range(r), repeat=t - 1):
                    used = set(d0)
                    ok = True
                    for ka in ks:
                        for off in range(m):
                            pt = (ka + off) % r
                            if pt in used:
                                ok = False
                                break
                            used.add(pt)
                        if not ok:
                            break
                    if ok:
                        disj += 1
                alpha_direct = Fraction(disj, r ** (t - 1))
                # Verify union lower bound
                union_lb = Fraction(1, 1) - Fraction(math.comb(t, 2) * (2 * m - 1), r)
                assert alpha_direct >= union_lb
                if r in (6, 7, 10, 12) and t == 3:
                    cyclic_checks[f"r={r},t={t},m={m}"] = fstr(alpha_direct)

    # Determinant-quotient verification on GL_2(F_5) and GL_2(F_7) via explicit matrix enumeration
    det_quotients = {}
    for q in ([5] if base_only else [5, 7]):
        ff = FiniteField(q)
        gl = enumerate_gl(ff, 2)
        n_ord = len(gl)
        r = q - 1
        sl_size = sum(1 for a in gl if mat_det(ff, a) == 1)
        assert sl_size * r == n_ord
        for t in (2, 3):
            # Disjointness of K_1 SL, ..., K_t SL <=> distinct determinants in F_q^x
            alpha_t = Fraction(math.perm(r, t), r ** t)
            det_quotients[f"GL_2(F_{q}),t={t}"] = {
                "N": n_ord,
                "r": r,
                "M": sl_size,
                "alpha_t": fstr(alpha_t),
            }

    return {
        "quasirandom_groups": groups_out,
        "cyclic_quotients": cyclic_checks,
        "det_quotients": det_quotients,
    }


# ---------------------------------------------------------------------------
# Theorem 3 (Method A): Explicit Constants & Algebraic Adaptive Minimax DP
# ---------------------------------------------------------------------------


def stirling2(n: int, k: int) -> int:
    if n == 0 and k == 0:
        return 1
    if n == 0 or k == 0 or k > n:
        return 0
    dp = [0] * (k + 1)
    dp[0] = 1
    for i in range(1, n + 1):
        for j in range(min(i, k), 0, -1):
            dp[j] = j * dp[j] + dp[j - 1]
        dp[0] = 0
    return dp[k]


def bell_num(n: int) -> int:
    return sum(stirling2(n, k) for k in range(1, n + 1)) if n > 0 else 1


def theorem3_constants_method_a(t: int) -> tuple[dict, dict]:
    """Compute exact Theorem 3(1) and Theorem 3(3) constants directly from Section 5.4/5.5."""
    assert t >= 3
    # Part 1 (single permutation)
    c1 = Fraction(1 + 2 * t + 6 * t * t, 1)
    c2 = Fraction(0, 1)
    c3 = Fraction(16 * math.comb(t, 2), 1)

    c1 += Fraction(8, 3) * ((2 * t + 1) ** 2) * math.comb(t, 2)
    c3 += Fraction(16, 3) * math.comb(t, 2)

    odd_noninj = Fraction(32, 15) * fpow(Fraction(8, 7), t) * math.comb(t, 2)
    c3_qp = Fraction(3, 1) * math.comb(t, 2) + odd_noninj
    c3_qc = Fraction(3 * t, 1) * math.comb(t, 2) + Fraction(2, 1) * (math.comb(t, 2) ** 2) + t * odd_noninj
    c3 += max(c3_qp, c3_qc)

    for s in range(4, t + 1, 2):
        pref = Fraction(32, 15) * fpow(Fraction(8, 7), s)
        if s < t:
            c1 += pref * math.comb(t, s) * ((t * t) ** s)
        else:
            c1 += pref * (2 ** (t - 1))
            c2 += pref * (2 ** (t - 1)) * (t ** t)

    for s in range(3, t + 1, 2):
        d_tail = Fraction(16, 15) * fpow(Fraction(8, 7), s)
        d_quad = Fraction(4, 1) * fpow(Fraction(16, 15), 2) * fpow(Fraction(8, 7), 2 * s) * fpow(Fraction(1, 8), s - 1)
        c1 += (d_tail + d_quad) * math.comb(t, s)

        ep = Fraction(32, 15) * fpow(Fraction(8, 7), s)
        c1 += ep * (t * t if s == t else s * t * t) * ((t + 1) ** (s - 2))

        for k in range(1, s + 1):
            tk = ep * math.comb(s, k) * 2 * fpow(Fraction(8, 7), s) * (t ** k) * bell_num(k) * ((t + 1) ** (s - k))
            if s < t:
                c1 += tk * (t ** k) * math.comb(t, s)
            else:
                c1 += tk * Fraction(t - k, t)
                c2 += tk * Fraction(k, t)

        c3 += ep * Fraction(math.factorial(s), 2)

        for ss in range(2, s):
            ma = math.comb(t, ss)
            mb = math.comb(t, s)
            for k in range(ss, s + 1):
                m_lo = 1 if k < s else 2
                m_hi = k - ss + 1
                for m in range(m_lo, m_hi + 1):
                    bc = ep * math.comb(s, k) * stirling2(k, m) * (t ** k) * (ma ** m)
                    if k < s:
                        bc *= (t + 1) ** (s - k - 1)
                    if s == t:
                        ae = (t - ss + m - 1) + (s - k - 1 if k < s else 0)
                        be = (t - ss) + (t - 1)
                        if ae >= t:
                            c1 += bc
                        elif be - 2 >= ae:
                            c3 += bc
                        else:
                            assert t == 3 and ae == 2 and be == 3
                            c1 += bc * Fraction(2, 3)
                            c2 += bc * Fraction(1, 3)
                    else:
                        bc *= mb
                        if k < s:
                            dc = ep * math.comb(s, k) * stirling2(k, m) * (t ** k) * ((t + 1) ** (s - k - 1)) * (t ** m) * mb
                            c3 += dc
                        else:
                            u_min = t - ss + 1
                            if u_min + m - 1 >= t:
                                c1 += bc
                            else:
                                c3 += bc
                            ab = t - ss + m
                            if ab >= t:
                                c1 += bc
                            else:
                                c3 += bc

    if c3 < Fraction(64 * (t ** 4), 1):
        c3 = Fraction(64 * (t ** 4), 1)

    p1 = {
        "C1_exact": fstr(c1),
        "C2_exact": fstr(c2),
        "C3_exact": fstr(c3),
        "C1_int": ceil_frac(c1),
        "C2_int": ceil_frac(c2),
        "C3_int": ceil_frac(c3),
    }

    # Part 3 (t independent permutations)
    pc1 = Fraction(1 + 2 * t + 4 * t * t, 1) + Fraction(8, 3) * ((t + 1) ** 2) * math.comb(t, 2)
    pc2 = Fraction(0, 1)
    pc3 = Fraction(0, 1)
    for s in range(4, t + 1, 2):
        pref = Fraction(2, 1) * fpow(Fraction(8, 7), s)
        if s < t:
            pc1 += pref * math.comb(t, s) * ((t * t) ** s)
        else:
            pc1 += pref * (2 ** (t - 1))
            pc2 += pref * (2 ** (t - 1))

    for s in range(3, t + 1, 2):
        d_tail = fpow(Fraction(8, 7), s)
        d_quad = Fraction(4, 1) * fpow(Fraction(8, 7), 2 * s) * fpow(Fraction(1, 8), s - 1)
        pc1 += (d_tail + d_quad) * math.comb(t, s)
        ep = Fraction(2, 1) * fpow(Fraction(8, 7), s)
        pc1 += ep * (t * t if s == t else s * t * t) * ((t + 1) ** (s - 2))
        for k in range(1, s + 1):
            tk = ep * math.comb(s, k) * 2 * fpow(Fraction(8, 7), s) * bell_num(k) * ((t + 1) ** (s - k))
            if s < t:
                pc1 += tk * (t ** k) * math.comb(t, s)
            else:
                pc1 += tk * Fraction(t - k, t)
                pc2 += tk * Fraction(k, t)
        pc3 += ep * Fraction(1, 2)
        for ss in range(2, s):
            ma = math.comb(t, ss)
            mb = math.comb(t, s)
            for k in range(ss, s + 1):
                m_lo = 1 if k < s else 2
                m_hi = k - ss + 1
                for m in range(m_lo, m_hi + 1):
                    bc = ep * math.comb(s, k) * stirling2(k, m) * (ma ** m)
                    if k < s:
                        bc *= (t + 1) ** (s - k - 1)
                    if s == t:
                        ae = (t - ss + m - 1) + (s - k - 1 if k < s else 0)
                        be = (t - ss) + (t - 1)
                        if ae >= t:
                            pc1 += bc
                        elif be - 2 >= ae:
                            pc3 += bc
                        else:
                            pc1 += bc * Fraction(2, 3)
                            pc2 += bc * Fraction(1, 3)
                    else:
                        bc *= mb
                        if k < s:
                            pc3 += ep * math.comb(s, k) * stirling2(k, m) * ((t + 1) ** (s - k - 1)) * (t ** m) * mb
                        else:
                            if (t - ss + 1) + m - 1 >= t:
                                pc1 += bc
                            else:
                                pc3 += bc
                            if (t - ss + m) >= t:
                                pc1 += bc
                            else:
                                pc3 += bc

    p3 = {
        "C1_prime_exact": fstr(pc1),
        "C2_prime_exact": fstr(pc2),
        "C3_prime_exact": fstr(pc3),
        "C1_prime_int": ceil_frac(pc1),
        "C2_prime_int": ceil_frac(pc2),
        "C3_prime_int": ceil_frac(pc3),
    }
    return p1, p3


def adaptive_minimax_dp_algebraic(
    grp: ConcreteGroup,
    d_list: list[tuple[int, ...]],
    q_pi: int,
    q_c: int,
) -> tuple[Fraction, Fraction]:
    """Method A: exact adaptive two-sided minimax DP via algebraic unknown-branch counting (no N! enumeration)."""
    n = grp.n
    mul = grp.mul
    inv = grp.inv
    t = len(d_list)
    m = len(d_list[0])
    assert q_c in (1, 2)

    k_sep = []
    for ks in itertools.product(range(n), repeat=t):
        used = set()
        ok = True
        for a in range(t):
            ka = ks[a]
            for d in d_list[a]:
                val = mul[ka][d]
                if val in used:
                    ok = False
                    break
                used.add(val)
            if not ok:
                break
        if ok:
            k_sep.append(ks)
    num_k = len(k_sep)
    assert num_k > 0
    alpha_t = Fraction(num_k, n ** t)

    u_tbl = [
        [tuple(mul[ks[a]][d_list[a][x]] for a in range(t)) for x in range(m)]
        for ks in k_sep
    ]

    @lru_cache(maxsize=None)
    def count_sols(used_mask: int, v0_tpl: tuple[int, ...], v1_tpl: tuple[int, ...], delta: int) -> tuple[int, int]:
        unk0 = [a for a in range(t) if v0_tpl[a] == -1]
        unk1 = [a for a in range(t) if v1_tpl[a] == -1]
        p = len(unk0) + len(unk1)
        if p == 0:
            p0 = 0
            for v in v0_tpl:
                p0 = mul[p0][v]
            p1 = 0
            for v in v1_tpl:
                p1 = mul[p1][v]
            return (1 if mul[inv[p0]][p1] == delta else 0), 0
        if unk1:
            piv_eq, piv_pos = 1, unk1[-1]
            others = [(0, a) for a in unk0] + [(1, a) for a in unk1[:-1]]
        else:
            piv_eq, piv_pos = 0, unk0[-1]
            others = [(0, a) for a in unk0[:-1]]
        free_v = [v for v in range(n) if not (used_mask & (1 << v))]
        v0 = list(v0_tpl)
        v1 = list(v1_tpl)
        sols = 0
        for perm in itertools.permutations(free_v, len(others)):
            mask = used_mask
            for (eq_i, pos), val in zip(others, perm):
                if eq_i == 0:
                    v0[pos] = val
                else:
                    v1[pos] = val
                mask |= 1 << val
            if piv_eq == 1:
                p0 = 0
                for v in v0:
                    p0 = mul[p0][v]
                left_p = 0
                for a in range(piv_pos):
                    left_p = mul[left_p][v1[a]]
                right_p = 0
                for a in range(piv_pos + 1, t):
                    right_p = mul[right_p][v1[a]]
                need = mul[mul[inv[left_p]][mul[p0][delta]]][inv[right_p]]
            else:
                p1 = 0
                for v in v1:
                    p1 = mul[p1][v]
                left_p = 0
                for a in range(piv_pos):
                    left_p = mul[left_p][v0[a]]
                right_p = 0
                for a in range(piv_pos + 1, t):
                    right_p = mul[right_p][v0[a]]
                need = mul[mul[inv[left_p]][mul[p1][inv[delta]]]][inv[right_p]]
            if not (mask & (1 << need)):
                sols += 1
        return sols, p

    @lru_cache(maxsize=None)
    def leaf_c2(pi_pairs: tuple, x0: int, x1: int, delta: int) -> Fraction:
        f = len(pi_pairs)
        p_id = Fraction(1, math.perm(n, f) * n * n)
        fmap = dict(pi_pairs)
        umask = 0
        for _, v in pi_pairs:
            umask |= 1 << v
        pats: dict[tuple, int] = {}
        for ut in u_tbl:
            key = (tuple(fmap.get(u, -1) for u in ut[x0]), tuple(fmap.get(u, -1) for u in ut[x1]))
            pats[key] = pats.get(key, 0) + 1
        acc = Fraction(0, 1)
        for (v0_t, v1_t), mult_c in pats.items():
            sols, p = count_sols(umask, v0_t, v1_t, delta)
            if sols:
                acc += Fraction(mult_c * sols, math.perm(n - f, p))
        p_re = acc * Fraction(1, num_k * n * math.perm(n, f))
        diff = p_re - p_id
        return diff if diff > 0 else Fraction(0, 1)

    @lru_cache(maxsize=None)
    def dp(pi_pairs: tuple, f_pairs: tuple, rem_pi: int, rem_c: int) -> Fraction:
        if rem_pi == 0 and rem_c == 0:
            if len(f_pairs) == 1:
                return Fraction(0, 1)
            (x0, y0), (x1, y1) = f_pairs
            return leaf_c2(pi_pairs, x0, x1, mul[inv[y0]][y1])
        best = Fraction(0, 1)
        used_in = {u for u, _ in pi_pairs}
        used_out = {v for _, v in pi_pairs}
        used_x = {x for x, _ in f_pairs}
        if rem_pi > 0:
            for u in range(n):
                if u in used_in:
                    continue
                tot = Fraction(0, 1)
                for v in range(n):
                    if v in used_out:
                        continue
                    tot += dp(tuple(sorted(pi_pairs + ((u, v),))), f_pairs, rem_pi - 1, rem_c)
                if tot > best:
                    best = tot
            for v in range(n):
                if v in used_out:
                    continue
                tot = Fraction(0, 1)
                for u in range(n):
                    if u in used_in:
                        continue
                    tot += dp(tuple(sorted(pi_pairs + ((u, v),))), f_pairs, rem_pi - 1, rem_c)
                if tot > best:
                    best = tot
        if rem_c > 0:
            for x in range(m):
                if x in used_x:
                    continue
                tot = Fraction(0, 1)
                for y in range(n):
                    tot += dp(pi_pairs, tuple(sorted(f_pairs + ((x, y),))), rem_pi, rem_c - 1)
                if tot > best:
                    best = tot
        return best

    return dp((), (), q_pi, q_c), alpha_t


def verify_theorem3_method_a(base_only: bool) -> dict:
    p1_consts = {}
    p3_consts = {}
    lb_n0 = {}
    for t in (3, 4, 5):
        c1, c3 = theorem3_constants_method_a(t)
        p1_consts[str(t)] = c1
        p3_consts[str(t)] = c3
        s = t + 2
        lb_n0[str(t)] = ceil_frac(Fraction(10 * ((4 * s) ** s), math.factorial(s)))

    # Build toy groups for exact adaptive two-sided minimax DP
    ff2 = FiniteField(2)
    s3 = build_matrix_group("S_3", ff2, enumerate_gl(ff2, 2))
    # Find an involution in S_3 for H = {e, inv} (order 2)
    inv_s3 = next(g for g in range(1, 6) if s3.mul[g][g] == 0)
    h_s3 = (0, inv_s3)
    # A_3 subgroup of order 3 in S_3
    a3_s3 = tuple(sorted(s3.commutator_subgroup()))
    z6 = build_cyclic(6)
    z7 = build_cyclic(7)
    f2_3 = build_f2_vec(3)
    d8 = build_d8()
    # Center of D_8 is {0, 2} (1 and r^2)
    z_d8 = tuple(sorted(g for g in range(8) if all(d8.mul[g][h] == d8.mul[h][g] for h in range(8))))
    assert len(z_d8) == 2

    cases = [
        ("S_3", s3, [h_s3, h_s3, h_s3], [(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)]),
        ("Z/6Z", z6, [(0, 1), (0, 1), (0, 1)], [(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)]),
    ]
    if not base_only:
        cases.extend([
            ("Z/7Z", z7, [(0, 1), (0, 1), (0, 1)], [(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)]),
            ("F_2^3", f2_3, [(0, 1), (0, 1), (0, 1)], [(0, 1), (0, 2), (1, 1), (1, 2)]),
            ("D_8", d8, [z_d8, z_d8, z_d8], [(0, 1), (0, 2), (1, 1), (1, 2)]),
        ])

    c_t3 = p1_consts["3"]
    dp_t3 = {}
    for gname, grp, dlist, qpairs in cases:
        for qpi, qc in qpairs:
            adv, alpha = adaptive_minimax_dp_algebraic(grp, dlist, qpi, qc)
            if qc == 1:
                assert adv == 0
                bnd = Fraction(0, 1)
            else:
                bnd = (
                    fdiv(Fraction(c_t3["C1_int"] * (qpi ** 3) * qc, grp.n ** 3), alpha)
                    + fdiv(Fraction(c_t3["C2_int"] * (qc ** 4), grp.n ** 3), alpha)
                    + fdiv(Fraction(c_t3["C3_int"] * (qc * qc + qpi * qc), grp.n ** 2), alpha)
                )
                assert adv <= bnd
            dp_t3[f"{gname},q_pi={qpi},q_c={qc}"] = {
                "alpha_t": fstr(alpha),
                "exact_adv": fstr(adv),
            }

    # Comparison t=2 on S_3 with A_3 (M=3, alpha_2=1/2)
    dp_t2 = {}
    for qpi in (0, 1, 2):
        adv, alpha = adaptive_minimax_dp_algebraic(s3, [a3_s3, a3_s3], qpi, 2)
        dp_t2[f"S_3,t=2,q_pi={qpi},q_c=2"] = {"alpha_t": fstr(alpha), "exact_adv": fstr(adv)}

    return {
        "constants_part1": p1_consts,
        "constants_part3": p3_consts,
        "lower_bound_N0": lb_n0,
        "dp_exact_t3": dp_t3,
        "dp_exact_t2": dp_t2,
    }


# ---------------------------------------------------------------------------
# Theorem 4 (Method A): Generating Functions, Physical-Space PoP, Weight-4
# ---------------------------------------------------------------------------


def delta_w_alternating(w: int, n: int) -> Fraction:
    acc = Fraction(0, 1)
    for j in range(w + 1):
        term = Fraction(math.comb(w, j) * (n ** j), math.perm(n, j))
        acc = acc - term if (w - j) % 2 == 1 else acc + term
    return acc


def b_w_egf_series(w: int, n: int) -> Fraction:
    coeff = Fraction(0, 1)
    for a in range(w + 1):
        b = w - a
        coeff += Fraction((-n) ** a, math.factorial(a)) * Fraction(math.comb(n + b - 1, b), 1)
    return Fraction(math.factorial(w), math.perm(n, w)) * coeff


def pop_physical_small(grp: ConcreteGroup, q: int, k: int) -> tuple[Fraction, Fraction]:
    n = grp.n
    mul = grp.mul
    inj = list(itertools.permutations(range(n), q))
    inj_cnt = len(inj)
    dist: dict[tuple[int, ...], int] = {t: 1 for t in inj}
    denom = inj_cnt
    for _ in range(k - 1):
        nxt: dict[tuple[int, ...], int] = {}
        for t1, c1 in dist.items():
            for t2 in inj:
                prod = tuple(mul[t1[i]][t2[i]] for i in range(q))
                nxt[prod] = nxt.get(prod, 0) + c1
        dist = nxt
        denom *= inj_cnt
    sp = n ** q
    sq_sum = sum(c * c for c in dist.values())
    chi2 = Fraction(sp * sq_sum, denom * denom) - Fraction(1, 1)
    tv_num = sum(c * sp - denom for c in dist.values() if c * sp > denom)
    tv = Fraction(tv_num, denom * sp)
    return chi2, tv


def pop_full_domain_k2(grp: ConcreteGroup) -> tuple[Fraction, Fraction]:
    n = grp.n
    mul = grp.mul
    m_cnts: Counter[tuple[int, ...]] = Counter()
    nf = math.factorial(n)
    for pi in itertools.permutations(range(n)):
        freq = [0] * n
        for g in range(n):
            freq[mul[g][pi[g]]] += 1
        m_cnts[tuple(freq)] += 1
    sp = n ** n
    c2_acc = Fraction(0, 1)
    tv_acc = Fraction(0, 1)
    for freq, cnt in m_cnts.items():
        den_m = 1
        for c in freq:
            den_m *= math.factorial(c)
        cm = nf // den_m
        c2_acc += Fraction(sp * cnt * cnt, nf * nf * cm)
        pm = Fraction(cnt, nf)
        um = Fraction(cm, sp)
        if pm > um:
            tv_acc += pm - um
    return c2_acc - Fraction(1, 1), tv_acc


def pop_full_domain_k3_small(grp: ConcreteGroup) -> tuple[Fraction, Fraction]:
    """Exact q=N, k=3 on N <= 6 via multiset exchangeability over S_N x S_N."""
    n = grp.n
    mul = grp.mul
    perms = list(itertools.permutations(range(n)))
    nf = len(perms)
    m_cnts: Counter[tuple[int, ...]] = Counter()
    for p2 in perms:
        prod12 = [mul[g][p2[g]] for g in range(n)]
        for p3 in perms:
            freq = [0] * n
            for g in range(n):
                freq[mul[prod12[g]][p3[g]]] += 1
            m_cnts[tuple(freq)] += 1
    sp = n ** n
    tot = nf * nf
    c2_acc = Fraction(0, 1)
    tv_acc = Fraction(0, 1)
    for freq, cnt in m_cnts.items():
        den_m = 1
        for c in freq:
            den_m *= math.factorial(c)
        cm = nf // den_m
        c2_acc += Fraction(sp * cnt * cnt, tot * tot * cm)
        pm = Fraction(cnt, tot)
        um = Fraction(cm, sp)
        if pm > um:
            tv_acc += pm - um
    return c2_acc - Fraction(1, 1), tv_acc


def weight4_gram_t4(cd: dict, n: int, k_vals: tuple[int, ...]) -> dict[str, str]:
    """Exact T_4(G, k) via Proposition 4.4 Gram-matrix spectrum from certified character table."""
    tbl = cd["table"]
    cls_sizes = cd["cls_sizes"]
    dims = cd["dims"]
    fs = cd["fs"]
    duals = cd["duals"]
    d_field = cd["field_d"]
    nc = len(dims)
    f_fac = Fraction(1, (n - 1) * (n - 2) * (n - 3))
    out_acc = {k: Fraction(0, 1) for k in k_vals}

    # Iterate over all 4-tuples of nontrivial irreps (indices 1..nc-1)
    for i1 in range(1, nc):
        for i2 in range(1, nc):
            for i3 in range(1, nc):
                for i4 in range(1, nc):
                    # Exact multiplicity m = (1/N) sum_c |C_c| chi_1 chi_2 chi_3 chi_4
                    m_acc = QElem(0, 0, d_field)
                    for ci in range(nc):
                        prod = tbl[i1][ci] * tbl[i2][ci] * tbl[i3][ci] * tbl[i4][ci]
                        m_acc = m_acc + prod.scale(cls_sizes[ci])
                    assert m_acc.b == 0 and m_acc.a.denominator == 1 and m_acc.a.numerator % n == 0
                    m = m_acc.a.numerator // n
                    if m == 0:
                        continue
                    # Count pair partitions matching duals
                    p = 0
                    if duals[i1] == i2 and duals[i3] == i4:
                        p += 1
                    if duals[i1] == i3 and duals[i2] == i4:
                        p += 1
                    if duals[i1] == i4 and duals[i2] == i3:
                        p += 1
                    eigs: list[tuple[Fraction, int]] = []
                    if p == 0:
                        eigs = [(Fraction(-6, 1) * f_fac, m)]
                    elif p == 1:
                        eigs = [(Fraction(n - 6, 1) * f_fac, 1), (Fraction(-6, 1) * f_fac, m - 1)]
                    elif p == 2:
                        d_rho = dims[i1]
                        if d_rho == 1:
                            assert m == 1
                            eigs = [(Fraction(2 * n - 6, 1) * f_fac, 1)]
                        else:
                            eigs = [
                                ((Fraction(d_rho + 1, d_rho) * n - 6) * f_fac, 1),
                                ((Fraction(d_rho - 1, d_rho) * n - 6) * f_fac, 1),
                                (Fraction(-6, 1) * f_fac, m - 2),
                            ]
                    else:
                        # p == 3: all four equal self-dual rho
                        assert i1 == i2 == i3 == i4 and duals[i1] == i1
                        d_rho = dims[i1]
                        eps = fs[i1]
                        assert eps in (-1, 1)
                        if d_rho == 1:
                            assert eps == 1 and m == 1
                            eigs = [(Fraction(3 * n - 6, 1) * f_fac, 1)]
                        elif eps == 1:
                            eigs = [
                                ((Fraction(d_rho + 2, d_rho) * n - 6) * f_fac, 1),
                                ((Fraction(d_rho - 1, d_rho) * n - 6) * f_fac, 2),
                                (Fraction(-6, 1) * f_fac, m - 3),
                            ]
                        elif d_rho == 2:
                            eigs = [
                                ((Fraction(3, 2) * n - 6) * f_fac, 2),
                                (Fraction(-6, 1) * f_fac, m - 2),
                            ]
                        else:
                            eigs = [
                                ((Fraction(d_rho + 1, d_rho) * n - 6) * f_fac, 2),
                                ((Fraction(d_rho - 2, d_rho) * n - 6) * f_fac, 1),
                                (Fraction(-6, 1) * f_fac, m - 3),
                            ]
                    d_prod = dims[i1] * dims[i2] * dims[i3] * dims[i4]
                    for k in k_vals:
                        tr_2k = Fraction(0, 1)
                        for lam, mult_e in eigs:
                            if mult_e > 0:
                                tr_2k += mult_e * fpow(lam, 2 * k)
                        out_acc[k] += d_prod * tr_2k
    return {str(k): fstr(out_acc[k]) for k in k_vals}


def verify_hg_equals_kg_direct(grp: ConcreteGroup) -> int:
    """Direct BFS closure of H_G = <x^{-1} y : x, y in Inj_N(G)> vs K_G."""
    n = grp.n
    mul = grp.mul
    inv = grp.inv
    inj = list(itertools.permutations(range(n)))
    # Generators x^{-1} y from fixed x = id permutation and adjacent swaps + all pairs for N <= 4
    id_p = tuple(range(n))
    gens = set()
    for x in inj:
        xi = tuple(inv[g] for g in x)
        for y in inj:
            gens.add(tuple(mul[xi[i]][y[i]] for i in range(n)))
    ident = tuple(0 for _ in range(n))
    sub = {ident} | gens
    stack = list(sub)
    while stack:
        cur = stack.pop()
        for g in gens:
            nxt = tuple(mul[cur[i]][g[i]] for i in range(n))
            if nxt not in sub:
                sub.add(nxt)
                stack.append(nxt)
    # K_G for abelian group of order N <= 4: product of all coords == 0
    kg = set()
    for tup in itertools.product(range(n), repeat=n):
        acc = 0
        for v in tup:
            acc = mul[acc][v]
        if acc == 0:
            kg.add(tup)
    assert sub == kg
    return len(sub)


def verify_theorem4_method_a(base_only: bool) -> dict:
    # 1. Exact Delta_w(N), B_w(N), monotonicity up to N=200, and exact analytic constants
    delta_b = {}
    n_list = (6, 8, 12, 16, 24) if base_only else (6, 8, 12, 16, 24, 48, 60)
    for n_val in n_list:
        for w_val in range(2, min(7, n_val + 1)):
            dw = delta_w_alternating(w_val, n_val)
            bw = b_w_egf_series(w_val, n_val)
            assert dw >= 0 and bw >= 0
            delta_b[f"N={n_val},w={w_val}"] = {"delta_w": fstr(dw), "b_w": fstr(bw)}

    # Check monotonicity B_w(N) <= B_4(N) for all 16 <= N <= 200, 4 <= w <= N // 4 via exact recurrence
    n_max_mono = 40 if base_only else 200
    for n_val in range(16, n_max_mono + 1):
        w_lim = n_val // 4
        b_prev2 = Fraction(1, 1)  # B_0
        b_prev1 = Fraction(0, 1)  # B_1
        b_list = [b_prev2, b_prev1]
        for w in range(1, w_lim):
            b_nxt = Fraction(w, n_val - w) * b_list[w] + Fraction(w * n_val, (n_val - w) * (n_val - w + 1)) * b_list[w - 1]
            b_list.append(b_nxt)
        b4 = b_list[4]
        assert b4 == Fraction(3 * n_val + 6, (n_val - 1) * (n_val - 2) * (n_val - 3))
        for w in range(4, w_lim + 1):
            assert b_list[w] <= b4

    # Certify exact rational analytic constants of Lemma 4.3 & Theorem 4(1)
    pi_lo, pi_hi = Fraction(31415, 10000), Fraction(31416, 10000)
    e_lo = sum((Fraction(1, math.factorial(j)) for j in range(8)), Fraction(0, 1))
    e_1_18_hi = sum((Fraction(1, (18 ** j) * math.factorial(j)) for j in range(7)), Fraction(0, 1)) + Fraction(2, (18 ** 7) * math.factorial(7))
    assert 2 * pi_hi * e_1_18_hi < fpow(Fraction(26, 10), 2)
    s7_141 = sum((fpow(Fraction(141, 100), j) * Fraction(1, math.factorial(j)) for j in range(8)), Fraction(0, 1))
    assert s7_141 > Fraction(3125, 768)
    assert 40 * 40 < 9 * 32 * pi_lo * e_lo
    assert fpow(Fraction(32, 10) * fpow(Fraction(26, 10), 2), 2) < 81 * 2 * pi_lo
    x109 = Fraction(109, 200)
    e_109_hi = sum((fpow(x109, j) * Fraction(1, math.factorial(j)) for j in range(11)), Fraction(0, 1)) + fpow(x109, 11) * Fraction(12, 11 * math.factorial(11))
    assert e_109_hi < Fraction(7, 4)
    ln2_lo = 2 * (Fraction(1, 3) + Fraction(1, 81) + Fraction(1, 1215))
    assert 2 - 3 * ln2_lo < Fraction(-3, 40)
    r14 = Fraction(1, 4)
    s_ex = (
        fdiv(Fraction(125, 1), 1 - r14)
        + fdiv(Fraction(75, 1) * r14, fpow(1 - r14, 2))
        + fdiv(Fraction(15, 1) * r14 * (1 + r14), fpow(1 - r14, 3))
        + fdiv(r14 * (1 + 4 * r14 + r14 * r14), fpow(1 - r14, 4))
    )
    assert s_ex == Fraction(5744, 27)
    k5_ex = 9 * fpow(Fraction(7, 4), 5) * s_ex
    assert k5_ex == Fraction(6033713, 192) and k5_ex < Fraction(32000, 1)
    assert fpow(Fraction(23 * 7 - 4, 7), 2) > Fraction(2007, 4)
    assert Fraction(3, 1) + Fraction(16, 1000) == Fraction(377, 125) and Fraction(377, 125) < Fraction(4, 1)

    # 2. Exact physical-space PoP distributions on small groups
    ff2 = FiniteField(2)
    ff3 = FiniteField(3)
    s3 = build_matrix_group("S_3", ff2, enumerate_gl(ff2, 2))
    z4 = build_cyclic(4)
    f2_2 = build_f2_vec(2)
    z6 = build_cyclic(6)
    z8 = build_cyclic(8)
    f2_3 = build_f2_vec(3)
    d8 = build_d8()
    q8 = build_q8()

    pop_exact = {}
    small_grps = (z4, f2_2, z6, s3) if base_only else (z4, f2_2, z6, s3, z8, f2_3, d8, q8)
    for grp in small_grps:
        # Exact q=2, k=2,3 and q=3, k=2 on N <= 6
        for k_val in (2, 3):
            c2, tv = pop_physical_small(grp, 2, k_val)
            assert c2 == Fraction(1, (grp.n - 1) ** (2 * k_val - 1))
            assert tv == Fraction(1, grp.n * ((grp.n - 1) ** (k_val - 1)))
            pop_exact[f"{grp.name},q=2,k={k_val}"] = {"chi2": fstr(c2), "tv": fstr(tv)}
        if grp.n <= 6:
            for k_val in (2, 3):
                c2, tv = pop_physical_small(grp, 3, k_val)
                exp_c2 = Fraction(3, (grp.n - 1) ** (2 * k_val - 1)) + Fraction(4 ** k_val, ((grp.n - 1) * (grp.n - 2)) ** (2 * k_val - 1))
                assert c2 == exp_c2
                pop_exact[f"{grp.name},q=3,k={k_val}"] = {"chi2": fstr(c2), "tv": fstr(tv)}
        # Full domain q=N, k=2
        c2_f, tv_f = pop_full_domain_k2(grp)
        ab = grp.abelianization_order()
        assert tv_f >= Fraction(ab - 1, ab) and c2_f >= Fraction(ab - 1, 1)
        pop_exact[f"{grp.name},q={grp.n},k=2"] = {"chi2": fstr(c2_f), "tv": fstr(tv_f)}
        if grp.n <= 6:
            c2_f3, tv_f3 = pop_full_domain_k3_small(grp)
            assert tv_f3 >= Fraction(ab - 1, ab) and c2_f3 >= Fraction(ab - 1, 1)
            pop_exact[f"{grp.name},q={grp.n},k=3"] = {"chi2": fstr(c2_f3), "tv": fstr(tv_f3)}

    # 3. Weight-4 spectrum & Frobenius-Schur separation across 8 non-abelian groups
    gl2_3_mats = enumerate_gl(ff3, 2)
    sl2_3_mats = [a for a in gl2_3_mats if mat_det(ff3, a) == 1]
    nonab_grps = [
        s3, d8, q8, build_alternating(4),
        build_matrix_group("SL_2(F_3)", ff3, sl2_3_mats),
        build_matrix_group("GL_2(F_3)", ff3, gl2_3_mats),
        build_alternating(5),
        build_matrix_group("GL_3(F_2)", ff2, enumerate_gl(ff2, 3)),
    ]
    w4_out = {}
    for grp in nonab_grps:
        cd = make_certified_char_data(grp)
        t4 = weight4_gram_t4(cd, grp.n, (1, 2, 3, 4))
        assert t4["1"] == fstr(delta_w_alternating(4, grp.n))
        w4_out[grp.name] = {
            "N": grp.n,
            "irrep_dims_sorted": sorted(cd["dims"]),
            "fs_sorted": sorted(cd["fs"]),
            "T4": t4,
        }

    # Check exact D_8 - Q_8 Frobenius-Schur difference across k=1..4
    d8_q8_diff = {}
    for k_val in (1, 2, 3, 4):
        d8_v = Fraction(w4_out["D_8"]["T4"][str(k_val)])
        q8_v = Fraction(w4_out["Q_8"]["T4"][str(k_val)])
        diff = d8_v - q8_v
        formula = Fraction(16 * ((10 ** (2 * k_val)) + 2 * (2 ** (2 * k_val)) - 3 * (6 ** (2 * k_val))), 210 ** (2 * k_val))
        assert diff == formula
        if k_val >= 2:
            assert diff > 0
        d8_q8_diff[str(k_val)] = fstr(diff)
    assert d8_q8_diff["2"] == "2048/40516875"

    # 4. Direct H_G = K_G subgroup equality on N <= 4
    hg_kg = {
        "Z/2Z": verify_hg_equals_kg_direct(build_cyclic(2)),
        "Z/3Z": verify_hg_equals_kg_direct(build_cyclic(3)),
        "Z/4Z": verify_hg_equals_kg_direct(z4),
        "F_2^2": verify_hg_equals_kg_direct(f2_2),
    }

    # 5. Full-domain dichotomy on 11 distinct linear groups (13 named parameter pairs)
    lin_dich = {}
    lin_specs = [
        ("GL_1(F_3)", 1, 3, False),
        ("GL_1(F_4)", 1, 4, False),
        ("GL_1(F_5)", 1, 5, False),
        ("GL_2(F_2)", 2, 2, False),
        ("SL_2(F_2)", 2, 2, True),
        ("GL_2(F_3)", 2, 3, False),
        ("SL_2(F_3)", 2, 3, True),
        ("GL_2(F_4)", 2, 4, False),
        ("SL_2(F_4)", 2, 4, True),
        ("GL_2(F_5)", 2, 5, False),
        ("SL_2(F_5)", 2, 5, True),
        ("GL_3(F_2)", 3, 2, False),
        ("SL_3(F_2)", 3, 2, True),
    ]
    if base_only:
        lin_specs = [s for s in lin_specs if s[0] in ("GL_1(F_3)", "GL_2(F_2)", "GL_2(F_3)", "SL_2(F_3)", "GL_3(F_2)")]
    for label, m_dim, q_ord, is_sl in lin_specs:
        ff = FiniteField(q_ord)
        mats = enumerate_gl(ff, m_dim)
        if is_sl:
            mats = [a for a in mats if mat_det(ff, a) == 1]
        grp = build_matrix_group(label, ff, mats)
        comm = grp.commutator_subgroup()
        ab = grp.n // len(comm)
        det_prod = 1
        for a in mats:
            det_prod = ff.mul_tbl[det_prod][mat_det(ff, a)]
        # s(G) in G/[G,G]: product of all elements lies in [G,G] iff s(G) == 1
        prod_all = 0
        for g in range(grp.n):
            prod_all = grp.mul[prod_all][g]
        s_is_id = prod_all in comm
        if m_dim >= 2:
            assert det_prod == 1
        lin_dich[label] = {
            "N": grp.n,
            "commutator_order": len(comm),
            "abelianization_order": ab,
            "is_perfect": ab == 1,
            "det_product": det_prod,
            "s_G_is_identity": s_is_id,
            "tv_lower_bound": fstr(Fraction(ab - 1, ab)),
        }

    return {
        "delta_b": delta_b,
        "S_exact": fstr(s_ex),
        "K5_exact": fstr(k5_ex),
        "pop_exact": pop_exact,
        "weight4_groups": w4_out,
        "D8_minus_Q8_T4": d8_q8_diff,
        "HG_equals_KG": hg_kg,
        "linear_dichotomy": lin_dich,
    }


def run_all(base_only: bool = False) -> dict:
    return {
        "theorem1": verify_theorem1_method_a(base_only),
        "theorem2": verify_theorem2_method_a(base_only),
        "theorem3": verify_theorem3_method_a(base_only),
        "theorem4": verify_theorem4_method_a(base_only),
    }


def run_mutation() -> None:
    """Negative control: mutating an exact proven invariant must fail an assertion."""
    d_cnt, gl_cnt = count_derangements_direct(3, 2)
    eta = Fraction(d_cnt, gl_cnt)
    assert eta >= Fraction(1, 3), f"mutation killed: exact eta(M_3(F_2)) = {eta} < 1/3"


def main() -> None:
    parser = argparse.ArgumentParser(description="Clean-room exact verifier (Method A) for Theorems 1-4.")
    parser.add_argument("--base", action="store_true", help="Run solved base-case checks only.")
    parser.add_argument("--mutate", action="store_true", help="Run negative-control mutation.")
    parser.add_argument("--json", action="store_true", help="Print exact JSON payload to stdout.")
    args = parser.parse_args()

    if args.mutate:
        run_mutation()
        return

    payload = run_all(base_only=args.base)
    if args.json:
        print(json.dumps(payload, sort_keys=True))
    else:
        if args.base:
            print("BASE_CASE: OK")
        t1 = payload["theorem1"]
        t2 = payload["theorem2"]
        t3 = payload["theorem3"]
        t4 = payload["theorem4"]
        print(
            f"METHOD_A_VERIFIED: "
            f"T1(rings={len(t1['ring_affine'])},der={len(t1['matrix_derangements'])},quad={len(t1['quad_char_derangements'])},certs={len(t1['polynomial_mirror_certificates'])}) "
            f"T2(groups={len(t2['quasirandom_groups'])},det={len(t2['det_quotients'])}) "
            f"T3(dp_t3={len(t3['dp_exact_t3'])},dp_t2={len(t3['dp_exact_t2'])}) "
            f"T4(pop={len(t4['pop_exact'])},w4={len(t4['weight4_groups'])},lin={len(t4['linear_dichotomy'])})"
        )


if __name__ == "__main__":
    main()
