"""Exact checks for Laza's beta family (six variables).

Normalized form (polarized entries, all others zero up to permutation):
  T044 = T115 = T025 = T134 = 1,  T222 = a, T223 = b, T233 = c, T333 = d,
i.e. F = 3 x0 x4^2 + 3 x1^2 x5 + 6 x0 x2 x5 + 6 x1 x3 x4
       + a x2^3 + 3b x2^2 x3 + 3c x2 x3^2 + d x3^3.

Checks (each line printed only after its assertions hold):
 1. For u = t x2 + x3 the 55 x 55 projected flattening form, restricted to the
    complement C of nonstable_lib, pairs torus weight h only with weight -h
    (torus weights (2,1,0,0,-1,-2)), identically in (a,b,c,d,t).
 2. The weight blocks h = 0,...,5 have sizes 9,9,6,5,2,1 and determinants
       2(-b+ct)[(ac-b^2)-(ad-b(c-1))t+(bd-c(c-1))t^2],  -c+dt,  -1,  c-dt-1,  1,  1
    as polynomials in Z[a,b,c,d,t] (proved by evaluation on a grid that is
    unisolvent for the per-variable degree bounds computed from the entries).
 3. The degree-ten invariant P vanishes at F(0,0,0,0), F(0,0,1,0), at
    F(s,0,0,1) for s=0..3 and on the curve F(s^2(1+s), s(1+s), 1+s, 1) for s=0..10.
 4. h(F,u0) = dP_F(u0^3) is nonzero at one point of each of the four curves
    (s,0,0,1), (s,1,0,0), (s,1,1,0), (s^2(1+s), s(1+s), 1+s, 1), with u0 = t0 x2 + x3.
 5. Control: F(1,2,3,5) has flattening rank 55 at some u = t x2 + x3.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import sys
import time
from itertools import product

from nonstable_lib import (N, PAIRS, TRIPLES, _wedge_sign, add_cube, det_bareiss,
                           degree_ten_status, flattening_form, rank_mod_p, BIG_PRIME)

VARS = 5  # a, b, c, d, t


# ------------------------------------------------------------ tiny polynomial ring Z[a,b,c,d,t]
class Poly:
    __slots__ = ("c",)

    def __init__(self, c=None):
        self.c = {k: v for k, v in (c or {}).items() if v}

    @staticmethod
    def const(n):
        return Poly({(0,) * VARS: n}) if n else Poly()

    @staticmethod
    def var(i):
        e = [0] * VARS
        e[i] = 1
        return Poly({tuple(e): 1})

    def __add__(self, o):
        o = o if isinstance(o, Poly) else Poly.const(o)
        r = dict(self.c)
        for k, v in o.c.items():
            r[k] = r.get(k, 0) + v
        return Poly(r)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.c.items()})

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Poly) else Poly.const(o)))

    def __mul__(self, o):
        o = o if isinstance(o, Poly) else Poly.const(o)
        r = {}
        for k1, v1 in self.c.items():
            for k2, v2 in o.c.items():
                k = tuple(x + y for x, y in zip(k1, k2))
                r[k] = r.get(k, 0) + v1 * v2
        return Poly(r)

    __rmul__ = __mul__

    def is_zero(self):
        return not self.c

    def degs(self):
        return [max((k[i] for k in self.c), default=0) for i in range(VARS)]

    def ev(self, pt):
        s = 0
        for k, v in self.c.items():
            term = v
            for x, e in zip(pt, k):
                if e:
                    term *= x ** e
            s += term
        return s


A, B, C, D, TT = (Poly.var(i) for i in range(VARS))


def beta_entries(a, b, c, d):
    return {(0, 4, 4): 1, (1, 1, 5): 1, (0, 2, 5): 1, (1, 3, 4): 1,
            (2, 2, 2): a, (2, 2, 3): b, (2, 3, 3): c, (3, 3, 3): d}


WEIGHTS = (2, 1, 0, 0, -1, -2)


def symbolic_form():
    """Symbolic beta_{F,u} on C for u = t x2 + x3 (pivot index 3)."""
    T = beta_entries(A, B, C, D)

    def tent(i, j, k):
        return T.get(tuple(sorted((i, j, k))), 0)

    p = 3
    R = [i for i in range(N) if i != p]          # (0,1,2,4,5)
    pi = {c: [Poly() for _ in range(5)] for c in range(N)}
    for c in range(N):
        if c == p:
            pi[c][R.index(2)] = -TT                # -u_2 q_(index of x2); u_p = 1
        else:
            pi[c][R.index(c)] = Poly.const(1)
    deleted = set()
    for k in range(5):
        m = (k + 1) % 5
        deleted.add((R[m], tuple(sorted((k, m)))))
    basis = [(a, pr) for a in range(N) for pr in PAIRS if (a, pr) not in deleted]
    n = len(basis)
    M = [[Poly() for _ in range(n)] for _ in range(n)]
    for r in range(n):
        a, first = basis[r]
        for col in range(r, n):
            b, second = basis[col]
            if set(first) & set(second):
                continue
            k = next(k for k in range(5) if k not in first and k not in second)
            sign = _wedge_sign(first, k, second)
            val = Poly()
            for cc in range(N):
                coef = pi[cc][k]
                if coef.is_zero():
                    continue
                t = tent(a, b, cc)
                if isinstance(t, int) and t == 0:
                    continue
                val = val + (sign * coef) * t
            M[r][col] = val
            M[col][r] = val
    weight = []
    for (a, (i, j)) in basis:
        weight.append(-WEIGHTS[a] + WEIGHTS[R[i]] + WEIGHTS[R[j]])
    return basis, M, weight


def expected_blocks():
    m0 = A * C - B * B
    m1 = A * D - B * (C - 1)
    m2 = B * D - C * (C - 1)
    return {0: 2 * (-B + C * TT) * (m0 - m1 * TT + m2 * TT * TT),
            1: -C + D * TT, 2: Poly.const(-1), 3: C - D * TT - 1,
            4: Poly.const(1), 5: Poly.const(1)}


def check_blocks():
    basis, M, weight = symbolic_form()
    n = len(basis)
    for r in range(n):
        for c in range(n):
            if weight[r] + weight[c] != 0:
                assert M[r][c].is_zero(), ("off-weight entry", r, c)
    print("ok: every entry pairing weights h and h' with h+h' != 0 vanishes identically")
    exp = expected_blocks()
    sizes = {}
    for h in range(0, 6):
        rows = [r for r in range(n) if weight[r] == h]
        cols = [c for c in range(n) if weight[c] == -h]
        assert len(rows) == len(cols)
        sizes[h] = len(rows)
        blk = [[M[r][c] for c in cols] for r in rows]
        # per-variable degree bound of the determinant: sum over rows of the
        # maximal degree of an entry in that row
        bound = [0] * VARS
        for row in blk:
            for v in range(VARS):
                bound[v] += max(e.degs()[v] for e in row)
        ed = exp[h].degs()
        bound = [max(x, y) for x, y in zip(bound, ed)]
        # a tensor grid of (bound_v + 1) points per variable is unisolvent
        npts = 1
        for x in bound:
            npts *= x + 1
        count = 0
        for pt in product(*[range(x + 1) for x in bound]):
            num = [[e.ev(pt) for e in row] for row in blk]
            assert det_bareiss(num) == exp[h].ev(pt), (h, pt)
            count += 1
        assert count == npts
        print(f"ok: weight block h={h}: size {len(rows)}, determinant identity on "
              f"{count} grid points (degree bounds {bound})")
    neg = sum(1 for w in weight if w < 0)
    assert [sizes[h] for h in range(6)] == [9, 9, 6, 5, 2, 1]
    assert sum(sizes.values()) + sum(sizes[h] for h in range(1, 6)) == 55
    print("ok: block sizes 9,9,6,5,2,1; total 9 + 2*(9+6+5+2+1) = 55")


def F(a, b, c, d):
    return beta_entries(a, b, c, d)


def check_P_vanishing():
    pts = [((0, 0, 0, 0), "d=0, c=0"), ((0, 0, 1, 0), "d=0, c=1")]
    pts += [((s, 0, 0, 1), "b=c=0") for s in range(4)]
    pts += [((s * s * (1 + s), s * (1 + s), 1 + s, 1), "rank-one curve") for s in range(11)]
    for prm, label in pts:
        ess, r = degree_ten_status(F(*prm))
        assert ess < 6 or r < 120, (prm, ess, r)
        print(f"ok: P(F{prm}) = 0 [{label}]: essential variables {ess}, product rank {r}")


def check_h_nonzero():
    curves = [((1, 0, 0, 1), "(s,0,0,1) at s=1"), ((1, 1, 0, 0), "(s,1,0,0) at s=1"),
              ((1, 1, 1, 0), "(s,1,1,0) at s=1"),
              ((2, 2, 2, 1), "(s^2(1+s),s(1+s),1+s,1) at s=1")]
    for prm, label in curves:
        Fp = F(*prm)
        ess, r = degree_ten_status(Fp)
        assert ess < 6 or r < 120  # P(F) = 0
        found = None
        for t0 in range(1, 6):
            u0 = (0, 0, t0, 1, 0, 0)
            ess2, r2 = degree_ten_status(add_cube(Fp, u0))
            if ess2 == 6 and r2 == 120:
                found = t0
                break
        assert found is not None, prm
        print(f"ok: curve {label}: P(F)=0 and P(F + u0^3) != 0 for u0 = {found} x2 + x3, "
              f"so h(F,u0) != 0")


def check_control():
    Fp = F(1, 2, 3, 5)
    ok = False
    for t0 in range(0, 5):
        _, M = flattening_form(Fp, (0, 0, t0, 1, 0, 0))
        if rank_mod_p(M, BIG_PRIME) == 55:
            ok = True
            break
    assert ok
    print(f"ok: control F(1,2,3,5) has flattening rank 55 at u = {t0} x2 + x3")


def main():
    start = time.time()
    check_blocks()
    check_P_vanishing()
    check_h_nonzero()
    check_control()
    print(f"ALL ASSERTIONS HOLD ({time.time() - start:.1f} s)")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as exc:
        print("ASSERTION FAILED:", exc)
        sys.exit(1)
