#!/usr/bin/env python3
"""Exact verifier for the theorem c(K_R) = 4 (standard library only; Fractions over Q).

Origin: the gate referee's clean-room check (written without reading the campaign's verifiers),
unchanged except for this docstring, the certificate comparison and the final PASS line.

Body.  For R > m > 0 let K = K(R, m) be the intersection of the six closed balls
    B_{s,i} = B(-s*m*e_i, R),  s in {+1,-1}, i in {0,1,2}.
(The puffed cube K_R is the case m = R - 1, R > 1.)  Ball B_{s,i} carries the
"face" of K near the point s*e_i.

Facts used (each re-checked below as exact polynomial identities over Q, with the small class P):
 (F1) |x + t*m*e_l|^2 - |x + s*m*e_i|^2 = 2m(t*x_l - s*x_i).  Hence if x is in K and the
      sphere (s,i) is active at x (|x + s m e_i| = R), then s*x_i >= t*x_l for every (t,l),
      i.e. s*x_i = ||x||_inf =: M > 0, and every (t,l) with t*x_l = M is active too.
      So the active set at a boundary point x is exactly A(x) = {(s,i): s*x_i = M}, and
      x/M lies in the closed face F_A = {y in [-1,1]^3 : s*y_i = 1 for (s,i) in A} of the cube.
      (0 is interior because m < R, so M > 0.)
 (F2) Outer normals at x: n_{s,i} = x + s*m*e_i for (s,i) in A(x); for an intersection of
      balls, direction u illuminates x  <=>  u . n_{s,i} < 0 for every active (s,i)
      (strict convexity of the balls: |x+tu-c|^2 = R^2 + 2t u.(x-c) + t^2|u|^2).
Dividing by M > 0 and writing mu = m/M > 0, u illuminates x iff
      u.y + mu*s*u_i < 0  for all (s,i) in A,   y = x/M in F_A.
The verifier proves, for every non-empty consistent active set A (26 of them), that the
semialgebraic "unlit" set
      { (y, mu) : y in F_A, mu > 0, for every k there is (s,i) in A with u_k.y + mu*s*u_{k,i} >= 0 }
is empty, by exact Fourier-Motzkin elimination over Q (with strict/weak flags) on every one of
the |A|^4 polyhedral pieces.  This covers ALL R > m > 0 at once (a superset of the actual
boundary), so c(K) <= 4; c(K) >= 4 = d + 1 holds for every convex body in R^3.
"""
from fractions import Fraction as Fr
from itertools import product
import sys

U = [(Fr(-1), Fr(0), Fr(-1, 2)), (Fr(1), Fr(0), Fr(-1, 2)),
     (Fr(0), Fr(-1), Fr(1, 2)), (Fr(0), Fr(1), Fr(1, 2))]

# variables: y0, y1, y2, mu  -> constraint (a, b, strict) meaning a.v + b > 0 (strict) or >= 0


def fm_feasible(cons, nvar=4):
    """Exact Fourier-Motzkin: cons = list of (coeffs tuple, const, strict) for a.v + b (>|>=) 0."""
    cons = [(tuple(c), Fr(b), s) for c, b, s in cons]
    for var in range(nvar):
        pos, neg, zero = [], [], []
        for c, b, s in cons:
            (pos if c[var] > 0 else neg if c[var] < 0 else zero).append((c, b, s))
        new = list(zero)
        for cp, bp, sp in pos:
            for cn, bn, sn in neg:
                lp, ln = -cn[var], cp[var]  # positive multipliers
                c = tuple(lp * cp[j] + ln * cn[j] for j in range(nvar))
                new.append((c, lp * bp + ln * bn, sp or sn))
        # dedupe
        cons = list({(c, b, s) for c, b, s in new})
    for c, b, s in cons:
        assert all(x == 0 for x in c)
        if s and not b > 0:
            return False
        if (not s) and b < 0:
            return False
    return True


def check():
    faces = [(s, i) for i in range(3) for s in (1, -1)]
    total_pieces = 0
    n_sets = 0
    for mask in range(1, 64):
        A = [faces[j] for j in range(6) if mask >> j & 1]
        if len({i for _, i in A}) != len(A):
            continue  # opposite faces never both active (F1: would force M = 0)
        n_sets += 1
        base = []
        act = {i: s for s, i in A}
        for i in range(3):
            e = [Fr(0)] * 4
            if i in act:  # s*y_i = 1  ->  s*y_i - 1 >= 0 and -(s*y_i) + 1 >= 0
                e[i] = Fr(act[i]); base.append((tuple(e), Fr(-1), False))
                e2 = [Fr(0)] * 4; e2[i] = Fr(-act[i]); base.append((tuple(e2), Fr(1), False))
            else:  # -1 <= y_i <= 1
                e[i] = Fr(1); base.append((tuple(e), Fr(1), False))
                e2 = [Fr(0)] * 4; e2[i] = Fr(-1); base.append((tuple(e2), Fr(1), False))
        base.append(((Fr(0), Fr(0), Fr(0), Fr(1)), Fr(0), True))  # mu > 0
        for choice in product(A, repeat=4):  # for each k, the active sphere that blocks u_k
            cons = list(base)
            for k, (s, i) in enumerate(choice):
                u = U[k]
                coef = [u[0], u[1], u[2], s * u[i]]
                cons.append((tuple(coef), Fr(0), False))  # u_k.y + mu*s*u_{k,i} >= 0
            total_pieces += 1
            if fm_feasible(cons):
                print("UNLIT PIECE FOUND", A, choice)
                return False, n_sets, total_pieces
    return True, n_sets, total_pieces


class P:
    """Minimal exact multivariate polynomial over Q (dict: exponent tuple -> Fraction)."""
    N = 11  # variables: x0 x1 x2 m u0 u1 u2 t c0 c1 c2

    def __init__(self, d=None):
        self.d = {k: v for k, v in (d or {}).items() if v != 0}

    @staticmethod
    def var(j):
        e = [0] * P.N; e[j] = 1
        return P({tuple(e): Fr(1)})

    @staticmethod
    def const(c):
        return P({(0,) * P.N: Fr(c)})

    def __add__(self, o):
        o = o if isinstance(o, P) else P.const(o)
        d = dict(self.d)
        for k, v in o.d.items():
            d[k] = d.get(k, 0) + v
        return P(d)
    __radd__ = __add__

    def __neg__(self):
        return P({k: -v for k, v in self.d.items()})

    def __sub__(self, o):
        return self + (-(o if isinstance(o, P) else P.const(o)))

    def __mul__(self, o):
        o = o if isinstance(o, P) else P.const(o)
        d = {}
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                d[k] = d.get(k, 0) + v1 * v2
        return P(d)
    __rmul__ = __mul__

    def is_zero(self):
        return not self.d


def check_identities():
    x = [P.var(j) for j in range(3)]
    m = P.var(3)
    u = [P.var(4 + j) for j in range(3)]
    tt = P.var(7)
    c = [P.var(8 + j) for j in range(3)]
    ok = True
    for (s, i), (t, l) in product([(a, b) for a in (1, -1) for b in range(3)], repeat=2):
        ci = [P.const(0)] * 3; ci[i] = s * m
        cl = [P.const(0)] * 3; cl[l] = t * m
        sq = lambda v: v * v
        lhs = sum((sq(x[j] + cl[j]) for j in range(3)), P.const(0)) - \
            sum((sq(x[j] + ci[j]) for j in range(3)), P.const(0))
        ok &= (lhs - 2 * m * (t * x[l] - s * x[i])).is_zero()
    # u illuminates x at active ball centre c iff d/dt |x+tu-c|^2 at 0 < 0  (strict convexity)
    f = sum(((x[j] + tt * u[j] - c[j]) * (x[j] + tt * u[j] - c[j]) for j in range(3)), P.const(0))
    g = sum(((x[j] - c[j]) * (x[j] - c[j]) for j in range(3)), P.const(0)) \
        + 2 * tt * sum((u[j] * (x[j] - c[j]) for j in range(3)), P.const(0)) \
        + tt * tt * sum((u[j] * u[j] for j in range(3)), P.const(0))
    ok &= (f - g).is_zero()
    return bool(ok)


def sanity_negative_control():
    """The verifier must FAIL for 3 directions and for a quartet that misses a corner."""
    global U
    saved = U
    results = {}
    U = saved[:3] + [saved[2]]  # effectively 3 directions
    results['three_dirs_rejected'] = not check()[0]
    U = [(Fr(-1), Fr(0), Fr(-1, 2)), (Fr(1), Fr(0), Fr(-1, 2)),
         (Fr(0), Fr(-1), Fr(1, 2)), (Fr(0), Fr(-1), Fr(-1, 2))]  # breaks the (.,-,-) corners
    results['bad_quartet_rejected'] = not check()[0]
    U = saved
    return results


def enumerate_pieces():
    faces = [(s, i) for i in range(3) for s in (1, -1)]
    out = []
    for mask in range(1, 64):
        A = [faces[j] for j in range(6) if mask >> j & 1]
        if len({i for _, i in A}) != len(A):
            continue
        out.append({"active_set": [list(f) for f in A], "pieces": len(A) ** 4})
    return out


def check_certificate(path):
    import json
    cert = json.load(open(path))
    dirs = [tuple(Fr(c) for c in d) for d in cert["directions"]]
    ok = dirs == U
    ok &= cert["active_sets"] == enumerate_pieces()
    ok &= cert["n_active_sets"] == 26 and cert["n_pieces"] == 846
    ok &= sum(a["pieces"] for a in cert["active_sets"]) == cert["n_pieces"]
    return bool(ok)


if __name__ == "__main__":
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    cert_ok = check_certificate(os.path.join(here, "..", "data", "certificate.json"))
    print("data/certificate.json matches the directions and the enumeration:", cert_ok)
    ok, n_sets, pieces = check()
    print(f"active-set types checked: {n_sets}; polyhedral pieces: {pieces}; quartet illuminates all: {ok}")
    print("symbolic identities (F1),(F2):", check_identities())
    neg = sanity_negative_control()
    print("negative controls:", neg, "(each control prints one UNLIT PIECE FOUND line above; that is expected)")
    allok = ok and all(neg.values()) and cert_ok and n_sets == 26 and pieces == 846
    print("ALL CHECKS PASSED" if allok else "CHECK FAILED")
    sys.exit(0 if allok else 1)
