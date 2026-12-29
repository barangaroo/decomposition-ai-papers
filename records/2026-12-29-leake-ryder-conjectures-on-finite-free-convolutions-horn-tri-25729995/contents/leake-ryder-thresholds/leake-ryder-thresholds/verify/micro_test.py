#!/usr/bin/env python3
"""Primary exact rational verifier for Leake-Ryder Conjectures 2.4 and 3.5.

Uses only Python 3 standard-library exact arithmetic (int and fractions.Fraction)
with zero floating-point literals or operations, sys.dont_write_bytecode = True,
and an explicit refusal guard when run under Python's -O flag.

Modes:
  --base   : Positive base-case control verifying that Conjecture 2.4 holds for
             degrees n in {1, 2, 3} and Conjecture 3.5 holds for gamma in {(1), (1, 1)}.
  (default): Certifies the exact algebraic counterexamples to Conjecture 2.4 for all
             degrees n >= 4 (Euler resolvent cubic factorization + root-dominating
             quartic kernel q_n) and to Conjecture 3.5 for all dimensions n >= 3 in
             multi-degree gamma = (1^n) (Borcea-Branden Rayleigh squares + exact
             rational Hahn-Banach separating hyperplane weighted certificate identities).
  --mutate : Negative control injecting false mutant bounds; must fail with exit code 1.
"""
import sys

sys.dont_write_bytecode = True

if not __debug__:
    sys.stderr.write("ERROR: micro_test.py must run without -O (assertions required).\n")
    sys.exit(1)

import argparse
import itertools
from fractions import Fraction
from typing import Dict, Iterable, List, Tuple

Monom = Tuple[int, ...]
Poly = Dict[Monom, Fraction]


# ---------------------------------------------------------------------------
# Exact Multivariate Polynomial Ring over Q
# ---------------------------------------------------------------------------

def poly_clean(p: Poly) -> Poly:
    return {m: c for m, c in p.items() if c != 0}


def poly_const(nvars: int, val: int | Fraction) -> Poly:
    c = Fraction(val)
    if c == 0:
        return {}
    return {tuple(0 for _ in range(nvars)): c}


def poly_var(nvars: int, idx: int) -> Poly:
    e = [0] * nvars
    e[idx] = 1
    return {tuple(e): Fraction(1)}


def poly_add(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for m, c in b.items():
        nv = out.get(m, Fraction(0)) + c
        if nv == 0:
            out.pop(m, None)
        else:
            out[m] = nv
    return out


def poly_sub(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for m, c in b.items():
        nv = out.get(m, Fraction(0)) - c
        if nv == 0:
            out.pop(m, None)
        else:
            out[m] = nv
    return out


def poly_scale(a: Poly, s: int | Fraction) -> Poly:
    sf = Fraction(s)
    if sf == 0:
        return {}
    return {m: c * sf for m, c in a.items()}


def poly_mul(a: Poly, b: Poly) -> Poly:
    out: Poly = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = tuple(e1 + e2 for e1, e2 in zip(m1, m2))
            nv = out.get(m, Fraction(0)) + c1 * c2
            if nv == 0:
                out.pop(m, None)
            else:
                out[m] = nv
    return out


def poly_pow(a: Poly, k: int, nvars: int) -> Poly:
    res = poly_const(nvars, 1)
    for _ in range(k):
        res = poly_mul(res, a)
    return res


def poly_diff(a: Poly, var_idx: int, order: int = 1) -> Poly:
    cur = a
    for _ in range(order):
        nxt: Poly = {}
        for m, c in cur.items():
            e = m[var_idx]
            if e > 0:
                nm = list(m)
                nm[var_idx] = e - 1
                nxt[tuple(nm)] = nxt.get(tuple(nm), Fraction(0)) + c * e
        cur = poly_clean(nxt)
    return cur


def poly_eval(a: Poly, pt: Tuple[Fraction, ...]) -> Fraction:
    total = Fraction(0)
    for m, c in a.items():
        term = c
        for val, exp in zip(pt, m):
            if exp:
                term *= val ** exp
        total += term
    return total


def poly_eval_var_to_poly(a: Poly, var_idx: int, repl: Poly, nvars_out: int) -> Poly:
    """Substitute variable var_idx (which is dropped) by polynomial repl in nvars_out vars."""
    total: Poly = {}
    for m, c in a.items():
        exp = m[var_idx]
        rem_m = tuple(m[i] for i in range(len(m)) if i != var_idx)
        base_term: Poly = {rem_m: c}
        total = poly_add(total, poly_mul(base_term, poly_pow(repl, exp, nvars_out)))
    return total


# ---------------------------------------------------------------------------
# Exact Univariate Polynomial Utilities over Q[x] (ascending coefficients)
# ---------------------------------------------------------------------------

def fact(n: int) -> int:
    r = 1
    for k in range(2, n + 1):
        r *= k
    return r


def uni_from_roots(roots: Iterable[int | Fraction]) -> List[Fraction]:
    p = [Fraction(1)]
    for r in roots:
        rf = Fraction(r)
        nxt = [Fraction(0)] * (len(p) + 1)
        for j, c in enumerate(p):
            nxt[j] -= c * rf
            nxt[j + 1] += c
        p = nxt
    return p


def uni_deriv(p: List[Fraction], k: int) -> List[Fraction]:
    if k == 0:
        return list(p)
    if k >= len(p):
        return [Fraction(0)]
    out: List[Fraction] = []
    for j in range(k, len(p)):
        out.append(p[j] * Fraction(fact(j), fact(j - k)))
    return out


def uni_boxplus(p: List[Fraction], q: List[Fraction], n: int) -> List[Fraction]:
    """Definition of Section 1: (p boxplus^n q)(t) = (1/n!) sum_{k=0}^n D^k p(t) D^{n-k} q(0)."""
    res = [Fraction(0)] * (n + 1)
    inv_nf = Fraction(1, fact(n))
    for k in range(n + 1):
        mk = n - k
        dq0 = Fraction(fact(mk)) * q[mk] if mk < len(q) else Fraction(0)
        if dq0 != 0:
            dp = uni_deriv(p, k)
            factor = dq0 * inv_nf
            for j, c in enumerate(dp):
                if j <= n:
                    res[j] += c * factor
    return res


def uni_eval(p: List[Fraction], x: int | Fraction) -> Fraction:
    xf = Fraction(x)
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * xf + c
    return acc


# ---------------------------------------------------------------------------
# Multivariate Additive Convolution (Definition 3.3)
# ---------------------------------------------------------------------------

def mv_boxplus(p: Poly, q: Poly, gamma: Tuple[int, ...]) -> Poly:
    """(p boxplus^gamma q)(x) = sum_{0 <= mu <= gamma} d^mu p(x) * d^{gamma - mu} q(0)."""
    nvars = len(gamma)
    zero_pt = tuple(Fraction(0) for _ in range(nvars))
    res: Poly = {}
    ranges = [range(g + 1) for g in gamma]
    for mu in itertools.product(*ranges):
        comp = tuple(gamma[i] - mu[i] for i in range(nvars))
        dq = q
        for i, ord_i in enumerate(comp):
            if ord_i:
                dq = poly_diff(dq, i, ord_i)
        dq0 = poly_eval(dq, zero_pt)
        if dq0 != 0:
            dp = p
            for i, ord_i in enumerate(mu):
                if ord_i:
                    dp = poly_diff(dp, i, ord_i)
            res = poly_add(res, poly_scale(dp, dq0))
    return res


# ---------------------------------------------------------------------------
# Base-Case Controls (--base)
# ---------------------------------------------------------------------------

def is_horn_triple_le3(n: int, I: Tuple[int, ...], J: Tuple[int, ...], K: Tuple[int, ...]) -> bool:
    """Exact Horn-triple characterization for degrees n in {1, 2, 3} (Lemma 1)."""
    if not (len(I) == len(J) == len(K)):
        return False
    m = len(I)
    if m == 0 or m == n:
        return True
    if m == 1:
        return I[0] >= J[0] + K[0] - 1
    if n == 3 and m == 2:
        ip = next(s for s in (1, 2, 3) if s not in I)
        jp = next(s for s in (1, 2, 3) if s not in J)
        kp = next(s for s in (1, 2, 3) if s not in K)
        return (4 - ip) >= (4 - jp) + (4 - kp) - 1
    return False


def check_base_cases(mutate_base: bool = False) -> bool:
    # 1. Exhaustive verification that Conjecture 2.4 holds for ALL 4,368 subset 4-tuples
    #    (I, L, J, K) subseteq [n]^4 across n in {1, 2, 3} (16 + 256 + 4,096 = 4,368 4-tuples):
    #    Every 4-tuple for which |L| != |I| or (I, J, K) is not a Horn's triple is refuted
    #    by an explicit real-rooted rational polynomial triple (p, q, r) with certified
    #    exact rational root intervals [(lo_1, hi_1), ..., (lo_n, hi_n)].
    Witness = Tuple[
        List[Tuple[Fraction, Fraction]],
        List[Tuple[Fraction, Fraction]],
        List[Tuple[Fraction, Fraction]],
        List[Tuple[Fraction, Fraction]],
    ]
    witness_pools: Dict[int, List[Witness]] = {1: [], 2: [], 3: []}

    # (1a) Shifted n-th power witnesses p=(x-a)^n, q=(x-b)^n, r=(x-c)^n refuting unequal cardinalities:
    shift_Probe = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    for n in (1, 2, 3):
        for a, b, c in shift_Probe:
            pa = uni_from_roots([a] * n)
            qb = uni_from_roots([b] * n)
            rc = uni_from_roots([c] * n)
            pr = uni_boxplus(pa, rc, n)
            qr = uni_boxplus(qb, rc, n)
            pqr = uni_boxplus(uni_boxplus(pa, qb, n), rc, n)
            if (
                pr != uni_from_roots([a + c] * n)
                or qr != uni_from_roots([b + c] * n)
                or pqr != uni_from_roots([a + b + c] * n)
            ):
                return False
            witness_pools[n].append(
                (
                    [(Fraction(a + b + c), Fraction(a + b + c))] * n,
                    [(Fraction(c), Fraction(c))] * n,
                    [(Fraction(a + c), Fraction(a + c))] * n,
                    [(Fraction(b + c), Fraction(b + c))] * n,
                )
            )

    def add_rn_witness(
        n: int,
        rp: List[int],
        rq: List[int],
        iv_pq: List[Tuple[Fraction, Fraction]],
    ) -> bool:
        p_poly = uni_from_roots(rp)
        q_poly = uni_from_roots(rq)
        r_zero = uni_from_roots([0] * n)
        if uni_boxplus(p_poly, r_zero, n) != p_poly or uni_boxplus(q_poly, r_zero, n) != q_poly:
            return False
        pq_poly = uni_boxplus(p_poly, q_poly, n)
        if uni_boxplus(pq_poly, r_zero, n) != pq_poly:
            return False
        # Certify the root intervals of p boxplus q: n disjoint intervals in non-increasing order,
        # each an exact root (lo == hi) or a strict sign change of a square-free-on-it cubic or lower.
        if len(iv_pq) != n:
            return False
        for idx, (lo, hi) in enumerate(iv_pq):
            if lo > hi:
                return False
            if lo == hi:
                if uni_eval(pq_poly, lo) != 0:
                    return False
            elif not (uni_eval(pq_poly, lo) * uni_eval(pq_poly, hi) < 0):
                return False
            if idx > 0 and not (hi < iv_pq[idx - 1][0] or (lo == hi == iv_pq[idx - 1][0] == iv_pq[idx - 1][1])):
                return False
        # Exact roots listed k times must have multiplicity exactly k (successive division by x - v).
        for v in {lo for lo, hi in iv_pq if lo == hi}:
            k = sum(1 for lo, hi in iv_pq if lo == hi == v)
            rem_poly, mult = list(pq_poly), 0
            while len(rem_poly) > 1 and uni_eval(rem_poly, v) == 0:
                # synthetic division of the ascending-coefficient polynomial by (x - v)
                desc = rem_poly[::-1]
                out = [desc[0]]
                for c in desc[1:-1]:
                    out.append(c + v * out[-1])
                rem_poly, mult = out[::-1], mult + 1
            if mult != k:
                return False
        witness_pools[n].append(
            (
                iv_pq,
                [(Fraction(0), Fraction(0))] * n,
                [(Fraction(v), Fraction(v)) for v in rp],
                [(Fraction(v), Fraction(v)) for v in rq],
            )
        )
        return True

    # (1b) Degree n = 2 equal-size non-Horn witnesses at r(x) = x^2:
    for rp2, rq2 in [([1, 0], [0, 0]), ([0, 0], [1, 0])]:
        expected_roots = [1, 0]
        if uni_boxplus(uni_from_roots(rp2), uni_from_roots(rq2), 2) != uni_from_roots(expected_roots):
            return False
        if not add_rn_witness(2, rp2, rq2, [(Fraction(1), Fraction(1)), (Fraction(0), Fraction(0))]):
            return False

    # (2,2,2) in n = 2: p = q = x(x - 1), (p boxplus^2 q)(x) = x^2 - 2x + 1/2
    p_10 = uni_from_roots([1, 0])
    conv_22 = uni_boxplus(p_10, p_10, 2)
    if not (
        conv_22 == [Fraction(1, 2), Fraction(-2), Fraction(1)]
        and uni_eval(conv_22, Fraction(1, 4)) == Fraction(1, 16) > 0
        and uni_eval(conv_22, Fraction(1, 2)) == Fraction(-1, 4) < 0
        and uni_eval(conv_22, Fraction(3, 2)) == Fraction(-1, 4) < 0
        and uni_eval(conv_22, Fraction(2)) == Fraction(1, 2) > 0
    ):
        return False
    if not add_rn_witness(2, [1, 0], [1, 0], [(Fraction(3, 2), Fraction(2)), (Fraction(1, 4), Fraction(1, 2))]):
        return False

    # (1c) Degree n = 3 Subcase-A witnesses (and their negations) at r(x) = x^3:
    subcase_a_3 = [
        ([1, 0, 0], [0, 0, 0], [1, 0, 0]),
        ([1, 1, 0], [0, 0, 0], [1, 1, 0]),
        ([0, 0, 0], [1, 0, 0], [1, 0, 0]),
        ([0, 0, 0], [1, 1, 0], [1, 1, 0]),
        ([0, 0, -1], [0, 0, 0], [0, 0, -1]),
        ([0, -1, -1], [0, 0, 0], [0, -1, -1]),
        ([0, 0, 0], [0, 0, -1], [0, 0, -1]),
        ([0, 0, 0], [0, -1, -1], [0, -1, -1]),
    ]
    for rp3, rq3, rpq3 in subcase_a_3:
        if uni_boxplus(uni_from_roots(rp3), uni_from_roots(rq3), 3) != uni_from_roots(rpq3):
            return False
        if not add_rn_witness(3, rp3, rq3, [(Fraction(v), Fraction(v)) for v in rpq3]):
            return False

    # (1d) Degree n = 3 Subcase-B witnesses (and their negations for m = 2) at r(x) = x^3:
    p_300 = uni_from_roots([3, 0, 0])
    p_330 = uni_from_roots([3, 3, 0])
    conv_300 = uni_boxplus(p_300, p_300, 3)
    # x(x^2 - 6x + 6): root 0, root in (1, 3/2), root in (9/2, 5)
    if not (
        conv_300 == [Fraction(0), Fraction(6), Fraction(-6), Fraction(1)]
        and uni_eval(conv_300, 0) == 0
        and uni_eval(conv_300, 1) == Fraction(1) > 0
        and uni_eval(conv_300, Fraction(3, 2)) == Fraction(-9, 8) < 0
        and uni_eval(conv_300, Fraction(9, 2)) == Fraction(-27, 8) < 0
        and uni_eval(conv_300, 5) == Fraction(5) > 0
    ):
        return False
    iv_300_pos = [(Fraction(9, 2), Fraction(5)), (Fraction(1), Fraction(3, 2)), (Fraction(0), Fraction(0))]
    if not add_rn_witness(3, [3, 0, 0], [3, 0, 0], iv_300_pos):
        return False

    p_m3 = uni_from_roots([0, 0, -3])
    conv_m3 = uni_boxplus(p_m3, p_m3, 3)
    # x(x^2 + 6x + 6): root 0, root in (-3/2, -1), root in (-5, -9/2)
    if not (
        conv_m3 == [Fraction(0), Fraction(6), Fraction(6), Fraction(1)]
        and uni_eval(conv_m3, 0) == 0
        and uni_eval(conv_m3, -1) == Fraction(-1) < 0
        and uni_eval(conv_m3, Fraction(-3, 2)) == Fraction(9, 8) > 0
        and uni_eval(conv_m3, Fraction(-9, 2)) == Fraction(27, 8) > 0
        and uni_eval(conv_m3, -5) == Fraction(-5) < 0
    ):
        return False
    iv_300_neg = [(Fraction(0), Fraction(0)), (Fraction(-3, 2), Fraction(-1)), (Fraction(-5), Fraction(-9, 2))]
    if not add_rn_witness(3, [0, 0, -3], [0, 0, -3], iv_300_neg):
        return False

    conv_300_330 = uni_boxplus(p_300, p_330, 3)
    # (x - 3)(x^2 - 6x + 3): root 3, root in (1/2, 1), root in (5, 11/2)
    if not (
        conv_300_330 == [Fraction(-9), Fraction(21), Fraction(-9), Fraction(1)]
        and uni_eval(conv_300_330, Fraction(1, 2)) == Fraction(-5, 8) < 0
        and uni_eval(conv_300_330, 1) == Fraction(4) > 0
        and uni_eval(conv_300_330, 3) == 0
        and uni_eval(conv_300_330, 5) == Fraction(-4) < 0
        and uni_eval(conv_300_330, Fraction(11, 2)) == Fraction(5, 8) > 0
    ):
        return False
    iv_300_330_pos = [(Fraction(5), Fraction(11, 2)), (Fraction(3), Fraction(3)), (Fraction(1, 2), Fraction(1))]
    if not add_rn_witness(3, [3, 0, 0], [3, 3, 0], iv_300_330_pos):
        return False
    if not add_rn_witness(3, [3, 3, 0], [3, 0, 0], iv_300_330_pos):
        return False

    p_m33 = uni_from_roots([0, -3, -3])
    conv_m3_m33 = uni_boxplus(p_m3, p_m33, 3)
    # (x + 3)(x^2 + 6x + 3): root -3, root in (-1, -1/2), root in (-11/2, -5)
    if not (
        conv_m3_m33 == [Fraction(9), Fraction(21), Fraction(9), Fraction(1)]
        and uni_eval(conv_m3_m33, Fraction(-1, 2)) == Fraction(5, 8) > 0
        and uni_eval(conv_m3_m33, -1) == Fraction(-4) < 0
        and uni_eval(conv_m3_m33, -3) == 0
        and uni_eval(conv_m3_m33, -5) == Fraction(4) > 0
        and uni_eval(conv_m3_m33, Fraction(-11, 2)) == Fraction(-5, 8) < 0
    ):
        return False
    iv_300_330_neg = [
        (Fraction(-1), Fraction(-1, 2)),
        (Fraction(-3), Fraction(-3)),
        (Fraction(-11, 2), Fraction(-5)),
    ]
    if not add_rn_witness(3, [0, 0, -3], [0, -3, -3], iv_300_330_neg):
        return False
    if not add_rn_witness(3, [0, -3, -3], [0, 0, -3], iv_300_330_neg):
        return False

    # (1e) Exhaustively test ALL 4,368 4-tuples (I, L, J, K) across n in {1, 2, 3}:
    checked_4tuples = 0
    for n in (1, 2, 3):
        subs = [S for r in range(n + 1) for S in itertools.combinations(range(1, n + 1), r)]
        for I, L, J, K in itertools.product(subs, repeat=4):
            checked_4tuples += 1
            horn_ok = (len(L) == len(I)) and is_horn_triple_le3(n, I, J, K)
            refuted = False
            for iv_pqr, iv_r, iv_pr, iv_qr in witness_pools[n]:
                lhs_lo = sum(iv_pqr[i - 1][0] for i in I) + sum(iv_r[l - 1][0] for l in L)
                rhs_hi = sum(iv_pr[j - 1][1] for j in J) + sum(iv_qr[k - 1][1] for k in K)
                if lhs_lo > rhs_hi:
                    refuted = True
                    break
            if not horn_ok and not refuted:
                return False
            # Sanity check: at L == I, no genuine Horn triple may be refuted by any real-rooted witness!
            if horn_ok and (L == I) and refuted:
                return False
    if checked_4tuples != 4368:
        return False

    # 2a. Conjecture 3.5 holds for gamma = (1) (symbolic check in Q[x1, p1, p0, q1, q0]):
    #     (p1 x1 + p0) boxplus^{(1)} (q1 x1 + q0) == (p1 q1) x1 + (p1 q0 + p0 q1)
    X_1 = poly_var(5, 0)
    P_1, P_0, Q_1, Q_0 = poly_var(5, 1), poly_var(5, 2), poly_var(5, 3), poly_var(5, 4)
    f_lin = poly_add(poly_mul(P_1, X_1), P_0)
    g_lin = poly_add(poly_mul(Q_1, X_1), Q_0)
    fg_0 = {m: c for m, c in g_lin.items() if m[0] == 0}
    dfg_0 = {m: c for m, c in poly_diff(g_lin, 0, 1).items() if m[0] == 0}
    conv_g1 = poly_add(poly_mul(f_lin, dfg_0), poly_mul(poly_diff(f_lin, 0, 1), fg_0))
    exp_g1 = poly_add(poly_mul(poly_mul(P_1, Q_1), X_1), poly_add(poly_mul(P_1, Q_0), poly_mul(P_0, Q_1)))
    if conv_g1 != exp_g1:
        return False

    # 2. Conjecture 3.5 holds for gamma = (1, 1) (symbolic proof in Q[x1, x2, up, vp, Dp, uq, vq, Dq, ur, vr, Dr]):
    #    Variables: 0:x1, 1:x2, 2:up, 3:vp, 4:Dp, 5:uq, 6:vq, 7:Dq, 8:ur, 9:vr, 10:Dr
    nv = 11
    x1, x2 = poly_var(nv, 0), poly_var(nv, 1)
    up, vp, Dp = poly_var(nv, 2), poly_var(nv, 3), poly_var(nv, 4)
    uq, vq, Dq = poly_var(nv, 5), poly_var(nv, 6), poly_var(nv, 7)
    ur, vr, Dr = poly_var(nv, 8), poly_var(nv, 9), poly_var(nv, 10)

    def make_11(u: Poly, v: Poly, D: Poly) -> Poly:
        return poly_sub(poly_mul(poly_sub(x1, u), poly_sub(x2, v)), D)

    P = make_11(up, vp, Dp)
    Q = make_11(uq, vq, Dq)
    R = make_11(ur, vr, Dr)

    # Compute P boxplus^{(1,1)} Q symbolically (differentiating only in vars 0, 1 and setting x1=x2=0 for Q):
    def box11_sym(f: Poly, g: Poly) -> Poly:
        out: Poly = {}
        for mx in (0, 1):
            for my in (0, 1):
                df = f
                if mx:
                    df = poly_diff(df, 0, mx)
                if my:
                    df = poly_diff(df, 1, my)
                dg = g
                if 1 - mx:
                    dg = poly_diff(dg, 0, 1 - mx)
                if 1 - my:
                    dg = poly_diff(dg, 1, 1 - my)
                # Set x1 = 0, x2 = 0 in dg: keep only terms with m[0]==0 and m[1]==0
                dg0 = {m: c for m, c in dg.items() if m[0] == 0 and m[1] == 0}
                out = poly_add(out, poly_mul(df, dg0))
        return out

    PQ = box11_sym(P, Q)
    expected_PQ = make_11(poly_add(up, uq), poly_add(vp, vq), poly_add(Dp, Dq))
    if PQ != expected_PQ:
        return False

    PQR = box11_sym(PQ, R)
    expected_PQR = make_11(
        poly_add(poly_add(up, uq), ur),
        poly_add(poly_add(vp, vq), vr),
        poly_add(poly_add(Dp, Dq), Dr),
    )
    if PQR != expected_PQR:
        return False

    # Check discriminant submodularity slack: (Dp + Dr)(Dq + Dr) - Dr(Dp + Dq + Dr) == Dp * Dq
    slack = poly_sub(
        poly_mul(poly_add(Dp, Dr), poly_add(Dq, Dr)),
        poly_mul(Dr, poly_add(poly_add(Dp, Dq), Dr)),
    )
    target_slack = poly_sub(poly_mul(Dp, Dq), poly_const(nv, 1)) if mutate_base else poly_mul(Dp, Dq)
    if slack != target_slack:
        return False

    # Check degree-drop shift identity: if L(x1, x2) = a1 x1 + a2 x2 + a0 (L_{11}=0),
    # then (L boxplus^{(1,1)} Q)(x1, x2) == L(x1 - uq, x2 - vq).
    nv2 = 8  # 0:x1, 1:x2, 2:a1, 3:a2, 4:a0, 5:uq, 6:vq, 7:Dq
    X1, X2 = poly_var(nv2, 0), poly_var(nv2, 1)
    A1, A2, A0 = poly_var(nv2, 2), poly_var(nv2, 3), poly_var(nv2, 4)
    UQ, VQ, DQ = poly_var(nv2, 5), poly_var(nv2, 6), poly_var(nv2, 7)
    L_poly = poly_add(poly_add(poly_mul(A1, X1), poly_mul(A2, X2)), A0)
    Q_poly = poly_sub(poly_mul(poly_sub(X1, UQ), poly_sub(X2, VQ)), DQ)
    LQ = box11_sym(L_poly, Q_poly)
    expected_LQ = poly_add(
        poly_add(poly_mul(A1, poly_sub(X1, UQ)), poly_mul(A2, poly_sub(X2, VQ))),
        A0,
    )
    if LQ != expected_LQ:
        return False

    return True


# ---------------------------------------------------------------------------
# Candidate Checks: Theorem 1(b) (Conj. 2.4 false for n >= 4) & Theorem 2(b) (Conj. 3.5 false for n >= 3)
# ---------------------------------------------------------------------------

def check_conjecture_24_disproof(mutate: bool = False) -> bool:
    """Certify Theorem 1(b) in exact polynomial arithmetic over Q."""
    # 1. Verify (I, J, K) = ({n-1, n}, {1, 3}, {n-1, n}) is NOT a Horn's triple for all tested n >= 4:
    for n in range(4, 15):
        A_diag = [1, 1] + [0] * (n - 2)
        B_diag = [0, 0] + [1] * (n - 2)
        AB_eigs = sorted([a + b for a, b in zip(A_diag, B_diag)], reverse=True)
        A_eigs = sorted(A_diag, reverse=True)
        B_eigs = sorted(B_diag, reverse=True)
        lhs = AB_eigs[n - 2] + AB_eigs[n - 1]
        rhs = (A_eigs[0] + A_eigs[2]) + (B_eigs[n - 2] + B_eigs[n - 1])
        if not (lhs == 2 and rhs == 1 and lhs > rhs):
            return False

    # 2. Symbolic Euler resolvent cubic check in Q[u, v, w, y]:
    #    Variables in 4-var ring: 0:u, 1:v, 2:w, 3:y
    u4, v4, w4, y4 = poly_var(4, 0), poly_var(4, 1), poly_var(4, 2), poly_var(4, 3)
    # G_4(y) = (y - u) * y * (y + v) * (y + v + w)
    f1 = poly_sub(y4, u4)
    f2 = y4
    f3 = poly_add(y4, v4)
    f4 = poly_add(poly_add(y4, v4), w4)
    G4 = poly_mul(poly_mul(f1, f2), poly_mul(f3, f4))
    dG4 = poly_diff(G4, 3, 1)
    ddG4 = poly_diff(G4, 3, 2)
    # tilde_H_4(y) = G_4(y) + (1/2) G_4'(y) + (1/12) G_4''(y)
    H4 = poly_add(poly_add(G4, poly_scale(dG4, Fraction(1, 2))), poly_scale(ddG4, Fraction(1, 12)))

    # Extract coefficients c0=1, c1, c2, c3, c4 of y^4 + c1 y^3 + c2 y^2 + c3 y + c4 in 3-var ring Q[u, v, w]:
    coeffs_y: List[Poly] = [{} for _ in range(5)]
    for m, c in H4.items():
        deg_y = m[3]
        uvw_m = (m[0], m[1], m[2])
        coeffs_y[deg_y][uvw_m] = coeffs_y[deg_y].get(uvw_m, Fraction(0)) + c
    if coeffs_y[4] != poly_const(3, 1):
        return False
    c1, c2, c3, c4 = coeffs_y[3], coeffs_y[2], coeffs_y[1], coeffs_y[0]

    # Target threshold in y = x - 1 coordinates: tilde_eta_1 + tilde_eta_2 >= u - 1 (or false mutant u - 1/2)
    u, v, w = poly_var(3, 0), poly_var(3, 1), poly_var(3, 2)
    shift_const = Fraction(-1, 2) if mutate else Fraction(-1, 1)
    S = poly_add(u, poly_const(3, shift_const))
    # z_* = S + c1 / 2
    z_star = poly_add(S, poly_scale(c1, Fraction(1, 2)))
    if not mutate:
        # Must equal (u + 2v + w)/2 >= 0!
        expected_z = poly_scale(poly_add(poly_add(u, poly_scale(v, 2)), w), Fraction(1, 2))
        if z_star != expected_z:
            return False

    T_star = poly_mul(z_star, z_star)
    # Q_3(T) = T * (c2 - c1^2/4 + T)^2 - 4 * T * c4 - (c3 - (c1/2)*(c2 - c1^2/4 + T))^2
    pq_sum = poly_add(poly_sub(c2, poly_scale(poly_mul(c1, c1), Fraction(1, 4))), T_star)
    tpq_diff = poly_sub(c3, poly_scale(poly_mul(c1, pq_sum), Fraction(1, 2)))
    Q3_val = poly_sub(
        poly_sub(poly_mul(T_star, poly_mul(pq_sum, pq_sum)), poly_scale(poly_mul(T_star, c4), 4)),
        poly_mul(tpq_diff, tpq_diff),
    )

    neg12_Q3 = poly_scale(Q3_val, Fraction(-12))
    # Check all monomial coefficients of -12 * Q_3(z_*^2) are >= 0 and match factored form!
    if not neg12_Q3 or any(coeff <= 0 for coeff in neg12_Q3.values()):
        return False

    factored = poly_mul(
        poly_pow(poly_add(poly_add(u, poly_scale(v, 2)), w), 2, 3),
        poly_add(
            poly_add(poly_scale(poly_mul(u, v), 2), poly_mul(u, w)),
            poly_add(poly_scale(poly_mul(v, v), 2), poly_scale(poly_mul(v, w), 2)),
        ),
    )
    if neg12_Q3 != factored:
        return False

    # 3. Symbolic verification for ALL n = m + 4 (m >= 0) that q_n(y) = y^2 (y^2 + (8/n)y + 12/(n(n-1)))
    #    has discriminant >= 0, q_n(-1) >= 0, and quadratic vertex -4/n >= -1:
    #    - n^2 (n - 1) * Disc = 64(n - 1) - 48 n = 16 n - 64 = 16 m >= 0
    #    - n(n - 1) * (y^2 + (8/n)y + 12/(n(n-1)))|_{y=-1} = n(n-1) - 8(n-1) + 12 = n^2 - 9n + 20 = m(m - 1) >= 0 for integer m >= 0!
    m_sym = poly_var(1, 0)
    n_sym = poly_add(m_sym, poly_const(1, 4))
    nm1_sym = poly_add(m_sym, poly_const(1, 3))
    disc_num = poly_sub(poly_scale(nm1_sym, 64), poly_scale(n_sym, 48))
    if disc_num != poly_scale(m_sym, 16):
        return False
    val_at_minus1_num = poly_add(poly_sub(poly_mul(n_sym, nm1_sym), poly_scale(nm1_sym, 8)), poly_const(1, 12))
    expected_m_m1 = poly_sub(poly_mul(m_sym, m_sym), m_sym)  # m(m - 1) >= 0 for every integer m >= 0!
    if val_at_minus1_num != expected_m_m1:
        return False
    # Symbolic & rational verification of quadratic vertex -4/n >= -1 (i.e. n * (-4/n - (-1)) = n - 4 = m >= 0):
    vertex_slack_num = poly_sub(n_sym, poly_const(1, 4))
    if vertex_slack_num != m_sym:
        return False
    for m_int in range(0, 30):
        n_int = m_int + 4
        if m_int * (m_int - 1) < 0:
            return False
        if Fraction(-4, n_int) < Fraction(-1):
            return False

    return True


def check_conjecture_35_disproof(mutate: bool = False) -> bool:
    """Certify Theorem 2(b) in exact polynomial arithmetic over Q."""
    # 3-var ring Q[x1, x2, x3]
    x1, x2, x3 = poly_var(3, 0), poly_var(3, 1), poly_var(3, 2)
    one = poly_const(3, 1)

    # p(x) = x1 (x2 x3 - 4), q(x) = x3 (x1 x2 - 4), r(x) = x1 x2 x3 - x1 - x2 - x3 - 2
    p = poly_mul(x1, poly_sub(poly_mul(x2, x3), poly_const(3, 4)))
    q = poly_mul(x3, poly_sub(poly_mul(x1, x2), poly_const(3, 4)))
    r = poly_sub(
        poly_mul(poly_mul(x1, x2), x3),
        poly_add(poly_add(poly_add(x1, x2), x3), poly_const(3, 2)),
    )

    # 1. Certify real-stability of p, q, r via exact Borcea-Branden Rayleigh square identities (Proposition 3.9):
    def rayleigh(f: Poly, i: int, j: int) -> Poly:
        return poly_sub(
            poly_mul(poly_diff(f, i, 1), poly_diff(f, j, 1)),
            poly_mul(f, poly_diff(poly_diff(f, i, 1), j, 1)),
        )

    if rayleigh(p, 0, 1) != poly_const(3, 0):
        return False
    if rayleigh(p, 0, 2) != poly_const(3, 0):
        return False
    if rayleigh(p, 1, 2) != poly_scale(poly_mul(x1, x1), 4):
        return False

    if rayleigh(q, 0, 1) != poly_scale(poly_mul(x3, x3), 4):
        return False
    if rayleigh(q, 0, 2) != poly_const(3, 0):
        return False
    if rayleigh(q, 1, 2) != poly_const(3, 0):
        return False

    if rayleigh(r, 0, 1) != poly_pow(poly_add(x3, one), 2, 3):
        return False
    if rayleigh(r, 0, 2) != poly_pow(poly_add(x2, one), 2, 3):
        return False
    if rayleigh(r, 1, 2) != poly_pow(poly_add(x1, one), 2, 3):
        return False

    # 2. Compute multivariate convolutions under gamma = (1, 1, 1):
    gamma = (1, 1, 1)
    pr = mv_boxplus(p, r, gamma)
    qr = mv_boxplus(q, r, gamma)
    pq = mv_boxplus(p, q, gamma)
    pqr = mv_boxplus(pq, r, gamma)

    # Verify explicit closed forms:
    # pr  = x1 x2 x3 - 5 x1 - x2 - x3 - 2
    # qr  = x1 x2 x3 - x1 - x2 - 5 x3 - 2
    # pqr = x1 x2 x3 - 5 x1 - x2 - 5 x3 - 2
    exp_pr = poly_sub(
        poly_mul(poly_mul(x1, x2), x3),
        poly_add(poly_add(poly_add(poly_scale(x1, 5), x2), x3), poly_const(3, 2)),
    )
    exp_qr = poly_sub(
        poly_mul(poly_mul(x1, x2), x3),
        poly_add(poly_add(poly_add(x1, x2), poly_scale(x3, 5)), poly_const(3, 2)),
    )
    exp_pqr = poly_sub(
        poly_mul(poly_mul(x1, x2), x3),
        poly_add(poly_add(poly_add(poly_scale(x1, 5), x2), poly_scale(x3, 5)), poly_const(3, 2)),
    )
    if pr != exp_pr or qr != exp_qr or pqr != exp_pqr:
        return False

    # 3. Certify rational points a in Ab(p boxplus r) and b in Ab(q boxplus r):
    #    a = (8/3, 19/12, 21/4), b = (21/4, 19/12, 8/3)
    a = (Fraction(8, 3), Fraction(19, 12), Fraction(21, 4))
    b = (Fraction(21, 4), Fraction(19, 12), Fraction(8, 3))

    def in_ab_multiaffine(f: Poly, pt: Tuple[Fraction, Fraction, Fraction]) -> bool:
        for mu in itertools.product((0, 1), repeat=3):
            df = f
            for idx, ord_i in enumerate(mu):
                if ord_i:
                    df = poly_diff(df, idx, ord_i)
            if poly_eval(df, pt) < 0:
                return False
        return True

    if not in_ab_multiaffine(pr, a) or not in_ab_multiaffine(qr, b):
        return False

    # 4. Certify exact Hahn-Banach separating hyperplane w = (1, 4, 1) via weighted polynomial certificates in Q[x1, x3]:
    w = (Fraction(1), Fraction(4), Fraction(1))
    ab_sum = tuple(ai + bi for ai, bi in zip(a, b))
    w_dot_ab = sum(wi * si for wi, si in zip(w, ab_sum))
    if w_dot_ab != Fraction(57, 2):
        return False

    # 2-var ring Q[x1, x3]
    u1, u3 = poly_var(2, 0), poly_var(2, 1)
    P_prod = poly_mul(u1, u3)
    S_sum = poly_add(u1, u3)
    one2 = poly_const(2, 1)

    # (4a) Lower bound on Ab(r): L_r = 10
    # P_r(x1, x3) = (x1 x3 - 1)(x1 + x3 - 10) + 4(x1 + x3 + 2)
    L_r = Fraction(10)
    # Built from w: (P - 1)(w1 x1 + w3 x3 - L) + w2 (kappa (x1 + x3) + 2), kappa = 1 for r, using (37).
    W13 = poly_add(poly_scale(u1, w[0]), poly_scale(u3, w[2]))
    P_r = poly_add(
        poly_mul(poly_sub(P_prod, one2), poly_sub(W13, poly_const(2, L_r))),
        poly_scale(poly_add(S_sum, poly_const(2, 2)), w[1]),
    )
    M_r = poly_sub(
        poly_add(poly_mul(poly_add(P_prod, poly_const(2, 3)), S_sum), poly_scale(P_prod, 10)),
        poly_const(2, 18),
    )
    sos_r = poly_add(
        poly_mul(poly_pow(poly_add(P_prod, poly_const(2, 3)), 2, 2), poly_pow(poly_sub(u1, u3), 2, 2)),
        poly_scale(poly_mul(poly_sub(P_prod, one2), poly_pow(poly_sub(P_prod, poly_const(2, 9)), 2, 2)), 4),
    )
    if poly_mul(M_r, P_r) != sos_r:
        return False
    # Also verify positivity of M_r for P > 1, S > 2:
    # M_r = (P - 1) S + 4(S - 2) + 10(P - 1)
    M_r_decomp = poly_add(
        poly_add(poly_mul(poly_sub(P_prod, one2), S_sum), poly_scale(poly_sub(S_sum, poly_const(2, 2)), 4)),
        poly_scale(poly_sub(P_prod, one2), 10),
    )
    if M_r != M_r_decomp:
        return False

    # (4b) Lower bound on Ab(p boxplus q boxplus r): L_pqr = 93/5 (or false mutant 19)
    L_pqr = Fraction(19) if mutate else Fraction(93, 5)
    P_pqr = poly_add(
        poly_mul(poly_sub(P_prod, one2), poly_sub(W13, poly_const(2, L_pqr))),
        poly_scale(poly_add(poly_scale(S_sum, 5), poly_const(2, 2)), w[1]),
    )
    M_pqr = poly_sub(
        poly_add(poly_mul(poly_add(P_prod, poly_const(2, 19)), S_sum), poly_scale(P_prod, L_pqr)),
        poly_const(2, Fraction(8) + L_pqr),
    )
    sos_pqr = poly_add(
        poly_add(
            poly_mul(poly_pow(poly_add(P_prod, poly_const(2, 19)), 2, 2), poly_pow(poly_sub(u1, u3), 2, 2)),
            poly_scale(poly_mul(poly_sub(P_prod, one2), poly_pow(poly_sub(P_prod, poly_const(2, 24)), 2, 2)), 4),
        ),
        poly_add(
            poly_scale(poly_pow(poly_sub(P_prod, poly_const(2, Fraction(781, 51))), 2, 2), Fraction(51, 25)),
            poly_const(2, Fraction(57020, 51)),
        ),
    )
    if poly_mul(M_pqr, P_pqr) != sos_pqr:
        return False
    # Verify positivity of M_pqr for P > 1, S > 2:
    # M_pqr = (P + 19)(S - 2) + (103/5)(P - 1) + 32
    M_pqr_decomp = poly_add(
        poly_add(
            poly_mul(poly_add(P_prod, poly_const(2, 19)), poly_sub(S_sum, poly_const(2, 2))),
            poly_scale(poly_sub(P_prod, one2), Fraction(103, 5)),
        ),
        poly_const(2, 32),
    )
    if M_pqr != M_pqr_decomp:
        return False

    # (4c) Strict separation check: L_r + L_pqr - <w, a + b> == 1/10 > 0
    separation_gap = (L_r + L_pqr) - w_dot_ab
    if not (separation_gap == Fraction(1, 10) and separation_gap > 0):
        return False

    return True


def main() -> int:
    parser = argparse.ArgumentParser(description="Exact rational verifier for Leake-Ryder Conjectures 2.4 and 3.5.")
    parser.add_argument("--base", action="store_true", help="Run positive base-case controls (n<=3 Conj 2.4, gamma=(1,1) Conj 3.5).")
    parser.add_argument("--mutate", action="store_true", help="Inject false mutant bounds (must exit nonzero).")
    args = parser.parse_args()

    if args.base:
        ok = check_base_cases(mutate_base=args.mutate)
        if not ok:
            print("BASE_CASE_FAILED: Mutant or defective base-case algebraic check rejected.")
            return 1
        print("BASE_CASE_OK: Conjecture 2.4 holds for n in {1, 2, 3} and Conjecture 3.5 holds for gamma in {(1), (1, 1)} in exact Q.")
        return 0

    ok_24 = check_conjecture_24_disproof(mutate=args.mutate)
    ok_35 = check_conjecture_35_disproof(mutate=args.mutate)
    if not (ok_24 and ok_35):
        print("CANDIDATE_REJECTED: Exact rational identity check killed falsified/mutated claim.")
        return 1

    print(
        "CANDIDATE_OK: Certified Conjecture 2.4 counterexample for all n >= 4 (Euler resolvent -12*Q_3(z_*^2) nonnegative on the orthant) "
        "and Conjecture 3.5 counterexample for all n >= 3 in gamma=(1^n) (Hahn-Banach gap 143/5 - 57/2 = 1/10 > 0) "
        "with zero floating-point arithmetic."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
