"""Exact checks for Theorem A (the eight-variable cubic).

F = x u^2 + y u v + z v^2 + a^3 + b^3 + c^3 + u a b + v b c.

Checks (all in exact rational arithmetic; every verdict comes from an assert):
  A1  F is concise (gradient rank 8).
  A2  the center {M : T(Mx,y,z) = T(x,My,z)} has dimension exactly 5.
  A3  the projected Koszul flattening K_F has rank exactly 58.
  A4  dominance of the sum-of-cubes map in 2, 3, 4 variables with 2, 4, 5 cubes
      (Jacobian of full rank at an explicit rational point), and the partition count
      showing that five blocks give at most 9 cubes; 6 * 9 = 54 < 58.
  A5  the explicit one-parameter family with four blocks: t*f_t is divisible by t,
      f_0 = F, and the eight linear forms spanning the blocks are independent.

What this script does NOT check: the mathematical lemmas of the paper
(lower semicontinuity, the rank-6 bound for a cube, the block lemma).
Those are proved in the text.
"""

import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # allow `python3 -I` and runs from any directory
import time
from fractions import Fraction
from itertools import combinations, combinations_with_replacement

from exact import (Ring, add, mul, power, scale, lin, cubic_tensor, gradient_rank,
                   center_equations, rank, nullspace, diff, subs_zero, drop_var)

NAMES = ("x", "y", "z", "u", "v", "a", "b", "c")


def eight_cubic(R, mutate=False):
    x, y, z, u, v, a, b, c = [R.var(n) for n in NAMES]
    terms = [mul(x, mul(u, u)), mul(y, mul(u, v)), mul(z, mul(v, v)),
             power(a, 3), power(b, 3), power(c, 3), mul(u, mul(a, b)),
             mul(v, mul(b, c))]
    if mutate:
        # mutation: replace v*b*c by v*b*b (used only by mutation_test.py)
        terms[-1] = mul(v, mul(b, b))
    return add(*terms)


def koszul_matrix(T, n, proj):
    """K_T : V* (x) L^2 W -> V (x) L^3 W,  e_j* (x) e_Q -> sum_{i,k in proj} T[j,i,k] e_i (x) (e_k ^ e_Q)."""
    pairs = list(combinations(proj, 2))
    triples = list(combinations(proj, 3))
    cols = [(j, Q) for j in range(n) for Q in pairs]
    rows = [(i, Rr) for i in range(n) for Rr in triples]
    ridx = {r: t for t, r in enumerate(rows)}
    M = [[Fraction(0)] * len(cols) for _ in rows]
    for ci, (j, Q) in enumerate(cols):
        for k in proj:
            if k in Q:
                continue
            seq = (k,) + Q
            srt = tuple(sorted(seq))
            inv = sum(1 for p, q in combinations(range(3), 2) if seq[p] > seq[q])
            sign = -1 if inv % 2 else 1
            for i in range(n):
                val = T[j, i, k]
                if val:
                    M[ridx[(i, srt)]][ci] += sign * val
    return M


def check_A1_A2(F):
    n = 8
    assert gradient_rank(F, n) == 8, "F is not concise"
    T = cubic_tensor(F, n)
    eqs = center_equations(T, n)
    r = rank(eqs)
    assert len(eqs[0]) == 64
    assert 64 - r == 5, f"center dimension {64 - r} != 5"
    basis = nullspace(eqs, 64)
    assert len(basis) == 5
    # each basis element satisfies all equations (independent re-check of the solver)
    for vec in basis:
        for row in eqs:
            assert sum(p * q for p, q in zip(row, vec)) == 0
    return T, r


def check_A3(T):
    K = koszul_matrix(T, 8, proj=(3, 4, 5, 6, 7))  # u, v, a, b, c
    assert len(K) == 80 and len(K[0]) == 80
    rk = rank(K)
    assert rk == 58, f"Koszul rank {rk} != 58"
    return rk


def check_simple_tensor_bound():
    """Illustrative consistency check of the rank-6 bound on a few rational cubes (the bound is proved in the text)."""
    R = Ring(NAMES)
    for coeffs in ({"u": 1}, {"x": 1, "u": 2, "c": -3}, {"x": 1}, {"a": 1, "b": 1, "y": 5}):
        ell = lin(R, coeffs)
        T = cubic_tensor(power(ell, 3), 8)
        rk = rank(koszul_matrix(T, 8, proj=(3, 4, 5, 6, 7)))
        assert rk <= 6, rk


def check_A4():
    # dominance of sum of r cubes in m variables via Jacobian rank at an explicit point
    for m, r in ((2, 2), (3, 4), (4, 5)):
        names = tuple(f"w{i}" for i in range(m))
        R = Ring(names)
        ws = R.vars()
        # the m coordinate forms, plus their sum when r = m + 1
        forms = list(ws) + ([add(*ws)] if r == m + 1 else [])
        assert len(forms) == r
        # image of differential: span of ell_i^2 * w_j
        monos = list(combinations_with_replacement(range(m), 3))
        rows = []
        for ell in forms:
            sq = mul(ell, ell)
            for wj in ws:
                p = mul(sq, wj)
                vec = []
                for mono in monos:
                    e = [0] * m
                    for idx in mono:
                        e[idx] += 1
                    vec.append(p.get(tuple(e), Fraction(0)))
                rows.append(vec)
        target = len(monos)
        assert rank(rows) == target, (m, r)
    bmax = {1: 1, 2: 2, 3: 4, 4: 5}
    worst = 0
    for N in range(5, 9):
        def parts(total, k, maxpart):
            if k == 0:
                if total == 0:
                    yield ()
                return
            for p in range(min(total - (k - 1), maxpart), 0, -1):
                for rest in parts(total - p, k - 1, p):
                    yield (p,) + rest
        for pt in parts(N, 5, N):
            assert max(pt) <= 4
            worst = max(worst, sum(bmax[p] for p in pt))
    assert worst == 9, worst
    assert 6 * worst < 58
    return worst


def check_A5(F_target):
    R = Ring(NAMES + ("t",))
    x, y, z, u, v, a, b, c, t = R.vars()
    Ls = [u, v, add(u, v), add(u, scale(v, -1)), add(u, scale(v, 2))]
    # weights: the unique linear dependence among the five cubes (computed exactly)
    cube_rows = []
    for L in Ls:
        p = power(L, 3)
        cube_rows.append([p.get(e, Fraction(0)) for e in
                          [(0, 0, 0, 3, 0, 0, 0, 0, 0), (0, 0, 0, 2, 1, 0, 0, 0, 0),
                           (0, 0, 0, 1, 2, 0, 0, 0, 0), (0, 0, 0, 0, 3, 0, 0, 0, 0)]])
    # nullspace of the transpose: w with sum w_i cube_i = 0
    transpose = [[cube_rows[i][k] for i in range(5)] for k in range(4)]
    ns = nullspace(transpose, 5)
    assert len(ns) == 1
    w = ns[0]
    assert all(wi != 0 for wi in w)
    H = [scale(add(x, scale(y, Fraction(-1, 2))), 1 / (3 * w[0])),
         scale(add(z, scale(y, Fraction(-1, 2))), 1 / (3 * w[1])),
         scale(y, 1 / (6 * w[2])), {}, {}]
    Lt = [add(L, mul(t, h)) for L, h in zip(Ls, H)]
    tf = add(*[scale(power(Lt[i], 3), w[i]) for i in range(5)])
    rest = add(power(a, 3), power(b, 3), power(c, 3), mul(Lt[0], mul(a, b)), mul(Lt[1], mul(b, c)))
    tf = add(tf, mul(t, rest))
    ti = 8
    assert all(e[ti] >= 1 for e in tf), "family has a pole at t = 0"
    f = {e[:ti] + (e[ti] - 1,): cc for e, cc in tf.items()}
    f0 = drop_var(subs_zero(f, ti), ti)
    assert f0 == F_target, "f_0 != F"
    # independence of the 8 linear forms L1(t),...,L5(t), a, b, c at two rational parameter values
    for tval in (Fraction(1), Fraction(1, 7)):
        mat = []
        for form in Lt + [a, b, c]:
            row = []
            for k in range(8):
                e = [0] * 9
                e[k] = 1
                # coefficient of variable k, evaluating t
                val = Fraction(0)
                for ee, cc in form.items():
                    if ee[:8] == tuple(e[:8]):
                        val += cc * tval ** ee[8]
                row.append(val)
            mat.append(row)
        assert rank(mat) == 8
    return w


def main():
    t0 = time.time()
    R = Ring(NAMES)
    F = eight_cubic(R)
    T, r = check_A1_A2(F)
    print(f"A1 concise: gradient rank 8")
    print(f"A2 center equations: rank {r} of 64 unknowns, center dimension 5")
    rk = check_A3(T)
    print(f"A3 projected Koszul flattening (80 x 80): exact rank {rk}")
    check_simple_tensor_bound()
    print("    illustrative: K of four sample cubes has rank <= 6")
    worst = check_A4()
    print(f"A4 sum-of-cubes maps dominant for (m,r)=(2,2),(3,4),(4,5); five blocks give <= {worst} cubes; 6*{worst}={6*worst} < 58")
    w = check_A5(F)
    print(f"A5 four-block family: polynomial in t, f_0 = F, forms independent; weights {[str(q) for q in w]}")
    print(f"ALL ASSERTIONS HELD ({time.time() - t0:.2f} s)")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O: assertions are required.")
    main()
