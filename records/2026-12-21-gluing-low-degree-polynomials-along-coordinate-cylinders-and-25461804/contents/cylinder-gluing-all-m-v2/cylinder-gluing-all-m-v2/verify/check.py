#!/usr/bin/env python3
"""Exact checks for the cylinder-gluing paper (Lemma 4, Theorems 1 and 2, the constants of Corollary 3).

usage: python3 check.py        (do not pass -O; the script refuses to run without assertions)

What it does, all in exact finite-field or rational arithmetic:
1. Runs the recursive construction of Lemma 4 / Theorem 1(1) (`lift_all`, `extend_all_cylinders`)
   on a basis of ALL polynomially compatible cylinder data (computed by linear algebra), for
   structural cases with m = 3..6 (hyperplanes, intermediate flats, lines, points, a repeated
   subset I, an empty base) and for 120 random cases over GF(2), GF(3), GF(4), GF(5), GF(7),
   GF(8), GF(16), GF(17) with m in {2, 3, 4}, at the threshold h_i = max(1, sum_{alpha: i in I_alpha} w_alpha).
   At every recursive call it asserts the three conclusions of Lemma 4 (agreement on X_K = a,
   vanishing on every cylinder of the family, the degree bounds).
2. Theorem 1(2): computes dim(B_h cap F^Z) from parity checks and dim L from line codewords,
   and asserts equality (7 cases, with diagonal rescalings and point cylinders).
3. Theorem 2: builds the configuration of its proof for several (m, i, subsets, bounds) and
   asserts that the dual statement fails at h_i = K-1 and holds at h_i = K (all other h_j = |S_j|);
   also six hand-picked configurations.
4. Corollary 3: the exact integer recursions K'_m (the manuscript), K''_m (version 1 of this paper) and
   kappa_m (this version); the inequalities (A*), (B), (C*) for kappa_m, P = 2..1024, m <= 20; the
   Pascal identity of step (I') and the count of step (III) by enumerating all subsets for m <= 10;
   the constants rho = (1/r)(nu/K_r)^r at nu = 1/8 as exact fractions; and the r = 2 comparison
   with the constant of the manuscript's Theorem 1.3.

It does not check the proofs on paper; it tests the constructions and statements on finite cases.
"""

from __future__ import annotations

import itertools
import json
import random
import time
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


class Field:
    def __init__(self, p: int, mod_poly: Optional[int] = None, m: int = 1) -> None:
        self.p = p
        self.m = m
        self.mod_poly = mod_poly
        self.q = p ** m
        self.elems = list(range(self.q))
        if m == 1:
            self._inv = [0] + [pow(x, p - 2, p) for x in range(1, p)]
        else:
            assert p == 2 and mod_poly is not None
            self._inv = [0] * self.q
            for x in range(1, self.q):
                self._inv[x] = self.pow(x, self.q - 2)

    def add(self, a: int, b: int) -> int:
        return (a + b) % self.p if self.m == 1 else a ^ b

    def neg(self, a: int) -> int:
        return (-a) % self.p if self.m == 1 else a

    def sub(self, a: int, b: int) -> int:
        return (a - b) % self.p if self.m == 1 else a ^ b

    def mul(self, a: int, b: int) -> int:
        if self.m == 1:
            return (a * b) % self.p
        res = 0
        mod = self.mod_poly
        hi = 1 << self.m
        while b:
            if b & 1:
                res ^= a
            b >>= 1
            a <<= 1
            if a & hi:
                a ^= mod
        return res

    def inv(self, a: int) -> int:
        assert a != 0, "division by zero"
        return self._inv[a]

    def pow(self, a: int, e: int) -> int:
        res = 1
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res


Poly = Dict[Tuple[int, ...], int]


def p_const(c: int, m: int) -> Poly:
    return {} if c == 0 else {(0,) * m: c}


def p_var(i: int, m: int) -> Poly:
    e = [0] * m
    e[i] = 1
    return {tuple(e): 1}


def p_add(F: Field, a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for k, v in b.items():
        nv = F.add(out.get(k, 0), v)
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def p_sub(F: Field, a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for k, v in b.items():
        nv = F.sub(out.get(k, 0), v)
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def p_scale(F: Field, a: Poly, c: int) -> Poly:
    if c == 0:
        return {}
    return {k: F.mul(v, c) for k, v in a.items()}


def p_mul(F: Field, a: Poly, b: Poly) -> Poly:
    if not a or not b:
        return {}
    out: Poly = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple(x + y for x, y in zip(ka, kb))
            nv = F.add(out.get(k, 0), F.mul(va, vb))
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
    return out


def p_deg(p: Poly, var: int) -> int:
    if not p:
        return -1
    return max(k[var] for k in p)


def p_eval_partial(F: Field, p: Poly, fixed: Dict[int, int], m: int) -> Poly:
    out: Poly = {}
    for k, v in p.items():
        term = v
        nk = list(k)
        for idx, val in fixed.items():
            e = nk[idx]
            if e:
                term = F.mul(term, F.pow(val, e))
                nk[idx] = 0
        if term != 0:
            tk = tuple(nk)
            nv = F.add(out.get(tk, 0), term)
            if nv == 0:
                out.pop(tk, None)
            else:
                out[tk] = nv
    return out


def p_lin_factor(F: Field, var: int, c: int, m: int) -> Poly:
    return p_sub(F, p_var(var, m), p_const(c, m))


def rref_nullspace(F: Field, rows: List[List[int]], ncols: int) -> List[List[int]]:
    A = [r[:] for r in rows]
    nr = len(A)
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, nr) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        invp = F.inv(A[r][c])
        A[r] = [F.mul(x, invp) for x in A[r]]
        for i in range(nr):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [F.sub(A[i][j], F.mul(fac, A[r][j])) for j in range(ncols)]
        piv_cols.append(c)
        r += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        v = [0] * ncols
        v[fc] = 1
        for ri, pc in enumerate(piv_cols):
            if A[ri][fc] != 0:
                v[pc] = F.neg(A[ri][fc])
        basis.append(v)
    return basis


def matrix_rank(F: Field, rows: List[List[int]], ncols: int) -> int:
    A = [r[:] for r in rows]
    rk = 0
    for c in range(ncols):
        piv = next((i for i in range(rk, len(A)) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        invp = F.inv(A[rk][c])
        A[rk] = [F.mul(x, invp) for x in A[rk]]
        for i in range(rk + 1, len(A)):
            if A[i][c] != 0:
                fac = A[i][c]
                A[i] = [F.sub(A[i][j], F.mul(fac, A[rk][j])) for j in range(ncols)]
        rk += 1
    return rk


def compute_deltas(
    F: Field, m: int, I: Tuple[int, ...], bases: List[Tuple[int, ...]]
) -> Tuple[int, Dict[Tuple[int, ...], Poly]]:
    """Minimal interpolation bound w and delta interpolants L_p(X_I) with deg_j < w for j in I."""
    if not bases:
        return 0, {}
    if len(I) == 1:
        w = len(bases)
        i0 = I[0]
        out: Dict[Tuple[int, ...], Poly] = {}
        for p0 in bases:
            poly = p_const(1, m)
            denom = 1
            for q in bases:
                if q != p0:
                    poly = p_mul(F, poly, p_lin_factor(F, i0, q[0], m))
                    denom = F.mul(denom, F.sub(p0[0], q[0]))
            out[p0] = p_scale(F, poly, F.inv(denom))
        return w, out
    max_w = max(len({p[idx] for p in bases}) for idx in range(len(I)))
    for w in range(1, max_w + 1):
        exps = list(itertools.product(range(w), repeat=len(I)))
        M = []
        for p in bases:
            row = []
            for e in exps:
                v = 1
                for coord, deg in zip(p, e):
                    if deg:
                        v = F.mul(v, F.pow(coord, deg))
                row.append(v)
            M.append(row)
        if matrix_rank(F, M, len(exps)) == len(bases):
            ncols = len(exps)
            out = {}
            for idx_p, p0 in enumerate(bases):
                aug = [M[i][:] + [1 if i == idx_p else 0] for i in range(len(bases))]
                rk = 0
                piv_cols = []
                for c in range(ncols):
                    piv = next((i for i in range(rk, len(bases)) if aug[i][c] != 0), None)
                    if piv is None:
                        continue
                    aug[rk], aug[piv] = aug[piv], aug[rk]
                    invp = F.inv(aug[rk][c])
                    aug[rk] = [F.mul(x, invp) for x in aug[rk]]
                    for i in range(len(bases)):
                        if i != rk and aug[i][c] != 0:
                            fac = aug[i][c]
                            aug[i] = [F.sub(aug[i][j], F.mul(fac, aug[rk][j])) for j in range(ncols + 1)]
                    piv_cols.append(c)
                    rk += 1
                assert rk == len(bases)
                sol = [0] * ncols
                for ri, pc in enumerate(piv_cols):
                    sol[pc] = aug[ri][ncols]
                poly: Poly = {}
                for e, coef in zip(exps, sol):
                    if coef != 0:
                        fe = [0] * m
                        for ax, deg in zip(I, e):
                            fe[ax] = deg
                        poly[tuple(fe)] = coef
                out[p0] = poly
            return w, out
    raise AssertionError("failed to find interpolation bound")


# Indexed family entry: (I_tuple, W_list, w_bound, L_dict)
FamilyEntry = Tuple[Tuple[int, ...], List[Tuple[int, ...]], int, Dict[Tuple[int, ...], Poly]]

LIFT_CALL_COUNT = 0


def lift_all(
    F: Field,
    m: int,
    R: List[FamilyEntry],
    K: Tuple[int, ...],
    a_map: Dict[int, int],
    h_poly: Poly,
    D_map: Dict[int, int],
) -> Poly:
    """All-m General Cylinder Lift over ANY field F.

    Induction on lexicographic pair (|R|, |{alpha in R : I_alpha cap K != empty}|).
    """
    global LIFT_CALL_COUNT
    LIFT_CALL_COUNT += 1
    Kset = set(K)
    hit = [idx for idx, (Ia, _, _, _) in enumerate(R) if any(i in Kset for i in Ia)]
    if not hit:
        # base case: F_out = h; assert conclusions (1)-(3) here too
        assert p_eval_partial(F, h_poly, a_map, m) == h_poly
        for (Ia, Wa, _, _) in R:
            for q in Wa:
                assert p_eval_partial(F, h_poly, dict(zip(Ia, q)), m) == {}
        for j in range(m):
            if j not in Kset:
                assert p_deg(h_poly, j) < D_map[j]
            else:
                assert p_deg(h_poly, j) <= 0
        return h_poly

    idx0 = hit[-1]
    I0, W0, w0, L0 = R[idx0]
    R_prime = R[:idx0] + R[idx0 + 1 :]
    A = [i for i in I0 if i in Kset]
    C = [i for i in I0 if i not in Kset]

    if not C:
        a_I0 = tuple(a_map[i] for i in I0)
        if a_I0 in W0:
            assert h_poly == {}, f"incompatible polynomial at {I0}={a_I0}"
            return {}
        R_sub = R_prime
    else:
        W_star: List[Tuple[int, ...]] = []
        L_star: Dict[Tuple[int, ...], Poly] = {}
        seen = set()
        fixed_A = {i: a_map[i] for i in A}
        for p in W0:
            pmap = dict(zip(I0, p))
            if all(pmap[i] == a_map[i] for i in A):
                q = tuple(pmap[i] for i in C)
                if q not in seen:
                    seen.add(q)
                    W_star.append(q)
                    L_star[q] = p_eval_partial(F, L0[p], fixed_A, m)
        R_sub = R_prime + [(tuple(C), W_star, w0, L_star)] if W_star else R_prime

    F1 = lift_all(F, m, R_sub, K, a_map, h_poly, D_map)
    res = F1
    for p in W0:
        pmap = dict(zip(I0, p))
        diffs = [i for i in A if pmap[i] != a_map[i]]
        if not diffs:
            continue
        jp = diffs[0]
        hp = p_eval_partial(F, F1, pmap, m)
        Dp: Dict[int, int] = {}
        for j in range(m):
            if j not in I0:
                if j not in Kset:
                    Dp[j] = D_map[j]
                else:
                    Dp[j] = sum(w for (Ia, _, w, _) in R_prime if j in Ia) + 1
        Hp = lift_all(F, m, R_prime, I0, pmap, hp, Dp)
        coeff = F.inv(F.sub(pmap[jp], a_map[jp]))
        fac = p_scale(F, p_lin_factor(F, jp, a_map[jp], m), coeff)
        term = p_mul(F, p_mul(F, fac, L0[p]), Hp)
        res = p_sub(F, res, term)

    # Verify all inductive invariants at every node!
    assert p_eval_partial(F, res, a_map, m) == h_poly
    for (Ia, Wa, _, _) in R:
        for q in Wa:
            assert p_eval_partial(F, res, dict(zip(Ia, q)), m) == {}
    for j in range(m):
        if j not in Kset:
            assert p_deg(res, j) < D_map[j], f"j={j}: deg={p_deg(res, j)} >= {D_map[j]}"
        else:
            bound = sum(w for (Ia, _, w, _) in R if j in Ia)
            assert p_deg(res, j) <= bound, f"j={j}: deg={p_deg(res, j)} > {bound}"
    return res


def extend_all_cylinders(
    F: Field,
    m: int,
    families: List[Tuple[Tuple[int, ...], List[Tuple[int, ...]]]],
    h_bounds: Sequence[int],
    data_polys: Dict[Tuple[int, Tuple[int, ...]], Poly],
) -> Poly:
    """Extend compatible cylinder data indexed by family position."""
    R_full: List[Tuple[int, FamilyEntry]] = []
    for fid, (I, W) in enumerate(families):
        if not W:
            continue
        w, L = compute_deltas(F, m, I, W)
        R_full.append((fid, (I, W, w, L)))
    for i in range(m):
        need = max(1, sum(w for (_, (I, _, w, _)) in R_full if i in I))
        assert h_bounds[i] >= need, f"h[{i}]={h_bounds[i]} < {need}"
    g: Poly = {}
    R_done: List[FamilyEntry] = []
    for fid, entry in R_full:
        I, W, w, L = entry
        gI: Poly = {}
        for p in W:
            pmap = dict(zip(I, p))
            orig = data_polys[(fid, p)]
            prev = p_eval_partial(F, g, pmap, m)
            resid = p_sub(F, orig, prev)
            Dmap = {j: h_bounds[j] for j in range(m) if j not in I}
            Fp = lift_all(F, m, R_done, I, pmap, resid, Dmap)
            gI = p_add(F, gI, p_mul(F, L[p], Fp))
        g = p_add(F, g, gI)
        R_done.append(entry)
    for j in range(m):
        assert p_deg(g, j) < h_bounds[j]
    for fid, (I, W, _, _) in R_full:
        for p in W:
            assert p_eval_partial(F, g, dict(zip(I, p)), m) == data_polys[(fid, p)]
    return g


def compat_nullspace_all(
    F: Field,
    m: int,
    families: List[Tuple[Tuple[int, ...], List[Tuple[int, ...]]]],
    h_bounds: Sequence[int],
) -> List[Dict[Tuple[int, Tuple[int, ...]], Poly]]:
    """Build full basis of ALL polynomially compatible cylinder data (no planted polynomial!)."""
    vars_idx: Dict[Tuple[int, Tuple[int, ...], Tuple[int, ...]], int] = {}
    nvars = 0
    for fid, (I, W) in enumerate(families):
        free = [j for j in range(m) if j not in I]
        exps = list(itertools.product(*(range(h_bounds[j]) for j in free)))
        for p in W:
            for e in exps:
                vars_idx[(fid, p, e)] = nvars
                nvars += 1
    if nvars == 0:
        return []
    eqs: List[List[int]] = []
    for a in range(len(families)):
        Ia, Wa = families[a]
        free_a = [j for j in range(m) if j not in Ia]
        exps_a = list(itertools.product(*(range(h_bounds[j]) for j in free_a)))
        for b in range(a + 1, len(families)):
            Ib, Wb = families[b]
            free_b = [j for j in range(m) if j not in Ib]
            exps_b = list(itertools.product(*(range(h_bounds[j]) for j in free_b)))
            common_fix = [j for j in Ia if j in Ib]
            common_free = [j for j in range(m) if j not in Ia and j not in Ib]
            for pa in Wa:
                ma = dict(zip(Ia, pa))
                for pb in Wb:
                    mb = dict(zip(Ib, pb))
                    if any(ma[j] != mb[j] for j in common_fix):
                        continue
                    for ce in itertools.product(*(range(h_bounds[j]) for j in common_free)):
                        ce_map = dict(zip(common_free, ce))
                        row = [0] * nvars
                        for ea in exps_a:
                            ea_map = dict(zip(free_a, ea))
                            if any(ea_map[j] != ce_map[j] for j in common_free):
                                continue
                            val = 1
                            for j in free_a:
                                if j in mb and ea_map[j]:
                                    val = F.mul(val, F.pow(mb[j], ea_map[j]))
                            row[vars_idx[(a, pa, ea)]] = F.add(row[vars_idx[(a, pa, ea)]], val)
                        for eb in exps_b:
                            eb_map = dict(zip(free_b, eb))
                            if any(eb_map[j] != ce_map[j] for j in common_free):
                                continue
                            val = 1
                            for j in free_b:
                                if j in ma and eb_map[j]:
                                    val = F.mul(val, F.pow(ma[j], eb_map[j]))
                            row[vars_idx[(b, pb, eb)]] = F.sub(row[vars_idx[(b, pb, eb)]], val)
                        if any(row):
                            eqs.append(row)
    basis_vecs = rref_nullspace(F, eqs, nvars)
    out = []
    for vec in basis_vecs:
        dp: Dict[Tuple[int, Tuple[int, ...]], Poly] = {}
        for fid, (I, W) in enumerate(families):
            free = [j for j in range(m) if j not in I]
            exps = list(itertools.product(*(range(h_bounds[j]) for j in free)))
            for p in W:
                poly: Poly = {}
                for e in exps:
                    c = vec[vars_idx[(fid, p, e)]]
                    if c != 0:
                        fe = [0] * m
                        for ax, deg in zip(free, e):
                            fe[ax] = deg
                        poly[tuple(fe)] = c
                dp[(fid, p)] = poly
        out.append(dp)
    return out


def parity_weights(F: Field, S: Sequence[int]) -> List[int]:
    out = []
    for i, x in enumerate(S):
        prod = 1
        for j, xp in enumerate(S):
            if i != j:
                prod = F.mul(prod, F.sub(x, xp))
        out.append(F.inv(prod))
    return out


def check_dual_cylinders(
    F: Field,
    S_list: Sequence[Sequence[int]],
    families: List[Tuple[Tuple[int, ...], List[Tuple[int, ...]]]],
    h: Sequence[int],
    D: Optional[Sequence[Dict[int, int]]] = None,
) -> Tuple[int, int, int]:
    """Independent parity-check duality test: dim(B_h cap F^Z) vs dim(L_free)."""
    m = len(S_list)
    Zset = set()
    for I, bases in families:
        free = [i for i in range(m) if i not in I]
        for a in bases:
            for vals in itertools.product(*(S_list[j] for j in free)):
                pt = [0] * m
                for i, v in zip(I, a):
                    pt[i] = v
                for j, v in zip(free, vals):
                    pt[j] = v
                Zset.add(tuple(pt))
    Z = sorted(Zset)
    if not Z:
        return 0, 0, 0
    idx = {pt: i for i, pt in enumerate(Z)}
    vs_ax = []
    for i in range(m):
        vw = dict(zip(S_list[i], parity_weights(F, S_list[i])))
        if D is not None:
            vw = {x: F.mul(vw[x], F.inv(D[i][x])) for x in S_list[i]}
        vs_ax.append(vw)
    vs = []
    for pt in Z:
        val = 1
        for i in range(m):
            val = F.mul(val, vs_ax[i][pt[i]])
        vs.append(val)
    rows = []
    for degs in itertools.product(*(range(hi) for hi in h)):
        row = []
        for pos, pt in enumerate(Z):
            val = vs[pos]
            for i, d in enumerate(degs):
                if d:
                    val = F.mul(val, F.pow(pt[i], d))
            row.append(val)
        if any(row):
            rows.append(row)
    bh_dim = len(rref_nullspace(F, rows, len(Z)))
    lgen = []
    for k in range(m):
        dim_k = len(S_list[k]) - h[k]
        if dim_k <= 0:
            continue
        other = [i for i in range(m) if i != k]
        seen = set()
        for I, bases in families:
            if k in I:
                continue  # points I=[m] have no free directions
            free_other = [i for i in other if i not in I]
            for a in bases:
                for vals in itertools.product(*(S_list[j] for j in free_other)):
                    pmap = dict(zip(I, a))
                    for j, v in zip(free_other, vals):
                        pmap[j] = v
                    key = tuple(pmap[i] for i in other)
                    if key in seen:
                        continue
                    seen.add(key)
                    for d in range(dim_k):
                        vec = [0] * len(Z)
                        for x in S_list[k]:
                            pt = [0] * m
                            for i, v in pmap.items():
                                pt[i] = v
                            pt[k] = x
                            sc = D[k][x] if D is not None else 1
                            vec[idx[tuple(pt)]] = F.mul(sc, F.pow(x, d))
                        lgen.append(vec)
    # L must lie in B_h: every line codeword passes every parity check (so equal dimensions mean equal spaces)
    for vec in lgen:
        for row in rows:
            acc = 0
            for x, y in zip(row, vec):
                if y:
                    acc = F.add(acc, F.mul(x, y))
            assert acc == 0, "a line codeword fails a parity check"
    l_dim = matrix_rank(F, lgen, len(Z))
    return bh_dim, l_dim, len(Z)


def main() -> None:
    t0 = time.time()
    F2 = Field(2)
    F3 = Field(3)
    F4 = Field(2, mod_poly=0b111, m=2)
    F5 = Field(5)
    F7 = Field(7)
    F8 = Field(2, mod_poly=0b1011, m=3)
    F16 = Field(2, mod_poly=0b10011, m=4)
    F17 = Field(17)

    # 1. Structural LiftAll tests across m = 3, 4, 5, 6 (incl. duplicate subset I,
    #    overlapping planes/lines, point cylinders I=[m], empty families, and orderings!)
    structural_cases = [
        ("m3_planes_lines_points_GF8", F8, 3, [
            ((0,), [(0,), (1,)]),
            ((1, 2), [(0, 0), (1, 2)]),
            ((0, 2), [(0, 1), (2, 3)]),
            ((0, 1), [(1, 0), (3, 1)]),
            ((0, 1, 2), [(4, 4, 4), (0, 5, 5)]),
        ]),
        ("m3_lines_reversed_points_first_GF16", F16, 3, [
            ((0, 1, 2), [(0, 0, 0), (1, 1, 1)]),
            ((0, 1), [(0, 0), (2, 3)]),
            ((0, 2), [(0, 0), (2, 1)]),
            ((1, 2), [(0, 0), (1, 2)]),
        ]),
        ("m4_lines_16_hypercube_GF17", F17, 4, [
            ((1, 2, 3), [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 1, 1)]),
            ((0, 2, 3), [(0, 0, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1)]),
            ((0, 1, 3), [(0, 0, 0), (0, 0, 1), (1, 1, 0)]),
            ((0, 1, 2), [(0, 0, 0), (1, 0, 1)]),
        ]),
        ("m4_duplicate_subset_multiset_collision_GF7", F7, 4, [
            ((0, 1, 2), [(0, 0, 0), (1, 1, 1)]),
            ((0, 1, 3), [(0, 0, 0), (2, 1, 2)]),
            ((2, 3), [(0, 0), (1, 2)]),
            ((2, 3), [(0, 1)]),  # intentionally repeats subset (2, 3)!
        ]),
        ("m4_mixed_all_dims_plus_points_GF7", F7, 4, [
            ((0,), [(0,)]),
            ((1, 2), [(0, 0), (1, 1)]),
            ((1, 3), [(1, 1)]),
            ((0, 2, 3), [(1, 0, 1)]),
            ((1, 2, 3), [(2, 1, 0)]),
            ((0, 1, 2, 3), [(3, 3, 3, 3), (0, 2, 2, 1)]),
        ]),
        ("m4_overlap_beta_2244_GF5", F5, 4, [
            ((2, 3), [(0, 0), (1, 1)]),
            ((0, 2), [(0, 0), (1, 0)]),
            ((1, 3), [(0, 0), (1, 1)]),
        ]),
        ("m5_mixed_dims_plus_points_GF17", F17, 5, [
            ((0, 1), [(0, 0), (1, 1)]),
            ((2, 3), [(0, 0)]),
            ((0, 2, 4), [(0, 0, 0)]),
            ((1, 2, 3, 4), [(0, 0, 0, 0)]),
            ((0, 1, 3, 4), [(0, 0, 0, 0)]),
            ((0, 1, 2, 3, 4), [(0, 0, 0, 0, 0), (2, 1, 3, 4, 5)]),
        ]),
        ("m6_mixed_dims_GF17", F17, 6, [
            ((0, 1, 2), [(0, 0, 0)]),
            ((2, 3, 4), [(0, 0, 0)]),
            ((1, 3, 5), [(0, 1, 0)]),
            ((0, 1, 2, 3, 4), [(0, 0, 0, 0, 0)]),
            ((1, 2, 3, 4, 5), [(0, 0, 0, 0, 0)]),
        ]),
        ("m4_empty_family_edge_GF2", F2, 4, [
            ((0, 1), []),
            ((0, 1, 2), [(0, 0, 0)]),
            ((2, 3), [(0, 0)]),
        ]),
    ]
    structural_results = []
    for name, F, m, fams in structural_cases:
        ws = [(I, W, compute_deltas(F, m, I, W)[0]) for I, W in fams]
        hb = [max(1, sum(w for I, _, w in ws if i in I)) for i in range(m)]
        basis = compat_nullspace_all(F, m, fams, hb)
        rng = random.Random(7)
        samp = basis  # the whole basis of compatible data
        c0 = LIFT_CALL_COUNT
        for dp in samp:
            extend_all_cylinders(F, m, fams, hb, dp)
        structural_results.append({
            "name": name, "m": m, "h": hb,
            "nullspace_dim": len(basis), "tested": len(samp),
            "lift_calls": LIFT_CALL_COUNT - c0, "ok": True,
        })

    # 2. Random stress test across GF(2), GF(3), GF(4), GF(5), GF(7), GF(8), GF(16), GF(17), m=2,3,4
    rng = random.Random(20261220)
    rand_pass = 0
    rand_vecs = 0
    for fname, F in [
        ("GF(2)", F2), ("GF(3)", F3), ("GF(4)", F4), ("GF(5)", F5),
        ("GF(7)", F7), ("GF(8)", F8), ("GF(16)", F16), ("GF(17)", F17),
    ]:
        for _ in range(15):
            m = rng.choice([2, 3, 4])
            all_I = [I for r in range(1, m + 1) for I in itertools.combinations(range(m), r)]
            chosen = rng.sample(all_I, rng.randint(1, min(len(all_I), 5)))
            S = rng.sample(F.elems, min(F.q, 4))
            fams = []
            for I in chosen:
                pts = list(itertools.product(S, repeat=len(I)))
                k = rng.choice([0, 1, 2])
                fams.append((I, rng.sample(pts, min(k, len(pts))) if k > 0 else []))
            ws = [(I, W, compute_deltas(F, m, I, W)[0]) for I, W in fams]
            hb = [max(1, sum(w for I, _, w in ws if i in I)) for i in range(m)]
            basis = compat_nullspace_all(F, m, fams, hb)
            samp = basis  # the whole basis of compatible data
            for dp in samp:
                extend_all_cylinders(F, m, fams, hb, dp)
            rand_pass += 1
            rand_vecs += len(samp)

    # 3. Independent dual-code parity-check checks (incl. diagonal rescaling D_i,
    #    positive-dimensional cylinders + point cylinders I=[m]!)
    dual_checks = []
    S4_7 = [0, 1, 2, 3]
    D4_7 = [{x: (x + 1) % 7 or 1 for x in S4_7} for _ in range(4)]
    S4_5 = [0, 1, 2, 3]
    S4_4 = F4.elems
    dual_specs = [
        ("m3_planes_lines_points_GF7_rescaled", F7, [S4_7] * 3, [
            ((0,), [(0,)]), ((1, 2), [(0, 0)]), ((0, 2), [(1, 1)]), ((0, 1, 2), [(2, 2, 2)]),
        ], (3, 2, 3), [{x: (x + 2) % 7 or 1 for x in S4_7} for _ in range(3)]),
        ("m4_nasty_4433_GF5", F5, [S4_5] * 4, [
            ((0, 1, 2), [(0, 0, 0), (1, 1, 1)]),
            ((0, 1, 3), [(0, 0, 0), (2, 1, 2)]),
            ((2, 3), [(0, 0)]),
        ], (4, 4, 3, 3), None),
        ("m4_mixed_2333_GF5", F5, [S4_5] * 4, [
            ((0,), [(0,)]), ((1, 2), [(0, 0)]), ((1, 3), [(1, 1)]),
            ((0, 2, 3), [(1, 0, 1)]), ((1, 2, 3), [(2, 1, 0)]),
        ], (2, 3, 3, 3), None),
        ("m4_mixed_with_point_GF7_rescaled", F7, [S4_7] * 4, [
            ((0,), [(0,)]), ((1, 2), [(0, 0)]), ((0, 2, 3), [(1, 1, 1)]), ((0, 1, 2, 3), [(3, 3, 3, 3)]),
        ], (3, 2, 3, 2), D4_7),
        ("m4_overlap_beta_2244_GF5", F5, [S4_5] * 4, [
            ((2, 3), [(0, 0), (1, 1)]), ((0, 2), [(0, 0), (1, 0)]), ((1, 3), [(0, 0), (1, 1)]),
        ], (2, 2, 4, 4), None),
        ("m4_disj_lines_w1111_GF4", F4, [S4_4] * 4, [
            ((1, 2, 3), [(0, 0, 0)]), ((0, 2, 3), [(1, 1, 0)]),
            ((0, 1, 3), [(2, 2, 1)]), ((0, 1, 2), [(3, 3, 2)]),
        ], (3, 3, 3, 3), None),
        ("m4_quad_lines_w1111_GF7_rescaled", F7, [S4_7] * 4, [
            ((1, 2, 3), [(0, 0, 0)]), ((0, 2, 3), [(0, 0, 0)]),
            ((0, 1, 3), [(0, 0, 0)]), ((0, 1, 2), [(0, 0, 0)]),
        ], (3, 3, 3, 3), D4_7),
    ]
    for name, F, S_list, fams, h, D in dual_specs:
        bh, ln, nz = check_dual_cylinders(F, S_list, fams, h, D=D)
        assert bh == ln, f"DUAL FAIL {name}: bh={bh} != ln={ln}"
        dual_checks.append({"name": name, "h": list(h), "dim_bh": bh, "dim_L": ln, "Z": nz, "equal": True})

    # 4. Exact sharpness witnesses: h_i = (sum_{I ni i} w_I) - 1 fails even when ALL h_j (j != i) are maximal!
    S5_7 = [0, 1, 2, 3, 4]
    sharp_specs = [
        ("m3_lines_w11_h144_vs_244_GF7", F7, [S5_7] * 3, [
            ((0, 2), [(0, 0)]), ((0, 1), [(1, 0)]),
        ], (1, 4, 4)),
        ("m3_lines_w21_h244_vs_344_GF7", F7, [S5_7] * 3, [
            ((0, 2), [(0, 0), (1, 0)]), ((0, 1), [(2, 0)]),
        ], (2, 4, 4)),
        ("m4_lines_w111_h2444_vs_3444_GF7", F7, [S5_7] * 4, [
            ((0, 2, 3), [(0, 0, 0)]), ((0, 1, 3), [(1, 0, 0)]), ((0, 1, 2), [(2, 0, 0)]),
        ], (2, 4, 4, 4)),
        ("m4_lines_w211_h3444_vs_4444_GF7", F7, [S5_7] * 4, [
            ((0, 2, 3), [(0, 0, 0), (1, 0, 0)]), ((0, 1, 3), [(2, 0, 0)]), ((0, 1, 2), [(3, 0, 0)]),
        ], (3, 4, 4, 4)),
        ("m4_mixed_plane_line_point_h2444_vs_3444_GF7", F7, [S5_7] * 4, [
            ((0,), [(0,)]), ((0, 1, 2), [(1, 0, 0)]), ((0, 1, 2, 3), [(2, 0, 0, 0)]),
        ], (2, 4, 4, 4)),
        ("m4_disj_lines_w1111_h1111_GF4", F4, [S4_4] * 4, [
            ((1, 2, 3), [(0, 0, 0)]), ((0, 2, 3), [(1, 1, 0)]),
            ((0, 1, 3), [(2, 2, 1)]), ((0, 1, 2), [(3, 3, 2)]),
        ], (1, 1, 1, 1)),
    ]
    sharp_results = []
    for name, F, S_list, fams, h_bad in sharp_specs:
        bh, ln, nz = check_dual_cylinders(F, S_list, fams, h_bad)
        assert bh > ln, f"expected sharpness failure on {name}, got {bh} == {ln}"
        # Also verify the exact tight boundary h_0 + 1 passes!
        h_good = (h_bad[0] + 1,) + h_bad[1:] if "vs_" in name else None
        good_ok = None
        if h_good is not None:
            bh2, ln2, _ = check_dual_cylinders(F, S_list, fams, h_good)
            assert bh2 == ln2, f"expected pass at {h_good} on {name}, got {bh2} != {ln2}"
            good_ok = f"{bh2}=={ln2}"
        sharp_results.append({
            "name": name, "h_bad": list(h_bad), "dim_bh": bh, "dim_L": ln,
            "gap": bh - ln, "h_good_check": good_ok,
        })

    # 4b. Theorem 2: the configuration of its proof, built generically.
    def theorem5_config(m, i, subsets, ws, S_list, base):
        """Blocks A_alpha of sizes w_alpha in S_i; W_alpha = {p: p_i in A_alpha, p_j = b_j (j in I_alpha, j != i)}."""
        K = sum(ws)
        a = list(S_list[i][:K])
        fams, pos = [], 0
        for I, w in zip(subsets, ws):
            block = a[pos:pos + w]
            pos += w
            W = []
            for x in block:
                W.append(tuple(x if j == i else base[j] for j in I))
            fams.append((tuple(I), W))
        return fams, K

    thm5_specs = [
        # (field, m, i, subsets (each containing i), bounds, |S_j|)
        (F7, 2, 0, [(0,), (0, 1)], [2, 1], 5),
        (F7, 3, 1, [(0, 1), (1, 2), (0, 1, 2)], [1, 2, 1], 5),
        (F5, 3, 2, [(2,), (0, 2), (1, 2)], [1, 1, 2], 5),
        (F4, 3, 0, [(0, 1), (0, 2)], [1, 2], 4),
        (F7, 4, 3, [(3,), (0, 3), (1, 2, 3), (0, 1, 2, 3)], [1, 1, 2, 1], 5),
        (F8, 4, 1, [(1, 2), (0, 1, 3)], [2, 2], 5),
        (F3, 2, 1, [(1,), (0, 1)], [1, 1], 3),
        (F2, 2, 0, [(0, 1), (0, 1)], [1, 1], 2),
    ]
    thm5_results = []
    for F, m, i, subsets, ws, n in thm5_specs:
        S_list = [F.elems[:n]] * m
        base = [S_list[j][0] for j in range(m)]
        fams, K = theorem5_config(m, i, subsets, ws, S_list, base)
        # each base admits interpolation with bound exactly w_alpha
        for (I, W), w in zip(fams, ws):
            assert compute_deltas(F, m, I, W)[0] == w
        h_bad = tuple(K - 1 if j == i else n for j in range(m))
        h_good = tuple(K if j == i else n for j in range(m))
        assert K - 1 >= 1 and K <= n
        bh, ln, _ = check_dual_cylinders(F, S_list, fams, h_bad)
        assert bh > ln, (m, i, subsets, ws, bh, ln)
        bh2, ln2, _ = check_dual_cylinders(F, S_list, fams, h_good)
        assert bh2 == ln2, (m, i, subsets, ws, bh2, ln2)
        thm5_results.append({"m": m, "i": i + 1, "K": K, "fail_at_K_minus_1": f"{bh}>{ln}",
                             "hold_at_K": f"{bh2}=={ln2}"})

    # 5. Corollary 3: the three constant sequences, the inequalities used in Section 4, the Pascal
    #    identity of step (I') and the count of step (III) by explicit enumeration of subsets, and rho.
    from math import comb

    def K_manuscript(P, m):          # K'_m of the manuscript (Theorem 1.4 there; characteristic two)
        K = 2
        for mm in range(2, m + 1):
            K = mm * mm * 2 ** (mm + 1) * (K + P + 1)
        return K

    def K_v1(P, m):                  # K''_m of version 1 of this paper (characteristic two)
        if m == 1:
            return 2
        K = max(10, 2 * P + 3)
        for mm in range(3, m + 1):
            K = 2 ** mm * K + 2 * (mm - 1)
        return K

    def kappa_all(P, m, k2=None, plus=True):   # kappa_m of this version (every prime power P)
        k = {1: 2, 2: (2 * P + 3) if k2 is None else k2}
        for mm in range(3, m + 1):
            k[mm] = sum(comb(mm - 1, j - 1) * k[j] for j in range(1, mm)) + (2 * (mm - 1) if plus else 0)
        return k

    def S_C(k, mm):
        return sum(comb(mm - 1, j - 1) * k[j] for j in range(1, mm))

    for P in (2, 4, 8, 16):
        assert K_manuscript(P, 2) == 32 * (P + 3) and K_manuscript(P, 3) == 144 * (33 * P + 97)
    for P in range(2, 1025):
        k = kappa_all(P, 20)
        for mm in range(2, 21):
            sc = S_C(k, mm)
            assert k[mm] >= sc + 2 * (mm - 1), ("(A*)", P, mm)              # (A*)
            assert k[mm] >= mm * (P + mm - 1) + (mm - 1), ("(B)", P, mm)     # (B)
            assert k[mm] >= sc, ("(C*)", P, mm)                               # (C*)
            assert k[mm] >= k[mm - 1] >= 2
            if mm >= 3:
                assert k[mm] == sc + 2 * (mm - 1)
        if P <= 64 and P & (P - 1) == 0:     # the manuscript's and version 1's recursions satisfy their own inequalities
            for mm in range(2, 21):
                Km, Kmp = K_manuscript(P, mm), K_manuscript(P, mm - 1)
                assert Km >= 2 ** mm * Kmp + 2 * (mm - 1) and Km >= mm * (P + mm - 1) + (mm - 1)
                assert K_v1(P, mm) >= 2 ** mm * K_v1(P, mm - 1) + 2 * (mm - 1)
    # Pascal identity (step (I')) and the count of step (III), by enumerating subsets of J = {0..m-1}
    n_pascal = 0
    for P in (2, 3, 5):
        k = kappa_all(P, 10)
        for mm in range(2, 11):
            sc = S_C(k, mm)
            J = range(mm)
            subsets = [frozenset(c) for r in range(1, mm) for c in itertools.combinations(J, r)]
            for j in J:   # step (III): sum over proper nonempty I containing j of kappa_|I|
                assert sum(k[len(I)] for I in subsets if j in I) == sc
            for I0 in subsets:   # step (I'): sum over nonempty I subset I0 of w_{I,j}
                for j in J:
                    tot = sum(k[len(I)] if j in I else k[mm - len(I)] for I in subsets if I <= I0)
                    assert tot <= sc
                    if len(I0) == mm - 1:
                        assert tot == sc, ("Pascal identity", P, mm, sorted(I0), j)
                    n_pascal += 1
    nu = Fraction(1, 8)
    k_table = []
    for P, rs in ((2, (2, 3, 4, 5, 6)), (3, (2, 3, 4)), (4, (2, 3, 4)), (5, (2, 3, 4))):
        k = kappa_all(P, 6)
        for r in rs:
            Kn = k[r]
            rho_n = Fraction(1, r) * (nu / Kn) ** r
            row = {"P": P, "r": r, "K_new": Kn, "rho_new": f"{float(rho_n):.4e}", "rho_new_exact": str(rho_n)}
            if P & (P - 1) == 0:   # the manuscript's Theorem 1.4 and version 1 cover characteristic two only
                Ko, K1 = K_manuscript(P, r), K_v1(P, r)
                rho_o = Fraction(1, r) * (nu / Ko) ** r
                rho_1 = Fraction(1, r) * (nu / K1) ** r
                assert rho_n / rho_o == Fraction(Ko, Kn) ** r and rho_n / rho_1 == Fraction(K1, Kn) ** r
                assert Kn <= K1 <= Ko
                row.update({"K_manuscript": Ko, "K_v1": K1, "rho_manuscript": f"{float(rho_o):.4e}",
                            "rho_v1": f"{float(rho_1):.4e}",
                            "gain_manuscript_exact": str(rho_n / rho_o), "gain_v1_exact": str(rho_n / rho_1),
                            "K_ratio_v1": f"{float(Fraction(K1, Kn)):.2f}"})
            k_table.append(row)
    assert [kappa_all(2, 6)[r] for r in (2, 3, 4, 5, 6)] == [7, 20, 89, 514, 3707]
    assert [K_v1(2, r) for r in (2, 3, 4, 5, 6)] == [10, 84, 1350, 43208, 2765322]
    # r = 2: nu^2 / (2 (2P+3)^2) against nu^2 / (8 (P+5)^2) of the manuscript's Theorem 1.3, every prime power P
    two_dir = []
    for P in (2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 25, 27, 32, 49, 64, 81, 125, 128):
        r2 = Fraction(1, 2) * (nu / kappa_all(P, 2)[2]) ** 2
        assert r2 == nu ** 2 / (2 * (2 * P + 3) ** 2)
        t13 = nu ** 2 / (8 * (P + 5) ** 2)
        assert r2 > t13
        two_dir.append({"P": P, "rho_r2_new": str(r2), "rho_thm13": str(t13), "ratio": f"{float(r2 / t13):.3f}"})

    out = {
        "structural_lift": structural_results,
        "random_lift": {"passed": rand_pass},
        "dual_checks": dual_checks,
        "sharpness_witnesses": sharp_results,
        "theorem5_configurations": thm5_results,
        "K_table": k_table,
        "two_direction_comparison": two_dir,
    }
    print(json.dumps(out, indent=1))
    calls = sum(r["lift_calls"] for r in structural_results)
    nvec = sum(r["tested"] for r in structural_results)
    print(f"structural cases: {len(structural_results)} ({nvec} basis vectors of compatible data, all tested; "
          f"{calls} recursive calls, invariants asserted at each)")
    print(f"random cases: {rand_pass} ({rand_vecs} basis vectors of compatible data, all tested)")
    print(f"dual-code equalities: {len(dual_checks)}")
    print(f"sharpness: {len(sharp_results)} hand-picked + {len(thm5_results)} Theorem 2 configurations fail at h_i = K-1")
    print(f"elapsed {time.time() - t0:.2f} s")
    print(f"Pascal identity and step (III) count: {n_pascal} (P, m, I0, j) cases")
    print("all assertions held: Lemma 4 and Theorem 1 on every tested case; Theorem 2 configurations fail at K-1 "
          "and pass at K; the constants kappa_m satisfy (A*), (B), (C*) for P = 2..1024, m <= 20")


if __name__ == "__main__":
    main()
