#!/usr/bin/env python3
"""Exact finite-field checks for the paper "Gluing codewords and functions along unions of
coordinate cylinders: general linear codes, products of algebraic curves, and symmetric polynomials".

  [1] Theorem 1 (linear codes: surjective restriction to the projections T_i suffices) and its dual form,
      Corollary 2 (products of curves: deg D_i >= |T_i| + 2 g_i - 1) and Theorem 3 (sharpness at
      deg D_i = |T_i| + 2 g_i - 2) on the elliptic curve E13: y^2 = x^3 + x + 1 over GF(13) and the
      Hermitian curves H4 (q = 2, over GF(4)) and H9 (q = 3, over GF(9)).
  [2] Lemma 7 (recursive lift on a product of curves) and Theorem 4 (pole-order bound, and the mixed
      bound with a set U of coordinates treated by Corollary 2) on E13^m, H4^m, H9^m, m = 2, 3, 4.
  [3] Theorem 5 (symmetric and alternating polynomials of bounded degree in each variable, glued along
      the hyperplanes X_i = a) over GF(2), GF(3), GF(4), GF(5), GF(7), GF(9), GF(11), and the total-degree
      example of Theorem 5(3).

Every verdict comes from an assertion; the script refuses to run under python -O.
`--base` runs block [1] only; `--mutate` asserts a false statement and must exit 1.
The script checks finite instances; it does not check the proofs for all fields and all m.
"""

import argparse
import json
import random
import sys
from itertools import permutations, product


def require_assertions() -> None:
    if not __debug__:
        raise RuntimeError("Verification requires assertions. Disable Python optimization.")


require_assertions()


# ---------------------------------------------------------------------------
# Exact finite field arithmetic (GF(p), GF(4), GF(9))
# ---------------------------------------------------------------------------

class PrimeField:
    def __init__(self, p: int):
        self.p = p
        self.q = p
        self.elems = list(range(p))

    def add(self, a, b): return (a + b) % self.p
    def sub(self, a, b): return (a - b) % self.p
    def mul(self, a, b): return (a * b) % self.p
    def inv(self, a):
        a %= self.p
        if a == 0:
            raise ZeroDivisionError
        return pow(a, self.p - 2, self.p)
    def pow(self, a, e): return pow(a % self.p, e, self.p)
    def neg(self, a): return (-a) % self.p


class GF4:
    """F_2[t]/(t^2 + t + 1)."""
    q = 4
    elems = [0, 1, 2, 3]
    _inv = {1: 1, 2: 3, 3: 2}

    def add(self, a, b): return a ^ b
    def sub(self, a, b): return a ^ b
    def neg(self, a): return a
    def mul(self, a, b):
        r = 0
        for i in range(2):
            if (b >> i) & 1:
                r ^= (a << i)
        for i in range(3, 1, -1):
            if (r >> i) & 1:
                r ^= (0b111 << (i - 2))
        return r
    def inv(self, a): return self._inv[a]
    def pow(self, a, e):
        r = 1
        for _ in range(e):
            r = self.mul(r, a)
        return r


class GF9:
    """F_3[t]/(t^2 + 1), element = a0 + 3*a1."""
    q = 9
    elems = list(range(9))

    def __init__(self):
        self._mul = [[self._mul_raw(a, b) for b in range(9)] for a in range(9)]
        self._inv = [0] * 9
        for a in range(1, 9):
            for b in range(1, 9):
                if self._mul[a][b] == 1:
                    self._inv[a] = b

    def _mul_raw(self, a, b):
        a0, a1 = a % 3, a // 3
        b0, b1 = b % 3, b // 3
        return ((a0 * b1 + a1 * b0) % 3) * 3 + (a0 * b0 - a1 * b1) % 3

    def add(self, a, b): return ((a // 3 + b // 3) % 3) * 3 + (a % 3 + b % 3) % 3
    def sub(self, a, b): return ((a // 3 - b // 3) % 3) * 3 + (a % 3 - b % 3) % 3
    def neg(self, a): return ((3 - a // 3) % 3) * 3 + (3 - a % 3) % 3
    def mul(self, a, b): return self._mul[a][b]
    def inv(self, a):
        if a == 0:
            raise ZeroDivisionError
        return self._inv[a]
    def pow(self, a, e):
        r = 1
        for _ in range(e):
            r = self._mul[r][a]
        return r


def rref(rows, F, ncols=None):
    if not rows:
        return [], []
    m = len(rows)
    n = len(rows[0]) if ncols is None else ncols
    mat = [list(r) for r in rows]
    rk = 0
    pivs = []
    for c in range(n):
        piv = -1
        for i in range(rk, m):
            if mat[i][c]:
                piv = i
                break
        if piv == -1:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv = F.inv(mat[rk][c])
        mat[rk] = [F.mul(x, inv) for x in mat[rk]]
        for i in range(m):
            if i != rk and mat[i][c]:
                f = mat[i][c]
                mat[i] = [F.sub(mat[i][j], F.mul(f, mat[rk][j])) for j in range(n)]
        pivs.append(c)
        rk += 1
    return mat, pivs


def rank_F(rows, F, ncols=None):
    _, pivs = rref(rows, F, ncols)
    return len(pivs)


def nullspace_F(rows, ncols, F):
    mat, pivs = rref(rows, F, ncols)
    pset = set(pivs)
    basis = []
    for fc in range(ncols):
        if fc in pset:
            continue
        v = [0] * ncols
        v[fc] = 1
        for ri, pc in enumerate(pivs):
            v[pc] = F.neg(mat[ri][fc])
        basis.append(v)
    return basis


def solve_F(A, b, F):
    """Solve A x = b over F (A is list of rows, len(b) == len(A))."""
    m = len(A)
    n = len(A[0])
    aug = [list(A[i]) + [b[i]] for i in range(m)]
    mat, pivs = rref(aug, F, n + 1)
    if n in pivs:
        return None
    x = [0] * n
    for ri, pc in enumerate(pivs):
        x[pc] = mat[ri][n]
    return x


# ---------------------------------------------------------------------------
# Smooth curve models: E13 (g=1, sigma=3), H4 (g=1, sigma=3), H9 (g=3, sigma=4)
# ---------------------------------------------------------------------------

class OnePointCurve:
    def __init__(self, name, F, pts, g, wx, wy, y_max_exp, sigma):
        self.name = name
        self.F = F
        self.pts = pts  # list of (x, y) affine points
        self.n = len(pts)
        self.g = g
        self.wx = wx
        self.wy = wy
        self.y_max_exp = y_max_exp
        self.sigma = sigma
        self._basis_cache = {}
        self._sep_cache = {}

    def basis(self, d):
        """Monomials (a, b) with b < y_max_exp and wx*a + wy*b <= d (pole order <= d)."""
        if d < 0:
            return []
        if d not in self._basis_cache:
            ms = [
                (a, b)
                for a in range(d // self.wx + 1)
                for b in range(self.y_max_exp)
                if self.wx * a + self.wy * b <= d
            ]
            ms.sort(key=lambda t: (self.wx * t[0] + self.wy * t[1], t[1]))
            self._basis_cache[d] = ms
        return self._basis_cache[d]

    def eval_mono(self, m, pidx):
        x, y = self.pts[pidx]
        return self.F.mul(self.F.pow(x, m[0]), self.F.pow(y, m[1]))

    def eval_poly(self, poly, pidx):
        s = 0
        for m, c in poly.items():
            if c:
                s = self.F.add(s, self.F.mul(c, self.eval_mono(m, pidx)))
        return s

    def pole_order(self, poly):
        mx = -1
        for m, c in poly.items():
            if c:
                po = self.wx * m[0] + self.wy * m[1]
                if po > mx:
                    mx = po
        return mx

    def separator(self, a_idx, p_idx):
        """Return dict poly in L(sigma * P_inf) with s(a)=0 and s(p)=1."""
        assert a_idx != p_idx
        key = (a_idx, p_idx)
        if key not in self._sep_cache:
            ax, ay = self.pts[a_idx]
            px, py = self.pts[p_idx]
            if ax != px:
                inv = self.F.inv(self.F.sub(px, ax))
                poly = {(1, 0): inv, (0, 0): self.F.mul(self.F.neg(ax), inv)}
            else:
                assert ay != py
                inv = self.F.inv(self.F.sub(py, ay))
                poly = {(0, 1): inv, (0, 0): self.F.mul(self.F.neg(ay), inv)}
            assert self.pole_order(poly) <= self.sigma
            assert self.eval_poly(poly, a_idx) == 0
            assert self.eval_poly(poly, p_idx) == 1
            self._sep_cache[key] = poly
        return self._sep_cache[key]

    def verify_sigma_exact(self):
        # Verify sigma separates all distinct pairs, and sigma-1 fails for at least one pair
        for i in range(self.n):
            for j in range(i + 1, self.n):
                self.separator(i, j)
        b_prev = self.basis(self.sigma - 1)
        found_fail = False
        for i in range(self.n):
            for j in range(i + 1, self.n):
                row_i = [self.eval_mono(m, i) for m in b_prev]
                row_j = [self.eval_mono(m, j) for m in b_prev]
                if row_i == row_j:
                    found_fail = True
                    break
            if found_fail:
                break
        assert found_fail, f"{self.name}: sigma={self.sigma} is not minimal!"


def make_curves():
    F13 = PrimeField(13)
    E13_pts = [(x, y) for x in F13.elems for y in F13.elems if F13.pow(y, 2) == F13.add(F13.pow(x, 3), F13.add(x, 1))]
    E13 = OnePointCurve("E13", F13, E13_pts, g=1, wx=2, wy=3, y_max_exp=2, sigma=3)
    assert E13.n == 17

    F4 = GF4()
    H4_pts = [(x, y) for x in F4.elems for y in F4.elems if F4.add(F4.pow(y, 2), y) == F4.pow(x, 3)]
    H4 = OnePointCurve("H4", F4, H4_pts, g=1, wx=2, wy=3, y_max_exp=2, sigma=3)
    assert H4.n == 8

    F9 = GF9()
    H9_pts = [(x, y) for x in F9.elems for y in F9.elems if F9.add(F9.pow(y, 3), y) == F9.pow(x, 4)]
    H9 = OnePointCurve("H9", F9, H9_pts, g=3, wx=3, wy=4, y_max_exp=3, sigma=4)
    assert H9.n == 27

    for C in (E13, H4, H9):
        C.verify_sigma_exact()
    return E13, H4, H9


# ---------------------------------------------------------------------------
# Sparse multivariate tensor polynomial helpers: dict {(m_0,...,m_{m-1}): coeff}
# where m_i is a curve monomial (a_i, b_i) or None (absent coord)
# ---------------------------------------------------------------------------

def poly_add(p1, p2, F, sign=1):
    out = dict(p1)
    for k, v in p2.items():
        dv = v if sign == 1 else F.neg(v)
        nv = F.add(out.get(k, 0), dv)
        if nv:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


class CurveProductAlgebra:
    """Exact polynomial algebra on C_0 x ... x C_{m-1} using curve relations."""

    def __init__(self, curves, rel_fn):
        self.curves = curves
        self.m = len(curves)
        self.F = curves[0].F
        self.rel_fn = rel_fn  # rel_fn(ci, a, b) -> dict {(a',b'): coeff} reducing y^b for b >= y_max_exp
        self._prod_cache = [{} for _ in range(self.m)]

    def mul_mono_1d(self, ci, m1, m2):
        key = (m1, m2)
        cache = self._prod_cache[ci]
        if key not in cache:
            a = m1[0] + m2[0]
            b = m1[1] + m2[1]
            cache[key] = self.rel_fn(ci, a, b)
        return cache[key]

    def mul(self, p1, p2):
        F = self.F
        out = {}
        for k1, c1 in p1.items():
            for k2, c2 in p2.items():
                cc = F.mul(c1, c2)
                # Multiply coordinate-by-coordinate
                cur = {(): cc}
                for ci in range(self.m):
                    red = self.mul_mono_1d(ci, k1[ci], k2[ci])
                    nxt = {}
                    for pk, pv in cur.items():
                        for mk, mv in red.items():
                            nk = pk + (mk,)
                            nv = F.add(nxt.get(nk, 0), F.mul(pv, mv))
                            if nv:
                                nxt[nk] = nv
                            elif nk in nxt:
                                del nxt[nk]
                    cur = nxt
                for nk, nv in cur.items():
                    sv = F.add(out.get(nk, 0), nv)
                    if sv:
                        out[nk] = sv
                    elif nk in out:
                        del out[nk]
        return out

    def restrict(self, p, fixed_dict):
        """Substitute X_i = pts[fixed_dict[i]] for i in fixed_dict; keep zero tuple (0,0) in fixed coords."""
        F = self.F
        out = {}
        for k, c in p.items():
            val = c
            nk = list(k)
            for ci, pidx in fixed_dict.items():
                val = F.mul(val, self.curves[ci].eval_mono(k[ci], pidx))
                nk[ci] = (0, 0)
                if val == 0:
                    break
            if val:
                nt = tuple(nk)
                sv = F.add(out.get(nt, 0), val)
                if sv:
                    out[nt] = sv
                elif nt in out:
                    del out[nt]
        return out

    def pole_orders(self, p):
        pos = [-1] * self.m
        for k, c in p.items():
            if c:
                for ci in range(self.m):
                    po = self.curves[ci].wx * k[ci][0] + self.curves[ci].wy * k[ci][1]
                    if po > pos[ci]:
                        pos[ci] = po
        return pos

    def embed_1d(self, ci, poly_1d):
        out = {}
        zero = (0, 0)
        for mon, c in poly_1d.items():
            if c:
                k = [zero] * self.m
                k[ci] = mon
                out[tuple(k)] = c
        return out

    def is_zero(self, p):
        return len(p) == 0


def make_curve_rel(C):
    F = C.F
    if C.name == "E13":
        # y^2 = x^3 + x + 1
        def rel(_, a, b):
            cur = {(a, b): 1}
            changed = True
            while changed:
                changed = False
                nxt = {}
                for (aa, bb), c in cur.items():
                    if bb >= 2:
                        changed = True
                        for da, dc in ((3, 1), (1, 1), (0, 1)):
                            k = (aa + da, bb - 2)
                            nxt[k] = F.add(nxt.get(k, 0), F.mul(c, dc))
                    else:
                        nxt[(aa, bb)] = F.add(nxt.get((aa, bb), 0), c)
                cur = {k: v for k, v in nxt.items() if v}
            return cur
        return rel
    if C.name == "H4":
        # y^2 = y + x^3 in char 2
        def rel(_, a, b):
            cur = {(a, b): 1}
            changed = True
            while changed:
                changed = False
                nxt = {}
                for (aa, bb), c in cur.items():
                    if bb >= 2:
                        changed = True
                        for da, db, dc in ((0, 1, 1), (3, 0, 1)):
                            k = (aa + da, bb - 2 + db)
                            nxt[k] = F.add(nxt.get(k, 0), F.mul(c, dc))
                    else:
                        nxt[(aa, bb)] = F.add(nxt.get((aa, bb), 0), c)
                cur = {k: v for k, v in nxt.items() if v}
            return cur
        return rel
    if C.name == "H9":
        # y^3 = -y + x^4 in GF(9)
        def rel(_, a, b):
            cur = {(a, b): 1}
            changed = True
            while changed:
                changed = False
                nxt = {}
                for (aa, bb), c in cur.items():
                    if bb >= 3:
                        changed = True
                        for da, db, dc in ((0, 1, F.neg(1)), (4, 0, 1)):
                            k = (aa + da, bb - 3 + db)
                            nxt[k] = F.add(nxt.get(k, 0), F.mul(c, dc))
                    else:
                        nxt[(aa, bb)] = F.add(nxt.get((aa, bb), 0), c)
                cur = {k: v for k, v in nxt.items() if v}
            return cur
        return rel
    raise ValueError(C.name)


# ---------------------------------------------------------------------------
# Theorem 2: Recursive AG LiftAll algorithm on C_0 x ... x C_{m-1}
# ---------------------------------------------------------------------------

def build_delta_interpolants(alg, I_tuple, W_list, w_pole):
    """Build exact delta interpolants L_p in tensor_{j in I} L(w_pole * P_{j,inf}) for p in W."""
    F = alg.F
    I = list(I_tuple)
    bases = [alg.curves[j].basis(w_pole) for j in I]
    mon_tuples = list(product(*bases))
    # Build evaluation matrix (rows = W_list, cols = mon_tuples)
    A = []
    for p in W_list:
        row = []
        for mt in mon_tuples:
            val = 1
            for idx, j in enumerate(I):
                val = F.mul(val, alg.curves[j].eval_mono(mt[idx], p[idx]))
                if val == 0:
                    break
            row.append(val)
        A.append(row)
    interps = {}
    zero = (0, 0)
    for ti, p in enumerate(W_list):
        b = [1 if i == ti else 0 for i in range(len(W_list))]
        sol = solve_F(A, b, F)
        assert sol is not None, f"W not interpolable at pole order {w_pole}!"
        poly = {}
        for ci, coeff in enumerate(sol):
            if coeff:
                k = [zero] * alg.m
                for idx, j in enumerate(I):
                    k[j] = mon_tuples[ci][idx]
                poly[tuple(k)] = coeff
        interps[p] = poly
    return interps


def ag_lift_all(alg, R, K, a, h_poly, D_free, stats=None):
    """Exact recursive AG Lemma 1 on C_0 x ... x C_{m-1}.
    R: list of dicts {'I': tuple, 'W': list, 'w_pole': int, 'L': {p: poly}}
    K: tuple of coords, a: tuple of point indices matching K
    D_free: dict {j: max_pole_order} for j not in K
    Returns F_out with:
      1) F_out|_{X_K = a} == h_poly
      2) F_out|_{X_{I} = p} == 0 for all (I, W) in R, p in W
      3) pole_j(F_out) <= D_free[j] (j not in K) and <= sum_{R: j in I} (w_pole + sigma_j) (j in K).
    """
    if stats is not None:
        stats["calls"] += 1
    F = alg.F
    m = alg.m
    K_set = set(K)
    a_map = dict(zip(K, a))
    # Hypothesis of Lemma 7 (recursive lift): for j outside K, d_j >= max(0, sum_{alpha in R, j in I_alpha}(w_alpha + sigma_j) - sigma_j).
    for j in range(m):
        if j not in K_set:
            need = sum(en["w_pole"] + alg.curves[j].sigma for en in R if j in en["I"]) - alg.curves[j].sigma
            assert D_free[j] >= max(0, need), f"Lemma 7 (recursive lift) hypothesis fails at j={j}: {D_free[j]} < {need}"
    stats_h = stats if stats is not None else {}
    stats_h["hyp_checks"] = stats_h.get("hyp_checks", 0) + 1

    # Find first entry intersecting K
    hit_idx = -1
    for idx, entry in enumerate(R):
        if any(j in K_set for j in entry["I"]):
            hit_idx = idx
            break
    if hit_idx == -1:
        pos = alg.pole_orders(h_poly)
        for j in range(m):
            if j in K_set:
                assert pos[j] <= 0
            else:
                assert pos[j] <= D_free[j], f"Base pole violation at j={j}: {pos[j]} > {D_free[j]}"
        return dict(h_poly)

    e0 = R[hit_idx]
    R_prime = R[:hit_idx] + R[hit_idx + 1:]
    I0 = e0["I"]
    I0_set = set(I0)
    A = [j for j in K if j in I0_set]
    B = [j for j in K if j not in I0_set]
    C = [j for j in I0 if j not in K_set]
    E = [j for j in range(m) if j not in K_set and j not in I0_set]

    # Subcase 1: C empty and a_{I0} in W0
    if not C:
        a_I0 = tuple(a_map[j] for j in I0)
        if a_I0 in e0["L"]:
            assert alg.is_zero(h_poly), "Incompatible h_poly in Subcase 1!"
            return {}
        R_sub = R_prime
    else:
        W_star = []
        L_star = {}
        fix_A = {j: a_map[j] for j in A}
        for p in e0["W"]:
            pmap = dict(zip(I0, p))
            if all(pmap[j] == a_map[j] for j in A):
                q = tuple(pmap[j] for j in C)
                W_star.append(q)
                L_star[q] = alg.restrict(e0["L"][p], fix_A)
        if W_star:
            R_sub = R_prime + [{"I": tuple(C), "W": W_star, "w_pole": e0["w_pole"], "L": L_star}]
        else:
            R_sub = R_prime

    F1 = ag_lift_all(alg, R_sub, K, a, h_poly, D_free, stats)

    # Kill remaining p in W0 with p_A != a_A
    s_j = {
        j: sum(en["w_pole"] + alg.curves[j].sigma for en in R_prime if j in en["I"])
        for j in range(m)
    }
    F_out = dict(F1)
    for p in e0["W"]:
        pmap = dict(zip(I0, p))
        diffs = [j for j in A if pmap[j] != a_map[j]]
        if not diffs:
            continue
        jp = diffs[0]
        hp = alg.restrict(F1, pmap)
        D_p = {}
        for j in E:
            D_p[j] = D_free[j]
        for j in B:
            D_p[j] = s_j[j]
        Hp = ag_lift_all(alg, R_prime, I0, p, hp, D_p, stats)
        sep_1d = alg.curves[jp].separator(a_map[jp], pmap[jp])
        sep_full = alg.embed_1d(jp, sep_1d)
        term = alg.mul(sep_full, alg.mul(e0["L"][p], Hp))
        F_out = poly_add(F_out, term, F, sign=-1)

    # Strict invariants on every recursive return!
    assert alg.restrict(F_out, a_map) == h_poly
    for en in R:
        for p in en["W"]:
            assert alg.is_zero(alg.restrict(F_out, dict(zip(en["I"], p))))
    pos = alg.pole_orders(F_out)
    for j in range(m):
        if j in K_set:
            bound = sum(en["w_pole"] + alg.curves[j].sigma for en in R if j in en["I"])
            assert pos[j] <= bound, f"Pole overflow on K coord {j}: {pos[j]} > {bound}"
        else:
            assert pos[j] <= D_free[j], f"Pole overflow on free coord {j}: {pos[j]} > {D_free[j]}"
    return F_out


def ag_glue(alg, fams, g_data, D_bounds, U_set=frozenset(), stats=None):
    """Combined Theorem 1 (coords in U_set) + Theorem 2 (coords in U_set^c) gluing!"""
    F = alg.F
    m = alg.m
    if U_set:
        # Peel first coordinate u in U_set using Theorem 1 Lagrange basis in L(D_bounds[u]).
        # Step 1: glue all cylinders with u not in I first (so g_0 holds for ALL X_u, not just T_u!).
        # Step 2: for each x in T_u, solve reduced problem on X_u = x matching residual (u in I)
        #         and vanishing identically on all cylinders with u not in I.
        u = min(U_set)
        T_u = sorted({dict(zip(I, p))[u] for (I, W, _) in fams if u in I for p in W})
        U_rest = U_set - {u}
        if not T_u:
            return ag_glue(alg, fams, g_data, D_bounds, U_rest, stats)

        fams_no_u = []
        data_no_u = {}
        fams_with_u = []
        for aidx, (I, W, w_pole) in enumerate(fams):
            if u not in I:
                nidx = len(fams_no_u)
                fams_no_u.append((I, W, w_pole))
                for p in W:
                    data_no_u[(nidx, p)] = g_data[(aidx, p)]
            else:
                fams_with_u.append((aidx, I, W, w_pole))

        if fams_no_u:
            g0 = ag_glue(alg, fams_no_u, data_no_u, D_bounds, U_rest, stats)
        else:
            g0 = {}

        bu = alg.curves[u].basis(D_bounds[u])
        A = [[alg.curves[u].eval_mono(mon, x) for mon in bu] for x in T_u]
        L_u = {}
        for ti, x in enumerate(T_u):
            b = [1 if i == ti else 0 for i in range(len(T_u))]
            sol = solve_F(A, b, F)
            assert sol is not None, f"Theorem 1 failed: ev_T not surjective at coord {u}, D={D_bounds[u]}"
            L_u[x] = alg.embed_1d(u, {bu[ci]: c for ci, c in enumerate(sol) if c})

        out = dict(g0)
        for x in T_u:
            sub_fams = []
            sub_data = {}
            # First add all u-free cylinders with ZERO target (preserves g0 identically for all X_u!)
            for (I, W, w_pole) in fams_no_u:
                sidx = len(sub_fams)
                sub_fams.append((I, W, w_pole))
                for p in W:
                    sub_data[(sidx, p)] = {}
            # Next add residuals on X_u = x for cylinders with u in I
            gx_forced = None
            for (aidx, I, W, w_pole) in fams_with_u:
                I_new = tuple(j for j in I if j != u)
                if not I_new:
                    for p in W:
                        if dict(zip(I, p))[u] == x:
                            gx_forced = poly_add(g_data[(aidx, p)], alg.restrict(g0, {u: x}), F, sign=-1)
                else:
                    W_new = [tuple(pv for j, pv in zip(I, p) if j != u) for p in W if dict(zip(I, p))[u] == x]
                    if W_new:
                        sidx = len(sub_fams)
                        sub_fams.append((I_new, W_new, w_pole))
                        for p in W:
                            if dict(zip(I, p))[u] == x:
                                pn = tuple(pv for j, pv in zip(I, p) if j != u)
                                sub_data[(sidx, pn)] = poly_add(
                                    g_data[(aidx, p)], alg.restrict(g0, dict(zip(I, p))), F, sign=-1
                                )
            if gx_forced is not None:
                gx = gx_forced
            else:
                gx = ag_glue(alg, sub_fams, sub_data, D_bounds, U_rest, stats)
            out = poly_add(out, alg.mul(L_u[x], gx), F)

        for aidx, (I, W, _) in enumerate(fams):
            for p in W:
                assert alg.restrict(out, dict(zip(I, p))) == g_data[(aidx, p)]
        pos = alg.pole_orders(out)
        for j in range(m):
            assert pos[j] <= D_bounds[j]
        return out

    # Pure Theorem 2 (AG LiftAll)
    R = []
    g = {}
    for aidx, (I, W, w_pole) in enumerate(fams):
        L_map = build_delta_interpolants(alg, I, W, w_pole)
        D_free = {j: D_bounds[j] for j in range(m) if j not in I}
        for p in W:
            pmap = dict(zip(I, p))
            rp = poly_add(g_data[(aidx, p)], alg.restrict(g, pmap), F, sign=-1)
            Fp = ag_lift_all(alg, R, I, p, rp, D_free, stats)
            g = poly_add(g, alg.mul(L_map[p], Fp), F)
        R.append({"I": I, "W": W, "w_pole": w_pole, "L": L_map})
    for aidx, (I, W, _) in enumerate(fams):
        for p in W:
            assert alg.restrict(g, dict(zip(I, p))) == g_data[(aidx, p)]
    pos = alg.pole_orders(g)
    for j in range(m):
        assert pos[j] <= D_bounds[j], f"Final pole overflow j={j}: {pos[j]} > {D_bounds[j]}"
    return g


# ---------------------------------------------------------------------------
# Dual-code exactness test: dim(B cap F^Z) == dim(L_free)
# ---------------------------------------------------------------------------

def check_dual_exact(V_bases, n, fams, F):
    m = len(V_bases)
    Z_set = set()
    for I, W in fams:
        free = [j for j in range(m) if j not in I]
        for wp in W:
            for fp in product(range(n), repeat=len(free)):
                pt = [0] * m
                for idx, val in zip(I, wp):
                    pt[idx] = val
                for idx, val in zip(free, fp):
                    pt[idx] = val
                Z_set.add(tuple(pt))
    Z = sorted(Z_set)
    rows = []
    for idxs in product(*[range(len(b)) for b in V_bases]):
        row = []
        for z in Z:
            val = 1
            for i in range(m):
                val = F.mul(val, V_bases[i][idxs[i]][z[i]])
                if val == 0:
                    break
            row.append(val)
        if any(row):
            rows.append(row)
    dim_bh = len(Z) - rank_F(rows, F, len(Z))
    z_idx = {z: k for k, z in enumerate(Z)}
    C_bases = [nullspace_F(V_bases[i], n, F) for i in range(m)]
    lkeys = set()
    lrows = []
    for I, W in fams:
        free = [j for j in range(m) if j not in I]
        for j in free:
            of = [u for u in free if u != j]
            for wp in W:
                for op in product(range(n), repeat=len(of)):
                    base = [0] * m
                    for idx, val in zip(I, wp):
                        base[idx] = val
                    for idx, val in zip(of, op):
                        base[idx] = val
                    base[j] = -1
                    key = (j, tuple(base))
                    if key in lkeys:
                        continue
                    lkeys.add(key)
                    for cw in C_bases[j]:
                        row = [0] * len(Z)
                        for xi in range(n):
                            if cw[xi]:
                                pt = base[:]
                                pt[j] = xi
                                row[z_idx[tuple(pt)]] = cw[xi]
                        lrows.append(row)
    dim_L = rank_F(lrows, F, len(Z))
    return len(Z), dim_bh, dim_L


SUMMARY = {}


def test_theorem_1(E13, H4, H9):
    print("[1] Theorem 1 (linear codes), Corollary 2 (curve products) and Theorem 3 (sharpness):")
    F5 = PrimeField(5)
    rs_V = lambda h, n, F: [[F.pow(x, e) for x in range(n)] for e in range(h)]
    fams_ov = [((0, 1), [(0, 0), (1, 0)]), ((0, 2), [(0, 1), (1, 1)])]
    _, b1, l1 = check_dual_exact([rs_V(1, 5, F5), rs_V(2, 5, F5), rs_V(2, 5, F5)], 5, fams_ov, F5)
    _, b2, l2 = check_dual_exact([rs_V(2, 5, F5), rs_V(2, 5, F5), rs_V(2, 5, F5)], 5, fams_ov, F5)
    assert b1 > l1 and b2 == l2
    print(f"  RS GF(5) overlapping projections |T|=(2,1,1): h=(1,2,2) FAIL({b1}!={l1}), h=(2,2,2) OK({b2}=={l2}) [Theorem 1 of doi:10.5281/zenodo.25454467 asks h=(4,2,2)]")

    # Remark (b), converse example: 4 points of F_5^2 interpolable with bound 2 in each variable
    pts4 = [(0, 0), (1, 1), (2, 0), (3, 1)]
    M4 = [[1, x1, x2, x1 * x2] for (x1, x2) in pts4]
    def det_mod(M, p):
        if len(M) == 1:
            return M[0][0] % p
        return sum((-1) ** c * M[0][c] * det_mod([r[:c] + r[c + 1:] for r in M[1:]], p) for c in range(len(M))) % p
    assert det_mod(M4, 5) == 1 and rank_F(M4, F5, 4) == 4
    print("  F_5^2 points (0,0),(1,1),(2,0),(3,1): evaluation matrix of 1, X1, X2, X1X2 has determinant 1")

    F2 = PrimeField(2)
    V_rep = [[1, 1, 1, 1]]  # C = even weight, d(C)=2
    _, bb1, ll1 = check_dual_exact([V_rep] * 3, 4, [((0, 1), [(0, 0)]), ((0, 2), [(0, 1)])], F2)
    _, bb2, ll2 = check_dual_exact([V_rep] * 3, 4, [((0, 1), [(0, 0)]), ((0, 2), [(1, 1)])], F2)
    assert bb1 == ll1 and bb2 > ll2
    print(f"  GF(2) d=2 code: |T|=(1,1,1) OK({bb1}=={ll1}), |T|=(2,1,1) FAIL({bb2}!={ll2})")

    # Sharpness of AG Corollary 1.1: rank(ev_T) at D = |T| + 2g - 2 vs |T| + 2g - 1
    def curve_ev_rank(C, T_idx, D):
        b = C.basis(D)
        mat = [[C.eval_mono(m, ti) for ti in T_idx] for m in b]
        return len(b), rank_F(mat, C.F, len(T_idx))

    # E13 (g=1): k=1,2,3 involution pairs (same x, opp y)
    by_x_e = {}
    for i, (x, y) in enumerate(E13.pts):
        by_x_e.setdefault(x, []).append(i)
    epairs = [v for v in by_x_e.values() if len(v) == 2]
    for k in (1, 2, 3):
        T = [i for pr in epairs[:k] for i in pr]
        _, rk_bad = curve_ev_rank(E13, T, 2 * k + 2 * E13.g - 2)
        _, rk_ok = curve_ev_rank(E13, T, 2 * k + 2 * E13.g - 1)
        assert rk_bad == 2 * k - 1 and rk_ok == 2 * k
    print("  E13 (g=1) sharpness for k=1,2,3 involution pairs: D=|T|+2g-2 gives rank=|T|-1, D=|T|+2g-1 gives |T| OK")

    # H4 (q=2, g=1): k=1,2 fibers of x
    for k in (1, 2):
        T = [i for i, (x, y) in enumerate(H4.pts) if x < k]
        assert len(T) == 2 * k
        _, rk_bad = curve_ev_rank(H4, T, 2 * k + 2 * H4.g - 2)
        _, rk_ok = curve_ev_rank(H4, T, 2 * k + 2 * H4.g - 1)
        assert rk_bad == 2 * k - 1 and rk_ok == 2 * k
    print("  H4  (q=2, g=1) sharpness for k=1,2 x-fibers: D=|T|+2g-2 gives rank=|T|-1, D=|T|+2g-1 gives |T| OK")

    # H9 (q=3, g=3, non-hyperelliptic): k=1,2,3 fibers of x
    for k in (1, 2, 3):
        T = [i for i, (x, y) in enumerate(H9.pts) if x < k]
        assert len(T) == 3 * k
        _, rk_bad = curve_ev_rank(H9, T, 3 * k + 2 * H9.g - 2)
        _, rk_ok = curve_ev_rank(H9, T, 3 * k + 2 * H9.g - 1)
        assert rk_bad == 3 * k - 1 and rk_ok == 3 * k
    print("  H9  (q=3, g=3) sharpness for k=1,2,3 x-fibers: D=|T|+2g-2 gives rank=|T|-1, D=|T|+2g-1 gives |T| OK")
    # Figure 1(b): rank of ev_T on L(d P_inf) for T = two x-fibers of H9 (|T| = 6), d = 0..14
    T6 = [i for i, (x, y) in enumerate(H9.pts) if x < 2]
    curve = []
    for d in range(0, 15):
        dimL, rk = curve_ev_rank(H9, T6, d)
        assert dimL == len(H9.basis(d))
        if d > 2 * H9.g - 2:
            assert dimL == d + 1 - H9.g  # Riemann-Roch count of the monomial basis
        curve.append([d, dimL, rk])
    assert curve[3 * 2 + 2 * H9.g - 2][2] == 5 and curve[3 * 2 + 2 * H9.g - 1][2] == 6
    assert all(r[2] < 6 for r in curve[: 3 * 2 + 2 * H9.g - 1])
    SUMMARY["fig_rank_H9_T6"] = curve

    # Full 3D dual-code test on E13^3 (involution pair, D_0=2 fails, D_0=3 succeeds) and H4^3
    V_c = lambda C, D: [[C.eval_mono(m, i) for i in range(C.n)] for m in C.basis(D)]
    f_e13 = [((0, 1), [(epairs[0][0], 0)]), ((0, 2), [(epairs[0][1], 0)])]
    _, be2, le2 = check_dual_exact([V_c(E13, 2), V_c(E13, 4), V_c(E13, 4)], E13.n, f_e13, E13.F)
    _, be3, le3 = check_dual_exact([V_c(E13, 3), V_c(E13, 4), V_c(E13, 4)], E13.n, f_e13, E13.F)
    assert be2 == le2 + 1 and be3 == le3
    print(f"  E13^3 dual code (inv_pair): D=(2,4,4) FAIL({be2}!={le2}), D=(3,4,4) OK({be3}=={le3})")

    f_h4 = [((0, 1), [(0, 0)]), ((0, 2), [(1, 0)])]  # (0,0) and (0,1) on H4!
    _, bh2, lh2 = check_dual_exact([V_c(H4, 2), V_c(H4, 4), V_c(H4, 4)], H4.n, f_h4, H4.F)
    _, bh3, lh3 = check_dual_exact([V_c(H4, 3), V_c(H4, 4), V_c(H4, 4)], H4.n, f_h4, H4.F)
    assert bh2 == lh2 + 1 and bh3 == lh3
    print(f"  H4^3  dual code (x=0 fiber): D=(2,4,4) FAIL({bh2}!={lh2}), D=(3,4,4) OK({bh3}=={lh3})")


def sample_compatible_data(alg, fams, D_bounds, rng):
    """Build compatible cylinder data by sampling a random global section in tensor L(D_i)."""
    F = alg.F
    m = alg.m
    bases = [alg.curves[i].basis(D_bounds[i]) for i in range(m)]
    # Pick random sparse polynomial (up to 15 random terms)
    g_true = {}
    for _ in range(15):
        k = tuple(rng.choice(bases[i]) for i in range(m))
        c = rng.choice(F.elems[1:])
        g_true[k] = F.add(g_true.get(k, 0), c)
    g_true = {k: v for k, v in g_true.items() if v}
    g_data = {}
    for aidx, (I, W, _) in enumerate(fams):
        for p in W:
            g_data[(aidx, p)] = alg.restrict(g_true, dict(zip(I, p)))
    return g_data


def test_theorem_2(E13, H4, H9):
    print("\n[2] Lemma 7 (recursive lift) and Theorem 4 (pole-order bound, mixed bound with U) on curve products:")
    rng = random.Random(20261220)
    stats = {"calls": 0}

    # Test 2a: Non-product 9-point d=4 sets on H9^3 (Theorem 2 strictly beats Theorem 1!)
    alg9 = CurveProductAlgebra([H9, H9, H9], make_curve_rel(H9))
    b4 = H9.basis(4)
    def find_9pt(pool):
        for _ in range(80):
            us = rng.sample(pool, 9)
            vs = rng.sample(range(27), 9)
            W = list(zip(us, vs))
            mat = [[H9.F.mul(H9.eval_mono(mx, u), H9.eval_mono(my, v)) for mx in b4 for my in b4] for (u, v) in W]
            if rank_F(mat, H9.F, len(mat[0])) == 9:
                return W
        raise RuntimeError("no 9pt set")

    W1 = find_9pt(list(range(0, 9)))
    W2 = find_9pt(list(range(9, 18)))
    W3 = find_9pt(list(range(18, 27)))
    # s=2: |T_0|=18 => Thm 1 needs D_0>=23; Thm 2 needs D_0>=4+(4+4)=12!
    fams_s2 = [((0, 1), W1, 4), ((0, 2), W2, 4)]
    D_s2 = [12, 4, 4]
    gd2 = sample_compatible_data(alg9, fams_s2, D_s2, rng)
    ag_glue(alg9, fams_s2, gd2, D_s2, frozenset(), stats)
    # Direct dual-code exactness check on H9^3 s=2 (Theorem 2-only regime, |Z|=486)
    V_h9 = lambda D: [[H9.eval_mono(m, i) for i in range(H9.n)] for m in H9.basis(D)]
    z9, b9, l9 = check_dual_exact([V_h9(12), V_h9(4), V_h9(4)], H9.n, [(I, W) for I, W, _ in fams_s2], H9.F)
    assert z9 == 486 and b9 == l9
    SUMMARY["H9_s2_dual"] = [z9, b9, l9]
    print(f"  H9^3 s=2 (two 9-pt d=4 sets, |T_0|=18): Theorem 4 at D={D_s2}: extension OK + dual form ({b9}=={l9}, |Z|={z9}) [Corollary 2 asks D_0 >= 23]")

    # s=3: |T_0|=27 => Thm 1 needs D_0>=32 (vacuous > 27!); Thm 2 needs D_0>=4+8+8=20 < 27!
    fams_s3 = [((0, 1), W1, 4), ((0, 2), W2, 4), ((0, 1), W3, 4)]
    D_s3 = [20, 12, 4]
    gd3 = sample_compatible_data(alg9, fams_s3, D_s3, rng)
    ag_glue(alg9, fams_s3, gd3, D_s3, frozenset(), stats)
    # Arbitrary NON-global-sampled data on H9^3 s=3 (W1, W2, W3 have disjoint x_0 coords, so any slices are compatible!)
    gd3_arb = {}
    for aidx, (I, W, _) in enumerate(fams_s3):
        free_j = [j for j in range(3) if j not in I][0]
        bf = H9.basis(D_s3[free_j])
        for p in W:
            poly = {}
            for _ in range(4):
                mon = rng.choice(bf)
                k = [(0, 0), (0, 0), (0, 0)]
                k[free_j] = mon
                kt = tuple(k)
                poly[kt] = H9.F.add(poly.get(kt, 0), rng.choice(H9.F.elems[1:]))
            gd3_arb[(aidx, p)] = {k: v for k, v in poly.items() if v}
    ag_glue(alg9, fams_s3, gd3_arb, D_s3, frozenset(), stats)
    print(f"  H9^3 s=3 (three 9-pt d=4 sets, |T_0|=27): Theorem 4 at D={D_s3}: extension OK (restricted global data + arbitrary data) [Corollary 2 asks D_0 >= 32 > 27]")

    # Test 2b: Hybrid U={0}, U^c={1,2} on H9^3 (coord 0 has s=5 w=0 points => Thm 1 gives D_0=5+5=10 vs Thm 2's 16!)
    fams_hyb = [
        ((0, 1), [(0, 0)], 0),
        ((0, 1), [(1, 1)], 0),
        ((0, 2), [(2, 2)], 0),
        ((0, 2), [(3, 3)], 0),
        ((0, 1), [(4, 4)], 0),
    ]
    D_hyb = [10, 8, 4]
    gdh = sample_compatible_data(alg9, fams_hyb, D_hyb, rng)
    ag_glue(alg9, fams_hyb, gdh, D_hyb, frozenset({0}), stats)
    print(f"  H9^3 hybrid U={{0}}, U^c={{1,2}} (|T_0|=5, s_0=5): D={D_hyb}: extension OK [pole-order bound alone asks D_0 >= 16]")

    # Test 2c: Randomized stress test across E13, H4, H9 (m=2,3,4, duplicate subsets, points, lines, planes)
    n_stress = 0
    for C in (E13, H4, H9):
        for trial in range(10):
            m = rng.choice([2, 3, 4])
            alg = CurveProductAlgebra([C] * m, make_curve_rel(C))
            s = rng.randint(1, 3)
            fams = []
            for _ in range(s):
                k_sub = rng.randint(1, m)
                I = tuple(sorted(rng.sample(range(m), k_sub)))
                # Small set of 1 or 2 points (if 2, pick w_pole = sigma so always interpolable!)
                nw = rng.choice([1, 2])
                if nw == 1:
                    W = [tuple(rng.randrange(C.n) for _ in I)]
                    w_pole = 0
                else:
                    p1 = tuple(rng.randrange(C.n) for _ in I)
                    p2 = tuple(rng.randrange(C.n) for _ in I)
                    if p1 == p2:
                        W = [p1]; w_pole = 0
                    else:
                        W = [p1, p2]; w_pole = C.sigma
                fams.append((I, W, w_pole))
            # Compute coordinate-wise min(Thm 1, Thm 2) and pick U accordingly!
            D_bounds = []
            U_set = set()
            for j in range(m):
                T_j = {dict(zip(I, p))[j] for (I, W, _) in fams if j in I for p in W}
                d1 = (len(T_j) + 2 * C.g - 1) if T_j else 0
                hits = [w for (I, _, w) in fams if j in I]
                d2 = (sum(w + C.sigma for w in hits) - C.sigma) if hits else 0
                if d1 <= d2:
                    D_bounds.append(d1)
                    U_set.add(j)
                else:
                    D_bounds.append(d2)
            gd = sample_compatible_data(alg, fams, D_bounds, rng)
            ag_glue(alg, fams, gd, D_bounds, frozenset(U_set), stats)
            n_stress += 1
    SUMMARY["n_random"] = n_stress
    SUMMARY["calls"] = stats["calls"]
    SUMMARY["hyp_checks"] = stats.get("hyp_checks", 0)
    print(f"  Randomized stress test (E13, H4, H9; m=2,3,4; hybrid U): {n_stress} cases OK ({stats['calls']} recursive calls)")


# ---------------------------------------------------------------------------
# Theorem 3: Characteristic-free Sym_h and Alt_h hyperplane gluing
# ---------------------------------------------------------------------------

def sym_ind_basis(m, h):
    parts = []
    def gen(cur, maxv):
        if len(cur) == m:
            parts.append(tuple(cur))
            return
        for v in range(maxv, -1, -1):
            gen(cur + [v], v)
    gen([], h - 1)
    return [sorted(set(permutations(lam))) for lam in sorted(parts)]


def eval_msym(perms, pt, F):
    s = 0
    for pr in perms:
        t = 1
        for x, e in zip(pt, pr):
            t = F.mul(t, F.pow(x, e))
        s = F.add(s, t)
    return s


def test_theorem_3():
    print("\n[3] Theorem 5 (Sym_h and Alt_h glued along hyperplanes, every characteristic):")
    # Test Sym_h across GF(2), GF(3), GF(4), GF(11), including h < k, h = k, h > k!
    cases = [
        (PrimeField(2), "GF(2)", [(3, 1, 1), (3, 1, 2), (3, 2, 1), (3, 2, 2), (4, 2, 2)]),
        (PrimeField(3), "GF(3)", [(3, 2, 2), (3, 3, 2), (3, 3, 3), (4, 2, 2), (4, 3, 3)]),
        (GF4(), "GF(4)", [(3, 2, 2), (3, 3, 2), (3, 3, 3), (3, 3, 4)]),
        (PrimeField(11), "GF(11)", [(3, 2, 3), (3, 4, 2), (3, 4, 3), (3, 4, 4), (3, 4, 5)]),
    ]
    total = 0
    for F, fname, triples in cases:
        for (m, k, h) in triples:
            A = F.elems[:k]
            sbm = sym_ind_basis(m, h)
            sbm1 = sym_ind_basis(m - 1, h)
            # Build sorted evaluation grid Z_s on F^m (note for h <= F.q, polynomial compatibility matches pointwise)
            Z_s = [t for t in product(F.elems, repeat=m) if list(t) == sorted(t) and any(x in A for x in t)]
            rk = rank_F([[eval_msym(bm, pt, F) for pt in Z_s] for bm in sbm], F, len(Z_s))
            nb = len(sbm1)
            eqs = []
            for ai in range(k):
                for bi in range(ai + 1, k):
                    a, b = A[ai], A[bi]
                    for zs in product(F.elems, repeat=m - 2):
                        if list(zs) != sorted(zs):
                            continue
                        row = [0] * (k * nb)
                        for j, bm in enumerate(sbm1):
                            row[ai * nb + j] = eval_msym(bm, (b,) + zs, F)
                            row[bi * nb + j] = F.neg(eval_msym(bm, (a,) + zs, F))
                        eqs.append(row)
            dim_c = k * nb - rank_F(eqs, F, k * nb)
            assert rk == dim_c, f"Sym_h failed on {fname} m={m} k={k} h={h}: {rk} != {dim_c}"
            total += 1
    SUMMARY["n_sym_rank"] = total
    print(f"  Sym_h individual-degree hyperplane gluing (GF(2), GF(3), GF(4), GF(11)): {total} cases, restriction onto compatible data")

    # Exact multivariate polynomial helpers over F: dict {(e_0,...,e_{m-1}): coeff}
    def mp_add(p1, p2, F, sign=1):
        out = dict(p1)
        for k, v in p2.items():
            dv = v if sign == 1 else F.neg(v)
            nv = F.add(out.get(k, 0), dv)
            if nv:
                out[k] = nv
            elif k in out:
                del out[k]
        return out

    def mp_mul(p1, p2, F):
        out = {}
        for k1, c1 in p1.items():
            for k2, c2 in p2.items():
                nk = tuple(a + b for a, b in zip(k1, k2))
                nv = F.add(out.get(nk, 0), F.mul(c1, c2))
                if nv:
                    out[nk] = nv
                elif nk in out:
                    del out[nk]
        return out

    def mp_subst(p, fix_dict, F, m_tot):
        out = {}
        for k, c in p.items():
            val = c
            nk = list(k)
            for ci, x in fix_dict.items():
                val = F.mul(val, F.pow(x, k[ci]))
                nk[ci] = 0
                if val == 0:
                    break
            if val:
                nt = tuple(nk)
                nv = F.add(out.get(nt, 0), val)
                if nv:
                    out[nt] = nv
                elif nt in out:
                    del out[nt]
        return out

    def mp_swap(p, i, j):
        out = {}
        for k, c in p.items():
            nk = list(k)
            nk[i], nk[j] = nk[j], nk[i]
            out[tuple(nk)] = c
        return out

    def mp_neg(p, F):
        return {k: F.neg(v) for k, v in p.items()}

    def mp_diag_zero(p, i, j, F):
        """Substitute X_j := X_i and check polynomial vanishes identically."""
        out = {}
        for k, c in p.items():
            nk = list(k)
            nk[i] += nk[j]
            nk[j] = 0
            nt = tuple(nk)
            nv = F.add(out.get(nt, 0), c)
            if nv:
                out[nt] = nv
            elif nt in out:
                del out[nt]
        return len(out) == 0

    def mp_msym_poly(perms, F):
        return {pr: 1 for pr in perms}

    def mp_vandermonde(m, F, coords=None):
        if coords is None:
            coords = list(range(m))
        p = {(0,) * m: 1}
        for idx in range(len(coords)):
            for jdx in range(idx + 1, len(coords)):
                i, j = coords[idx], coords[jdx]
                ei = [0] * m; ei[i] = 1
                ej = [0] * m; ej[j] = 1
                lin = {tuple(ei): 1, tuple(ej): F.neg(1)}
                p = mp_mul(p, lin, F)
        return p

    def mp_div_lin_var_minus_const(p, var, a, F):
        """Exact polynomial division of p by (X_var - a) in F[X_0,...,X_{m-1}]; asserts remainder == 0."""
        # Group by degree in var
        max_d = max((k[var] for k in p), default=0)
        rem = dict(p)
        q = {}
        for d in range(max_d, 0, -1):
            slice_d = {k: c for k, c in rem.items() if k[var] == d}
            if not slice_d:
                continue
            for k, c in slice_d.items():
                qk = list(k); qk[var] = d - 1; qkt = tuple(qk)
                q[qkt] = F.add(q.get(qkt, 0), c)
                # subtract c * X^{qkt} * (X_var - a)
                rem[k] = F.sub(rem.get(k, 0), c)
                if rem[k] == 0:
                    del rem[k]
                rem[qkt] = F.add(rem.get(qkt, 0), F.mul(c, a))
                if rem[qkt] == 0:
                    del rem[qkt]
        assert not rem, f"Remainder nonzero dividing by (X_{var} - {a}): {rem}"
        return q

    def mp_div_var_diff(p, i, j, F):
        """Exact polynomial division of p by (X_i - X_j) in F[X_0,...,X_{m-1}]; asserts remainder == 0."""
        max_d = max((k[i] for k in p), default=0)
        rem = dict(p)
        q = {}
        for d in range(max_d, 0, -1):
            slice_d = {k: c for k, c in rem.items() if k[i] == d}
            if not slice_d:
                continue
            for k, c in slice_d.items():
                qk = list(k); qk[i] = d - 1; qkt = tuple(qk)
                q[qkt] = F.add(q.get(qkt, 0), c)
                # subtract c * X^{qkt} * (X_i - X_j)
                rem[k] = F.sub(rem.get(k, 0), c)
                if rem[k] == 0:
                    del rem[k]
                nk = list(qkt); nk[j] += 1; nkt = tuple(nk)
                rem[nkt] = F.add(rem.get(nkt, 0), c)
                if rem[nkt] == 0:
                    del rem[nkt]
        assert not rem, f"Remainder nonzero dividing by (X_{i} - X_{j}): {rem}"
        return q

    def mp_mobius_lift(g_map, A, m, h, F):
        """Gordon Boolean-sum projector for compatible polynomial g_map[a] in F[X_1,...,X_{m-1}]."""
        A0 = A[:min(len(A), h)]
        P = {}
        for a in A0:
            poly = {0: 1}
            for b in A0:
                if b == a:
                    continue
                inv = F.inv(F.sub(a, b))
                nxt = {}
                for e, c in poly.items():
                    nxt[e + 1] = F.add(nxt.get(e + 1, 0), F.mul(c, inv))
                    nxt[e] = F.add(nxt.get(e, 0), F.mul(c, F.mul(F.neg(b), inv)))
                poly = nxt
            P[a] = poly
        def embed_P(j, a):
            out = {}
            for e, c in P[a].items():
                if c:
                    k = [0] * m; k[j] = e
                    out[tuple(k)] = c
            return out
        f_out = {}
        for r in range(1, m + 1):
            sgn = 1 if (r % 2 == 1) else F.neg(1)
            for J in product([0, 1], repeat=m):
                if sum(J) != r:
                    continue
                J_idx = [i for i in range(m) if J[i]]
                Jc_idx = [i for i in range(m) if not J[i]]
                for aJ in product(A0, repeat=r):
                    # g_{aJ}(X_{Jc}): start from g_{aJ[0]}(X_1,...,X_{m-1}) and substitute X_1..X_{r-1} := aJ[1..r-1]
                    base = mp_subst(g_map[aJ[0]], {t: aJ[t] for t in range(1, r)}, F, m)
                    # Shift variables r..m-1 into positions Jc_idx
                    g_emb = {}
                    for k, c in base.items():
                        nk = [0] * m
                        for src_pos, dst_pos in zip(range(r, m), Jc_idx):
                            nk[dst_pos] = k[src_pos]
                        nt = tuple(nk)
                        g_emb[nt] = F.add(g_emb.get(nt, 0), c)
                    term = {k: F.mul(v, sgn) for k, v in g_emb.items() if F.mul(v, sgn)}
                    for ji, aj in zip(J_idx, aJ):
                        term = mp_mul(term, embed_P(ji, aj), F)
                    f_out = mp_add(f_out, term, F)
        return f_out

    def sym_poly_check(F, m, k, h, seed, explicit_g=None):
        rng = random.Random(seed)
        A = F.elems[:k]
        if explicit_g is not None:
            g_map = explicit_g
        else:
            sbm = sym_ind_basis(m, h)
            f_true = {}
            for bm in sbm:
                c = rng.choice(F.elems)
                if c:
                    f_true = mp_add(f_true, {pr: c for pr in bm}, F)
            g_map = {a: mp_subst(f_true, {0: a}, F, m) for a in A}
        # Check polynomial compatibility of inputs
        for a in A:
            for b in A:
                assert mp_subst(g_map[a], {1: b}, F, m) == mp_subst(g_map[b], {1: a}, F, m)
        f_out = mp_mobius_lift(g_map, A, m, h, F)
        # Verify exact polynomial symmetry, degree < h, and hyperplane matching
        for i in range(m - 1):
            assert mp_swap(f_out, i, i + 1) == f_out
        for mon in f_out:
            assert all(e < h for e in mon), f"Degree overflow: {mon} >= {h}"
        for i in range(m):
            for a in A:
                # Restrict X_i = a and reindex remaining coords into slots 1..m-1
                raw = mp_subst(f_out, {i: a}, F, m)
                reidx = {}
                rem = [j for j in range(m) if j != i]
                for mon, c in raw.items():
                    nk = [0] * m
                    for dst, src in zip(range(1, m), rem):
                        nk[dst] = mon[src]
                    reidx[tuple(nk)] = c
                assert reidx == g_map[a], f"Mismatch at i={i}, a={a}"

    sym_poly_check(PrimeField(2), 4, 2, 2, 1)
    sym_poly_check(PrimeField(3), 4, 3, 3, 2)
    sym_poly_check(GF4(), 3, 3, 2, 4)  # h < k in char 2!
    sym_poly_check(GF4(), 3, 3, 3, 5)
    sym_poly_check(PrimeField(5), 3, 4, 3, 3)  # h < k
    # Explicit m=2, h=2 non-constant witness: g_0(X_2)=X_2, g_1(X_2)=1 -> X_1 + X_2 - X_1 X_2
    sym_poly_check(PrimeField(5), 2, 2, 2, 6, explicit_g={0: {(0, 1): 1}, 1: {(0, 0): 1}})
    print("  Boolean-sum lift of Sym_h data as polynomials (GF(2), GF(3), GF(4), GF(5), incl. h<k and m=2,h=2) OK")

    # Polynomial Alt_h Vandermonde reduction in char 2 (GF(2), GF(4)), char 3 (GF(3), GF(9)), and GF(5)
    # including h > q (impossible to test pointwise!) and m=2!
    def alt_poly_check(F, m, k, h, seed):
        rng = random.Random(seed)
        A = F.elems[:k]
        sbq = sym_ind_basis(m, h - m + 1)
        q_true = {}
        for bm in sbq:
            c = rng.choice(F.elems)
            if c:
                q_true = mp_add(q_true, {pr: c for pr in bm}, F)
        if not q_true:
            q_true = {sbq[0][0]: 1}
        Delta = mp_vandermonde(m, F)
        f_true = mp_mul(Delta, q_true, F)
        g_map = {a: mp_subst(f_true, {0: a}, F, m) for a in A}
        # Independently divide each g_a by prod_{j>=1}(X_j - a) and Delta_{m-1}(X_{>=1}) to recover q_a
        # Note: (a - X_j) = -(X_j - a), so sign factor (-1)^{m-1}
        sgn_m = 1 if ((m - 1) % 2 == 0) else F.neg(1)
        q_map = {}
        for a in A:
            tmp = dict(g_map[a])
            for j in range(1, m):
                tmp = mp_div_lin_var_minus_const(tmp, j, a, F)
            for i in range(1, m):
                for j in range(i + 1, m):
                    tmp = mp_div_var_diff(tmp, i, j, F)
            q_map[a] = {mon: F.mul(c, sgn_m) for mon, c in tmp.items()}
            # Verify q_a is symmetric and degree < h - m + 1
            for mon in q_map[a]:
                assert all(e < h - m + 1 for e in mon)
            for j in range(1, m - 1):
                assert mp_swap(q_map[a], j, j + 1) == q_map[a]
        for a in A:
            for b in A:
                assert mp_subst(q_map[a], {1: b}, F, m) == mp_subst(q_map[b], {1: a}, F, m)
        q_out = mp_mobius_lift(q_map, A, m, h - m + 1, F)
        f_out = mp_mul(Delta, q_out, F)
        for mon in f_out:
            assert all(e < h for e in mon)
        for i in range(m - 1):
            assert mp_swap(f_out, i, i + 1) == mp_neg(f_out, F)
        for i in range(m):
            for j in range(i + 1, m):
                assert mp_diag_zero(f_out, i, j, F)
        for i in range(m):
            sgn_i = 1 if (i % 2 == 0) else F.neg(1)
            for a in A:
                raw = mp_subst(f_out, {i: a}, F, m)
                reidx = {}
                rem = [j for j in range(m) if j != i]
                for mon, c in raw.items():
                    nk = [0] * m
                    for dst, src in zip(range(1, m), rem):
                        nk[dst] = mon[src]
                    reidx[tuple(nk)] = c
                expected = {mon: F.mul(c, sgn_i) for mon, c in g_map[a].items()}
                assert reidx == expected, f"Alt_h mismatch at i={i}, a={a}"

    alt_poly_check(PrimeField(2), 3, 2, 3, 11)
    alt_poly_check(PrimeField(2), 3, 2, 4, 12)  # h=4 > q=2 in char 2!
    alt_poly_check(GF4(), 3, 3, 4, 13)
    alt_poly_check(PrimeField(3), 3, 3, 4, 14)  # h=4 > q=3 in char 3!
    alt_poly_check(GF9(), 3, 3, 4, 15)
    alt_poly_check(PrimeField(5), 2, 3, 3, 16)  # m=2!
    alt_poly_check(PrimeField(5), 3, 3, 4, 17)
    print("  Polynomial Alt_h Vandermonde lift (char 2: GF(2),GF(4); char 3: GF(3),GF(9); GF(5), m=2,3) OK")

    # Pointwise Alt_h rank check on GF(5), GF(7), GF(11) (where q >= h so Z is unisolvent for Alt_h)
    for F, fname in ((PrimeField(5), "GF(5)"), (PrimeField(7), "GF(7)"), (PrimeField(11), "GF(11)")):
        A = F.elems[:2]
        for h in (3, 4, 5):
            sb3 = sym_ind_basis(3, h - 2)
            Z = [t for t in product(F.elems, repeat=3) if t[0] < t[1] < t[2] and any(x in A for x in t)]
            def ev_alt(bm, pt):
                d = F.mul(F.sub(pt[0], pt[1]), F.mul(F.sub(pt[0], pt[2]), F.sub(pt[1], pt[2])))
                return F.mul(d, eval_msym(bm, pt, F))
            rk = rank_F([[ev_alt(bm, pt) for pt in Z] for bm in sb3], F, len(Z))
            sb2 = sym_ind_basis(2, h - 2)
            nb = len(sb2)
            eqs = []
            for z in F.elems:
                row = [0] * (2 * nb)
                for j, bm in enumerate(sb2):
                    row[j] = eval_msym(bm, (A[1], z), F)
                    row[nb + j] = F.neg(eval_msym(bm, (A[0], z), F))
                eqs.append(row)
            dc = 2 * nb - rank_F(eqs, F, 2 * nb)
            assert rk == dc, f"Alt_h failed on {fname} h={h}: {rk} != {dc}"
    print("  Alt_h pointwise rank check (GF(5), GF(7), GF(11), h=3,4,5) OK")

    # Total-degree failure witness: m=3, A={0,1}, g_0=0, g_1=y^2*z^2 fails in Sym_{tot<=4}, passes at D=5!
    F11 = PrimeField(11)
    # Exact polynomial check of f(x,y,z) = xyz(xy+xz+yz-x-y-z+1) over GF(2) and GF(11)
    for Fw in (PrimeField(2), F11):
        p_xyz = {(1, 1, 1): 1}
        p_q = {
            (1, 1, 0): 1, (1, 0, 1): 1, (0, 1, 1): 1,
            (1, 0, 0): Fw.neg(1), (0, 1, 0): Fw.neg(1), (0, 0, 1): Fw.neg(1),
            (0, 0, 0): 1,
        }
        fw = mp_mul(p_xyz, p_q, Fw)
        assert max(sum(mon) for mon in fw) == 5
        assert max(max(mon) for mon in fw) == 2  # lies in Sym_{h=3}
        assert mp_swap(fw, 0, 1) == fw and mp_swap(fw, 1, 2) == fw
        assert mp_subst(fw, {0: 0}, Fw, 3) == {}
        assert mp_subst(fw, {0: 1}, Fw, 3) == {(0, 2, 2): 1}

    def sym_tot_basis(m, D):
        parts = set()
        def gen(rem, last, cur):
            parts.add(tuple(cur + [0] * (m - len(cur))))
            if len(cur) == m:
                return
            for v in range(min(rem, last), 0, -1):
                gen(rem - v, v, cur + [v])
        gen(D, D, [])
        return [sorted(set(permutations(lam))) for lam in sorted(parts)]
    Z_11 = [(x1, x2, x3) for x1 in range(11) for x2 in range(x1, 11) for x3 in range(x2, 11) if x1 in (0, 1) or x2 in (0, 1) or x3 in (0, 1)]
    b_t4 = sym_tot_basis(3, 4)
    A_t4 = [[eval_msym(bm, pt, F11) for bm in b_t4] for pt in Z_11]
    # Note pt is sorted (x1<=x2<=x3): if 0 appears target is 0; else 1 appears as x1 and target is x2^2 * x3^2
    rhs = [0 if 0 in (x1, x2, x3) else (x2 * x2 * x3 * x3) % 11 for (x1, x2, x3) in Z_11]
    assert solve_F(A_t4, rhs, F11) is None
    b_t5 = sym_tot_basis(3, 5)
    A_t5 = [[eval_msym(bm, pt, F11) for bm in b_t5] for pt in Z_11]
    assert solve_F(A_t5, rhs, F11) is not None
    print("  Total-degree Sym failure witness (m=3, A={0,1}, g_0=0, g_1=y^2 z^2): D=4 FAIL, D=5 OK (exact poly in GF(2), GF(11))")



def run_mutants(E13, H4, H9):
    # Mutant 1: Claim deg(D_i) = |T_i| + 2g_i - 2 suffices on H9 (k=1, |T|=3, D=7)
    T = [i for i, (x, y) in enumerate(H9.pts) if x == 0]
    b = H9.basis(7)
    rk = rank_F([[H9.eval_mono(m, ti) for ti in T] for m in b], H9.F, 3)
    try:
        assert rk == 3
        print("ERROR: Mutant 1 survived!"); sys.exit(1)
    except AssertionError:
        print(f"Mutant 1 (false H9 D=|T|+2g-2=7 full rank: got {rk}/3) KILLED.")

    # Mutant 2: Claim sigma(H9) = 3 separates all affine points on H9
    b3 = H9.basis(3)
    ok_sep = all(
        [H9.eval_mono(m, i) for m in b3] != [H9.eval_mono(m, j) for m in b3]
        for i in range(H9.n) for j in range(i + 1, H9.n)
    )
    try:
        assert ok_sep
        print("ERROR: Mutant 2 survived!"); sys.exit(1)
    except AssertionError:
        print("Mutant 2 (false sigma(H9)=3) KILLED.")

    # Mutant 3: Claim total-degree D=4 suffices for Sym hyperplane gluing on A={0,1}
    F11 = PrimeField(11)
    def sym_tot_basis(m, D):
        parts = set()
        def gen(rem, last, cur):
            parts.add(tuple(cur + [0] * (m - len(cur))))
            if len(cur) == m:
                return
            for v in range(min(rem, last), 0, -1):
                gen(rem - v, v, cur + [v])
        gen(D, D, [])
        return [sorted(set(permutations(lam))) for lam in sorted(parts)]
    Z_11 = [(x1, x2, x3) for x1 in range(11) for x2 in range(x1, 11) for x3 in range(x2, 11) if x1 in (0, 1) or x2 in (0, 1) or x3 in (0, 1)]
    b_t4 = sym_tot_basis(3, 4)
    A_t4 = [[eval_msym(bm, pt, F11) for bm in b_t4] for pt in Z_11]
    rhs = [0 if 0 in t else (t[1] * t[1] * t[2] * t[2]) % 11 for t in Z_11]
    try:
        assert solve_F(A_t4, rhs, F11) is not None
        print("ERROR: Mutant 3 survived!"); sys.exit(1)
    except AssertionError:
        print("Mutant 3 (false Sym total-degree D=4 on A={0,1}, g_0=0, g_1=y^2 z^2) KILLED.")

    # Mutant 4: Claim Sym_h for m=2 forces g_0 == g_1 (false for h=2: g_0(X)=X, g_1(X)=1)
    g0_m2 = {1: 1}  # X
    g1_m2 = {0: 1}  # 1
    eval_u = lambda p, x: sum(c * pow(x, e, 5) for e, c in p.items()) % 5
    assert eval_u(g0_m2, 1) == eval_u(g1_m2, 0)  # genuinely compatible!
    try:
        assert g0_m2 == g1_m2
        print("ERROR: Mutant 4 survived!"); sys.exit(1)
    except AssertionError:
        print("Mutant 4 (false Sym_2(2) g_0 == g_1 claim; g_0(X)=X, g_1(X)=1 satisfy g_0(1)=g_1(0)=1) KILLED.")

    # Exit nonzero on intentionally false assertion (Mutant 1)
    assert rk == 3, "MUTATE: intentionally false H9 D=7 claim failed"


def main() -> int:
    require_assertions()
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    parser.add_argument("--base", action="store_true")
    args = parser.parse_args()

    E13, H4, H9 = make_curves()
    if args.mutate:
        run_mutants(E13, H4, H9)
        return 0
    if args.base:
        test_theorem_1(E13, H4, H9)
        print("BASE CASE PASSED.")
        return 0

    test_theorem_1(E13, H4, H9)
    test_theorem_2(E13, H4, H9)
    test_theorem_3()
    print("SUMMARY " + json.dumps(SUMMARY, sort_keys=True))
    print("all assertions held: Theorem 1, Corollary 2, Theorem 3, Lemma 7 (recursive lift), Theorem 4 and Theorem 5 on every tested case")
    return 0


if __name__ == "__main__":
    sys.exit(main())
