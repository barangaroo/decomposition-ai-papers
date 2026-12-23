#!/usr/bin/env python3
"""Exact finite checks for the paper on Hermite and finite-ring cylinder gluing.

usage: python3 check.py        (do not pass -O; standard library only)

1. Theorem 1(1) / Lemma 7 over fields: the recursive construction (Lemma 7, Theorem 1(1)) is run on
   every vector of a basis of the space of jet-compatible data (computed by linear algebra, no planted
   polynomial), for fields with 2, 3, 4, 5 elements and m = 1, 2, 3, at h_i = max{1, sum r_alpha w_alpha};
   then on planted data for m = 3, 4. Conclusions (1)-(3) of Lemma 7 are asserted at every call.
2. Theorem 1(2): dim(B_h cap F^Z_jet) is computed from parity checks (Hasse evaluations of monomials),
   L is spanned by the codewords on free-direction fibres of the cylinders; asserts L inside B_h and equal dimensions.
3. Per-point (non-uniform) multiplicities, over GF(5) and Z/8Z.
4. Theorem 2: failure of the dual equality at h_i = K - 1 (including a case with K = r_i|S_i|) and
   equality at h_i = K.
5. Theorem 3: the construction over Z/4Z, Z/8Z, Z/9Z and GR(4,2) = (Z/4Z)[t]/(t^2+t+1) (planted data);
   dual equality over Z/9Z (r = 1) and GR(4,2) (r = 2) by a cardinality count with Howell forms.
6. Theorem 4: the Smith-basis construction over Z/4Z, Z/8Z, Z/9Z, m = 2, 3, with random perturbations of
   the lifts, and a violating datum shown infeasible by an independent Howell-form membership test.
7. Theorem 5: no polynomial with deg_i < h (h = 2, 3, 4) extends the datum, and no polynomial function
   agrees with it pointwise on the four lines over Z/4Z.

What it does not check: the proofs for all fields, rings and m. The last line is printed only after every
assertion holds.
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import itertools
import json
import random
import sys
from typing import Dict, List, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# Ring / Field abstractions: GF(p^m), Z/p^k Z, and GR(p^k, 2)
# ---------------------------------------------------------------------------

class CommRing:
    def add(self, a, b): raise NotImplementedError
    def neg(self, a): raise NotImplementedError
    def sub(self, a, b): raise NotImplementedError
    def mul(self, a, b): raise NotImplementedError
    def is_unit(self, a) -> bool: raise NotImplementedError
    def inv(self, a): raise NotImplementedError
    def zero(self): return 0
    def one(self): return 1
    def from_int(self, n: int): raise NotImplementedError
    def pow(self, a, e: int):
        res = self.one()
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res


class Field(CommRing):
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

    def from_int(self, n: int) -> int:
        return (n % self.p) if self.m == 1 else (n % 2)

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

    def is_unit(self, a: int) -> bool:
        return a != 0

    def inv(self, a: int) -> int:
        assert a != 0
        return self._inv[a]


class ZModPK(CommRing):
    def __init__(self, p: int, k: int) -> None:
        self.p = p
        self.k = k
        self.mod = p ** k
        self.elems = list(range(self.mod))

    def from_int(self, n: int) -> int:
        return n % self.mod

    def add(self, a: int, b: int) -> int:
        return (a + b) % self.mod

    def neg(self, a: int) -> int:
        return (-a) % self.mod

    def sub(self, a: int, b: int) -> int:
        return (a - b) % self.mod

    def mul(self, a: int, b: int) -> int:
        return (a * b) % self.mod

    def is_unit(self, a: int) -> bool:
        return (a % self.p) != 0

    def inv(self, a: int) -> int:
        assert self.is_unit(a), f"{a} not a unit mod {self.mod}"
        return pow(a, -1, self.mod)

    def val_p(self, a: int) -> int:
        a %= self.mod
        if a == 0:
            return self.k
        v = 0
        while a % self.p == 0:
            a //= self.p
            v += 1
        return v

    def unit_part(self, a: int) -> int:
        a %= self.mod
        assert a != 0
        while a % self.p == 0:
            a //= self.p
        return a

    def residue(self, a: int) -> int:
        return a % self.p


class GaloisRing4_2(CommRing):
    """GR(4, 2) = (Z/4Z)[t] / (t^2 + t + 1). Elements represented as (c0, c1) with c0, c1 in Z/4Z."""

    def __init__(self) -> None:
        self.p = 2
        self.k = 2
        self.d = 2
        self.mod = 4
        self.elems = [(c0, c1) for c0 in range(4) for c1 in range(4)]

    def zero(self):
        return (0, 0)

    def one(self):
        return (1, 0)

    def from_int(self, n: int):
        return (n % 4, 0)

    def add(self, a, b):
        return ((a[0] + b[0]) % 4, (a[1] + b[1]) % 4)

    def neg(self, a):
        return ((-a[0]) % 4, (-a[1]) % 4)

    def sub(self, a, b):
        return ((a[0] - b[0]) % 4, (a[1] - b[1]) % 4)

    def mul(self, a, b):
        # t^2 = -t - 1 = 3t + 3 (mod 4)
        c0 = a[0] * b[0]
        c1 = a[0] * b[1] + a[1] * b[0]
        c2 = a[1] * b[1]
        return ((c0 - c2) % 4, (c1 - c2) % 4)

    def is_unit(self, a) -> bool:
        return (a[0] % 2 != 0) or (a[1] % 2 != 0)

    def inv(self, a):
        assert self.is_unit(a), f"{a} not a unit in GR(4,2)"
        # Finite ring of size 16: direct lookup / multiplication
        for x in self.elems:
            if self.mul(a, x) == (1, 0):
                return x
        raise AssertionError("unreachable")

    def val_p(self, a) -> int:
        if a == (0, 0):
            return 2
        if (a[0] % 2 == 0) and (a[1] % 2 == 0):
            return 1
        return 0

    def unit_part(self, a):
        assert a != (0, 0)
        if self.val_p(a) == 1:
            return (a[0] // 2, a[1] // 2)  # mod 4 lift (defined mod 2)
        return a

    def residue(self, a):
        return (a[0] % 2, a[1] % 2)


# ---------------------------------------------------------------------------
# Multivariate polynomials over any CommRing
# ---------------------------------------------------------------------------

Poly = Dict[Tuple[int, ...], object]


def p_const(R: CommRing, c, m: int) -> Poly:
    return {} if c == R.zero() else {(0,) * m: c}


def p_var(R: CommRing, i: int, m: int) -> Poly:
    e = [0] * m
    e[i] = 1
    return {tuple(e): R.one()}


def p_add(R: CommRing, a: Poly, b: Poly) -> Poly:
    out = dict(a)
    z = R.zero()
    for k, v in b.items():
        nv = R.add(out.get(k, z), v)
        if nv == z:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def p_sub(R: CommRing, a: Poly, b: Poly) -> Poly:
    out = dict(a)
    z = R.zero()
    for k, v in b.items():
        nv = R.sub(out.get(k, z), v)
        if nv == z:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def p_scale(R: CommRing, a: Poly, c) -> Poly:
    z = R.zero()
    if c == z:
        return {}
    out = {}
    for k, v in a.items():
        nv = R.mul(v, c)
        if nv != z:
            out[k] = nv
    return out


def p_mul(R: CommRing, a: Poly, b: Poly) -> Poly:
    if not a or not b:
        return {}
    out: Poly = {}
    z = R.zero()
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple(x + y for x, y in zip(ka, kb))
            nv = R.add(out.get(k, z), R.mul(va, vb))
            if nv == z:
                out.pop(k, None)
            else:
                out[k] = nv
    return out


def p_pow(R: CommRing, a: Poly, e: int, m: int) -> Poly:
    res = p_const(R, R.one(), m)
    base = a
    while e > 0:
        if e & 1:
            res = p_mul(R, res, base)
        base = p_mul(R, base, base)
        e >>= 1
    return res


def p_deg(p: Poly, var: int) -> int:
    return -1 if not p else max(k[var] for k in p)


def p_lin(R: CommRing, var: int, c, m: int) -> Poly:
    return p_sub(R, p_var(R, var, m), p_const(R, c, m))


def _binom_int(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    res = 1
    for i in range(k):
        res = res * (n - i) // (i + 1)
    return res


def p_shift_expand(
    R: CommRing, p: Poly, I: Sequence[int], pt: Dict[int, object], m: int, max_ord: Optional[int] = None
) -> Dict[Tuple[int, ...], Poly]:
    """Expand p in Y_i = X_i - pt[i] for i in I using integer binomial coefficients (Hasse derivatives)."""
    z = R.zero()
    out: Dict[Tuple[int, ...], Poly] = {}
    for k, coef in p.items():
        cur: Dict[Tuple[int, ...], object] = {(): coef}
        for i in I:
            ai = pt[i]
            deg = k[i]
            nxt: Dict[Tuple[int, ...], object] = {}
            for e_pref, cv in cur.items():
                rem = (max_ord - 1 - sum(e_pref)) if max_ord is not None else deg
                for ei in range(min(deg, rem) + 1):
                    bc = R.from_int(_binom_int(deg, ei))
                    if bc == z:
                        continue
                    val = R.mul(R.mul(cv, bc), R.pow(ai, deg - ei))
                    if val == z:
                        continue
                    ne = e_pref + (ei,)
                    nv = R.add(nxt.get(ne, z), val)
                    if nv == z:
                        nxt.pop(ne, None)
                    else:
                        nxt[ne] = nv
            cur = nxt
            if not cur:
                break
        rk = list(k)
        for i in I:
            rk[i] = 0
        rk_t = tuple(rk)
        for eI, cv in cur.items():
            d = out.setdefault(eI, {})
            nv = R.add(d.get(rk_t, z), cv)
            if nv == z:
                d.pop(rk_t, None)
            else:
                d[rk_t] = nv
    return {e: d for e, d in out.items() if d}


def p_from_jet(R: CommRing, jet: Dict[Tuple[int, ...], Poly], I: Sequence[int], pt: Dict[int, object], m: int) -> Poly:
    out: Poly = {}
    for eI, poly_c in jet.items():
        mon = p_const(R, R.one(), m)
        for i, ei in zip(I, eI):
            if ei:
                mon = p_mul(R, mon, p_pow(R, p_lin(R, i, pt[i], m), ei, m))
        out = p_add(R, out, p_mul(R, mon, poly_c))
    return out


def p_mod_jet(R: CommRing, p: Poly, I: Sequence[int], pt: Dict[int, object], r: int, m: int) -> Poly:
    if r <= 0:
        return {}
    return p_from_jet(R, p_shift_expand(R, p, I, pt, m, max_ord=r), I, pt, m)


def p_in_jet_ideal(R: CommRing, p: Poly, I: Sequence[int], pt: Dict[int, object], r: int, m: int) -> bool:
    return r <= 0 or len(p_shift_expand(R, p, I, pt, m, max_ord=r)) == 0


def p_inv_mod_jet(R: CommRing, u: Poly, I: Sequence[int], pt: Dict[int, object], r: int, m: int) -> Poly:
    """Inverse of u in R[X_I] / m_{I, pt}^r assuming u(pt) is a unit in R."""
    jet0 = p_shift_expand(R, u, I, pt, m, max_ord=1)
    c0 = jet0[(0,) * len(I)][(0,) * m]
    inv_c0 = R.inv(c0)
    v = p_sub(R, p_const(R, R.one(), m), p_scale(R, u, inv_c0))
    acc = p_const(R, R.one(), m)
    vp = p_const(R, R.one(), m)
    for _ in range(1, r):
        vp = p_mod_jet(R, p_mul(R, vp, v), I, pt, r, m)
        if not vp:
            break
        acc = p_add(R, acc, vp)
    return p_scale(R, acc, inv_c0)


# ---------------------------------------------------------------------------
# Linear algebra helpers (fields + local rings)
# ---------------------------------------------------------------------------

def field_rank(F: Field, rows: List[List[int]], ncols: int) -> int:
    A = [r[:] for r in rows]
    rk = 0
    for c in range(ncols):
        piv = next((i for i in range(rk, len(A)) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        ip = F.inv(A[rk][c])
        A[rk] = [F.mul(x, ip) for x in A[rk]]
        for i in range(rk + 1, len(A)):
            if A[i][c] != 0:
                fac = A[i][c]
                A[i] = [F.sub(A[i][j], F.mul(fac, A[rk][j])) for j in range(ncols)]
        rk += 1
    return rk


def field_nullspace(F: Field, rows: List[List[int]], ncols: int) -> List[List[int]]:
    A = [r[:] for r in rows]
    nr = len(A)
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, nr) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        ip = F.inv(A[r][c])
        A[r] = [F.mul(x, ip) for x in A[r]]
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


def local_solve_deltas(
    R: CommRing, m: int, I: Tuple[int, ...], bases: List[Tuple[object, ...]]
) -> Tuple[int, Dict[Tuple[object, ...], Poly]]:
    """Find minimal w >= 1 with delta interpolants over local ring R (pivot must be a unit)."""
    if not bases:
        return 0, {}
    if len(I) == 1:
        i0 = I[0]
        out: Dict[Tuple[object, ...], Poly] = {}
        for p0 in bases:
            poly = p_const(R, R.one(), m)
            denom = R.one()
            for q in bases:
                if q != p0:
                    poly = p_mul(R, poly, p_lin(R, i0, q[0], m))
                    denom = R.mul(denom, R.sub(p0[0], q[0]))
            out[p0] = p_scale(R, poly, R.inv(denom))
        return len(bases), out
    max_w = max(len({p[i] for p in bases}) for i in range(len(I)))
    for w in range(1, max_w + 1):
        exps = list(itertools.product(range(w), repeat=len(I)))
        ncols = len(exps)
        M = []
        for p in bases:
            row = []
            for e in exps:
                v = R.one()
                for coord, deg in zip(p, e):
                    if deg:
                        v = R.mul(v, R.pow(coord, deg))
                row.append(v)
            M.append(row)
        # Try Gauss-Jordan using unit pivots (exact test for full row rank over residue field!)
        A = [r[:] for r in M]
        rk = 0
        piv_cols = []
        for c in range(ncols):
            piv = next((i for i in range(rk, len(bases)) if R.is_unit(A[i][c])), None)
            if piv is None:
                continue
            A[rk], A[piv] = A[piv], A[rk]
            ip = R.inv(A[rk][c])
            A[rk] = [R.mul(x, ip) for x in A[rk]]
            for i in range(len(bases)):
                if i != rk and A[i][c] != R.zero():
                    fac = A[i][c]
                    A[i] = [R.sub(A[i][j], R.mul(fac, A[rk][j])) for j in range(ncols)]
            piv_cols.append(c)
            rk += 1
        if rk == len(bases):
            # Solve M * sol = e_{idx_p} for each p0
            out = {}
            for idx_p, p0 in enumerate(bases):
                aug = [M[i][:] + [R.one() if i == idx_p else R.zero()] for i in range(len(bases))]
                r2 = 0
                pcs = []
                for c in range(ncols):
                    piv = next((i for i in range(r2, len(bases)) if R.is_unit(aug[i][c])), None)
                    if piv is None:
                        continue
                    aug[r2], aug[piv] = aug[piv], aug[r2]
                    ip = R.inv(aug[r2][c])
                    aug[r2] = [R.mul(x, ip) for x in aug[r2]]
                    for i in range(len(bases)):
                        if i != r2 and aug[i][c] != R.zero():
                            fac = aug[i][c]
                            aug[i] = [R.sub(aug[i][j], R.mul(fac, aug[r2][j])) for j in range(ncols + 1)]
                    pcs.append(c)
                    r2 += 1
                assert r2 == len(bases)
                sol = [R.zero()] * ncols
                for ri, pc in enumerate(pcs):
                    sol[pc] = aug[ri][ncols]
                poly: Poly = {}
                for e, coef in zip(exps, sol):
                    if coef != R.zero():
                        fe = [0] * m
                        for ax, deg in zip(I, e):
                            fe[ax] = deg
                        poly[tuple(fe)] = coef
                out[p0] = poly
            return w, out
    raise AssertionError("failed to find residue-separable interpolation bound")


# ---------------------------------------------------------------------------
# Theorem 1(1) and Theorem 3: All-m Hermite LiftAll over ANY commutative local ring R
# ---------------------------------------------------------------------------

# Entry: (I_tuple, W_list, rho_dict, w_bound, L_dict)
# rho_dict maps p in W_list -> positive integer multiplicity >= 1.
HermiteEntry = Tuple[
    Tuple[int, ...],
    List[Tuple[object, ...]],
    Dict[Tuple[object, ...], int],
    int,
    Dict[Tuple[object, ...], Poly],
]

HERMITE_CALLS = 0


def _restrict_entry_for_e(
    R_entry: HermiteEntry, K: Tuple[int, ...], a_map: Dict[int, object], e_dict: Dict[int, int]
) -> Optional[HermiteEntry]:
    Ia, Wa, rho_a, wa, La = R_entry
    Kset = set(K)
    Ai = [i for i in Ia if i in Kset]
    eh = sum(e_dict.get(i, 0) for i in Ai)
    if eh == 0:
        return R_entry
    new_W = []
    new_rho = {}
    for q in Wa:
        qmap = dict(zip(Ia, q))
        if all(qmap[i] == a_map[i] for i in Ai):
            nr = rho_a[q] - eh
        else:
            nr = rho_a[q]
        if nr > 0:
            new_W.append(q)
            new_rho[q] = nr
    if not new_W:
        return None
    return (Ia, new_W, new_rho, wa, La)


def _entry_rmax(entry: HermiteEntry) -> int:
    return max(entry[2].values())


def lift_zero_jet(
    R: CommRing,
    m: int,
    fam: List[HermiteEntry],
    K: Tuple[int, ...],
    a_map: Dict[int, object],
    r_ann: int,
    h0_poly: Poly,
    D_map: Dict[int, int],
    drop_sel_power: bool = False,
) -> Poly:
    """Lift h0_poly in R[X_{K^c}] with annihilation order r_ann on m_{K, a}."""
    global HERMITE_CALLS
    HERMITE_CALLS += 1
    if r_ann <= 0 or not h0_poly:
        return {}
    Kset = set(K)
    hit = [idx for idx, (Ia, _, _, _, _) in enumerate(fam) if any(i in Kset for i in Ia)]
    if not hit:
        for j in range(m):
            if j not in Kset:
                assert p_deg(h0_poly, j) < D_map[j]
        return h0_poly

    idx0 = hit[-1]
    I0, W0, rho0, w0, L0 = fam[idx0]
    r0_max = max(rho0.values())
    fam_prime = fam[:idx0] + fam[idx0 + 1 :]
    A = [i for i in I0 if i in Kset]
    C = [i for i in I0 if i not in Kset]

    if not C:
        a_I0 = tuple(a_map[i] for i in I0)
        if a_I0 in rho0:
            assert not h0_poly, f"incompatible h0 at {I0}={a_I0}"
            return {}
        fam_sub = fam_prime
    else:
        W_star = []
        rho_star = {}
        L_star = {}
        seen = set()
        for p in W0:
            pmap = dict(zip(I0, p))
            if all(pmap[i] == a_map[i] for i in A):
                q = tuple(pmap[i] for i in C)
                if q not in seen:
                    seen.add(q)
                    W_star.append(q)
                    rho_star[q] = rho0[p]
                    L_star[q] = p_shift_expand(R, L0[p], A, a_map, m, max_ord=1)[(0,) * len(A)]
        fam_sub = fam_prime + [(tuple(C), W_star, rho_star, w0, L_star)] if W_star else fam_prime

    F1 = lift_zero_jet(R, m, fam_sub, K, a_map, r_ann, h0_poly, D_map, drop_sel_power=drop_sel_power)
    res = F1
    sel_exp = 1 if drop_sel_power else r_ann
    for p in W0:
        pmap = dict(zip(I0, p))
        diffs = [i for i in A if R.is_unit(R.sub(pmap[i], a_map[i]))]
        if all(pmap[i] == a_map[i] for i in A):
            continue
        assert diffs, "residue injectivity violated: p_A != a_A but no unit difference"

        jp = diffs[0]
        r_p = rho0[p]
        sel = p_pow(R, p_lin(R, jp, a_map[jp], m), sel_exp, m)
        Lp_pow = p_pow(R, L0[p], r0_max, m)
        unit = p_mul(R, sel, Lp_pow)
        inv_unit = p_inv_mod_jet(R, unit, I0, pmap, r_p, m)
        hp_jet = p_mod_jet(R, p_mul(R, inv_unit, F1), I0, pmap, r_p, m)
        Dp: Dict[int, int] = {}
        for j in range(m):
            if j not in I0:
                if j not in Kset:
                    Dp[j] = D_map[j]
                else:
                    Dp[j] = sum(_entry_rmax(e) * e[3] for e in fam_prime if j in e[0]) + r_ann
        Hp = lift_hermite_jet(R, m, fam_prime, I0, pmap, r_p, hp_jet, Dp, drop_sel_power=drop_sel_power)
        res = p_sub(R, res, p_mul(R, unit, Hp))

    assert p_in_jet_ideal(R, p_sub(R, res, h0_poly), K, a_map, r_ann, m)
    for (Ia, Wa, rhoa, _, _) in fam:
        for q in Wa:
            assert p_in_jet_ideal(R, res, Ia, dict(zip(Ia, q)), rhoa[q], m)
    for j in range(m):
        if j not in Kset:
            assert p_deg(res, j) < D_map[j], f"j={j} deg={p_deg(res, j)} >= {D_map[j]}"
        else:
            b = sum(_entry_rmax(e) * e[3] for e in fam if j in e[0]) + (r_ann - 1)
            assert p_deg(res, j) <= b, f"j={j} deg={p_deg(res, j)} > {b}"
    return res


def lift_hermite_jet(
    R: CommRing,
    m: int,
    fam: List[HermiteEntry],
    K: Tuple[int, ...],
    a_map: Dict[int, object],
    r_K: int,
    h_jet: Poly,
    D_map: Dict[int, int],
    drop_sel_power: bool = False,
) -> Poly:
    cur = p_mod_jet(R, h_jet, K, a_map, r_K, m)
    F_out: Poly = {}
    for ord_e in range(r_K):
        exp_map = p_shift_expand(R, cur, K, a_map, m, max_ord=ord_e + 1)
        for eK, h_e in exp_map.items():
            if sum(eK) != ord_e:
                continue
            e_dict = dict(zip(K, eK))
            fam_e = []
            for entry in fam:
                re = _restrict_entry_for_e(entry, K, a_map, e_dict)
                if re is not None:
                    fam_e.append(re)
            G_e = lift_zero_jet(R, m, fam_e, K, a_map, r_K - ord_e, h_e, D_map, drop_sel_power=drop_sel_power)
            mon = p_const(R, R.one(), m)
            for i, ei in zip(K, eK):
                if ei:
                    mon = p_mul(R, mon, p_pow(R, p_lin(R, i, a_map[i], m), ei, m))
            term = p_mul(R, mon, G_e)
            F_out = p_add(R, F_out, term)
            cur = p_mod_jet(R, p_sub(R, cur, term), K, a_map, r_K, m)
    assert p_in_jet_ideal(R, p_sub(R, F_out, h_jet), K, a_map, r_K, m)
    for (Ia, Wa, rhoa, _, _) in fam:
        for q in Wa:
            assert p_in_jet_ideal(R, F_out, Ia, dict(zip(Ia, q)), rhoa[q], m)
    Kset = set(K)
    for j in range(m):
        if j not in Kset:
            assert p_deg(F_out, j) < D_map[j]
        else:
            b = sum(_entry_rmax(e) * e[3] for e in fam if j in e[0]) + (r_K - 1)
            assert p_deg(F_out, j) <= b
    return F_out


def extend_hermite(
    R: CommRing,
    m: int,
    fams: List[Tuple[Tuple[int, ...], List[Tuple[object, ...]], object]],
    h_bounds: Sequence[int],
    data_jets: Dict[Tuple[int, Tuple[object, ...]], Poly],
    drop_sel_power: bool = False,
    use_rp_for_lpow: bool = False,
) -> Poly:
    R_full: List[Tuple[int, HermiteEntry]] = []
    for fid, (I, W, r_or_rho) in enumerate(fams):
        if not W:
            continue
        w, L = local_solve_deltas(R, m, I, W)
        rho = dict(r_or_rho) if isinstance(r_or_rho, dict) else {p: int(r_or_rho) for p in W}
        R_full.append((fid, (I, W, rho, w, L)))
    for i in range(m):
        need = max(1, sum(_entry_rmax(e) * e[3] for (_, e) in R_full if i in e[0]))
        assert h_bounds[i] >= need, f"h[{i}]={h_bounds[i]} < {need}"
    g: Poly = {}
    R_done: List[HermiteEntry] = []
    for fid, entry in R_full:
        I, W, rho, w, L = entry
        r_max = max(rho.values())
        gI: Poly = {}
        for p in W:
            pmap = dict(zip(I, p))
            orig = data_jets[(fid, p)]
            resid = p_mod_jet(R, p_sub(R, orig, g), I, pmap, rho[p], m)
            l_exp = rho[p] if use_rp_for_lpow else r_max
            Lp_pow = p_pow(R, L[p], l_exp, m)
            inv_Lp = p_inv_mod_jet(R, Lp_pow, I, pmap, rho[p], m)
            h_jet = p_mod_jet(R, p_mul(R, inv_Lp, resid), I, pmap, rho[p], m)
            Dmap = {j: h_bounds[j] for j in range(m) if j not in I}
            Fp = lift_hermite_jet(R, m, R_done, I, pmap, rho[p], h_jet, Dmap, drop_sel_power=drop_sel_power)
            gI = p_add(R, gI, p_mul(R, Lp_pow, Fp))
        g = p_add(R, g, gI)
        R_done.append(entry)
    for j in range(m):
        assert p_deg(g, j) < h_bounds[j]
    for fid, (I, W, rho, _, _) in R_full:
        for p in W:
            assert p_in_jet_ideal(R, p_sub(R, g, data_jets[(fid, p)]), I, dict(zip(I, p)), rho[p], m)
    return g


# ---------------------------------------------------------------------------
# Unplanted compatible jet nullspace builder (Theorem 1(1))
# ---------------------------------------------------------------------------

def build_compatible_jet_nullspace(
    F: Field,
    m: int,
    fams: List[Tuple[Tuple[int, ...], List[Tuple[int, ...]], int]],
    h_bounds: Sequence[int],
) -> List[Dict[Tuple[int, Tuple[int, ...]], Poly]]:
    """Build full F-basis of all jet-compatible data (no planted polynomial!)."""
    vars_idx: Dict[Tuple[int, Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]], int] = {}
    nvars = 0
    for fid, (I, W, r) in enumerate(fams):
        eI_list = [e for e in itertools.product(range(r), repeat=len(I)) if sum(e) < r]
        free = [j for j in range(m) if j not in I]
        exps_free = list(itertools.product(*(range(h_bounds[j]) for j in free)))
        for p in W:
            for eI in eI_list:
                for ef in exps_free:
                    vars_idx[(fid, p, eI, ef)] = nvars
                    nvars += 1
    if nvars == 0:
        return []
    eqs: List[List[int]] = []
    for a in range(len(fams)):
        Ia, Wa, ra = fams[a]
        free_a = [j for j in range(m) if j not in Ia]
        eIa_list = [e for e in itertools.product(range(ra), repeat=len(Ia)) if sum(e) < ra]
        ef_a_list = list(itertools.product(*(range(h_bounds[j]) for j in free_a)))
        for b in range(a + 1, len(fams)):
            Ib, Wb, rb = fams[b]
            free_b = [j for j in range(m) if j not in Ib]
            eIb_list = [e for e in itertools.product(range(rb), repeat=len(Ib)) if sum(e) < rb]
            ef_b_list = list(itertools.product(*(range(h_bounds[j]) for j in free_b)))
            common_fix = [j for j in Ia if j in Ib]
            union_fix = sorted(set(Ia) | set(Ib))
            common_free = [j for j in range(m) if j not in union_fix]
            B_only = [j for j in Ib if j not in Ia]
            A_only = [j for j in Ia if j not in Ib]
            for pa in Wa:
                ma = dict(zip(Ia, pa))
                for pb in Wb:
                    mb = dict(zip(Ib, pb))
                    if any(ma[j] != mb[j] for j in common_fix):
                        continue
                    # Compare Hasse derivatives D^{e_union} on X_{union_fix} = (pa, pb)
                    # for all e_union with |e_{Ia}| < ra AND |e_{Ib}| < rb, as poly in X_{common_free}!
                    for eU in itertools.product(range(max(ra, rb)), repeat=len(union_fix)):
                        eU_map = dict(zip(union_fix, eU))
                        eIa = tuple(eU_map[j] for j in Ia)
                        eIb = tuple(eU_map[j] for j in Ib)
                        if sum(eIa) >= ra or sum(eIb) >= rb:
                            continue
                        for cef in itertools.product(*(range(h_bounds[j]) for j in common_free)):
                            cef_map = dict(zip(common_free, cef))
                            row = [0] * nvars
                            # From (a, pa, eIa): apply D^{e_{B_only}} at pb to free vars B_only
                            for ef in ef_a_list:
                                ef_map = dict(zip(free_a, ef))
                                if any(ef_map[j] != cef_map[j] for j in common_free):
                                    continue
                                val = 1
                                for j in B_only:
                                    deg = ef_map[j]
                                    ei = eU_map[j]
                                    if ei > deg:
                                        val = 0
                                        break
                                    bc = _binom_int(deg, ei) % F.p
                                    if bc == 0:
                                        val = 0
                                        break
                                    val = F.mul(val, F.mul(bc, F.pow(mb[j], deg - ei)))
                                if val != 0:
                                    idx_v = vars_idx[(a, pa, eIa, ef)]
                                    row[idx_v] = F.add(row[idx_v], val)
                            # Subtract (b, pb, eIb): apply D^{e_{A_only}} at pa to free vars A_only
                            for ef in ef_b_list:
                                ef_map = dict(zip(free_b, ef))
                                if any(ef_map[j] != cef_map[j] for j in common_free):
                                    continue
                                val = 1
                                for j in A_only:
                                    deg = ef_map[j]
                                    ei = eU_map[j]
                                    if ei > deg:
                                        val = 0
                                        break
                                    bc = _binom_int(deg, ei) % F.p
                                    if bc == 0:
                                        val = 0
                                        break
                                    val = F.mul(val, F.mul(bc, F.pow(ma[j], deg - ei)))
                                if val != 0:
                                    idx_v = vars_idx[(b, pb, eIb, ef)]
                                    row[idx_v] = F.sub(row[idx_v], val)
                            if any(row):
                                eqs.append(row)
    basis_vecs = field_nullspace(F, eqs, nvars)
    out = []
    for vec in basis_vecs:
        dj: Dict[Tuple[int, Tuple[int, ...]], Poly] = {}
        for fid, (I, W, r) in enumerate(fams):
            eI_list = [e for e in itertools.product(range(r), repeat=len(I)) if sum(e) < r]
            free = [j for j in range(m) if j not in I]
            exps_free = list(itertools.product(*(range(h_bounds[j]) for j in free)))
            for p in W:
                pmap = dict(zip(I, p))
                jet: Dict[Tuple[int, ...], Poly] = {}
                for eI in eI_list:
                    poly_c: Poly = {}
                    for ef in exps_free:
                        c = vec[vars_idx[(fid, p, eI, ef)]]
                        if c != 0:
                            fe = [0] * m
                            for ax, deg in zip(free, ef):
                                fe[ax] = deg
                            poly_c[tuple(fe)] = c
                    if poly_c:
                        jet[eI] = poly_c
                dj[(fid, p)] = p_from_jet(F, jet, I, pmap, m)
        out.append(dj)
    return out


# ---------------------------------------------------------------------------
# Theorem 1(2) and Theorem 3: Independent dual multiplicity-code equality check
# ---------------------------------------------------------------------------

def check_dual_multiplicity(
    F: Field,
    S_list: Sequence[Sequence[int]],
    fams: List[Tuple[Tuple[int, ...], List[Tuple[int, ...]], int]],
    h: Sequence[int],
) -> Tuple[int, int, int]:
    """Check dim(B_h cap F^{Z_jet}) == dim(L_{free, jet}) for total-order jet support."""
    m = len(S_list)
    r_ax = [1] * m
    for I, W, r in fams:
        if not W:
            continue
        for i in I:
            r_ax[i] = max(r_ax[i], r)
    # Build Z_jet = {(pt, e) : exists (I, W, r), p in W with pt_I=p and |e_I|<r, 0<=e_j<r_ax[j]}
    Zset = set()
    for I, W, r in fams:
        if not W:
            continue
        free = [j for j in range(m) if j not in I]
        for p in W:
            for vals in itertools.product(*(S_list[j] for j in free)):
                pt = [0] * m
                for i, v in zip(I, p):
                    pt[i] = v
                for j, v in zip(free, vals):
                    pt[j] = v
                pt_t = tuple(pt)
                for e in itertools.product(*(range(r_ax[j]) for j in range(m))):
                    if sum(e[i] for i in I) < r:
                        Zset.add((pt_t, e))
    Z = sorted(Zset)
    if not Z:
        return 0, 0, 0
    idx = {coord: pos for pos, coord in enumerate(Z)}
    # Parity checks of B_h = V^perp: every monomial deg_i < h_i evaluated via Hasse D^e!
    parity_rows = []
    for degs in itertools.product(*(range(hi) for hi in h)):
        row = []
        for pt, e in Z:
            val = 1
            for i in range(m):
                if e[i] > degs[i]:
                    val = 0
                    break
                bc = _binom_int(degs[i], e[i]) % F.p
                if bc == 0:
                    val = 0
                    break
                val = F.mul(val, F.mul(bc, F.pow(pt[i], degs[i] - e[i])))
            row.append(val)
        if any(row):
            parity_rows.append(row)
    bh_dim = len(field_nullspace(F, parity_rows, len(Z)))

    # Univariate dual code C_k = M_{S_k, r_ax[k]}(F[X_k]_{< h_k})^perp
    C_dual = []
    for k in range(m):
        S_k = S_list[k]
        rk = r_ax[k]
        hk = h[k]
        cols_k = [(x, ek) for x in S_k for ek in range(rk)]
        mat = []
        for d in range(hk):
            row = []
            for x, ek in cols_k:
                if ek > d:
                    row.append(0)
                else:
                    bc = _binom_int(d, ek) % F.p
                    row.append(F.mul(bc, F.pow(x, d - ek)) if bc else 0)
            mat.append(row)
        C_dual.append((cols_k, field_nullspace(F, mat, len(cols_k))))

    # L is spanned by the codewords on free-direction fibres: direction k not in I_alpha, inside the
    # cylinder of (alpha, p), i.e. x_{I_alpha} = p and |e_{I_alpha}| < rho_alpha(p) (as in Theorem 1(2)).
    lgen = []
    for k in range(m):
        cols_k, ck_basis = C_dual[k]
        if not ck_basis:
            continue
        other = [j for j in range(m) if j != k]
        for x_oth in itertools.product(*(S_list[j] for j in other)):
            for e_oth in itertools.product(*(range(r_ax[j]) for j in other)):
                xo = dict(zip(other, x_oth))
                eo = dict(zip(other, e_oth))
                free_fibre = any(
                    k not in I and tuple(xo[i] for i in I) in W and sum(eo[i] for i in I) < r
                    for I, W, r in fams if W
                )
                if not free_fibre:
                    continue
                ok_fiber = True
                fiber_coords = []
                for xk, ek in cols_k:
                    pt = [0] * m
                    ee = [0] * m
                    for pos_o, j in enumerate(other):
                        pt[j] = x_oth[pos_o]
                        ee[j] = e_oth[pos_o]
                    pt[k] = xk
                    ee[k] = ek
                    key_z = (tuple(pt), tuple(ee))
                    if key_z not in idx:
                        ok_fiber = False
                        break
                    fiber_coords.append(idx[key_z])
                if not ok_fiber:
                    continue
                for cw in ck_basis:
                    vec = [0] * len(Z)
                    for cpos, zpos in enumerate(fiber_coords):
                        if cw[cpos] != 0:
                            vec[zpos] = cw[cpos]
                    lgen.append(vec)
    # L is inside B_h: every generator is orthogonal to every parity check (Hasse evaluation of a monomial).
    for vec in lgen:
        for row in parity_rows:
            acc = 0
            for a, b in zip(row, vec):
                if a and b:
                    acc = F.add(acc, F.mul(a, b))
            assert acc == 0, "a fibre codeword is not in B_h"
    l_dim = field_rank(F, lgen, len(Z))
    return bh_dim, l_dim, len(Z)


# ---------------------------------------------------------------------------
# Howell form over Z/p^k Z (Theorems 5 and 6)
# ---------------------------------------------------------------------------

def howell_basis_zmodpk(p: int, k: int, gens: List[List[int]], n: int) -> List[Tuple[int, int, List[int]]]:
    mod = p ** k
    basis: List[Tuple[int, int, List[int]]] = []

    def insert(row: List[int]) -> None:
        r = [x % mod for x in row]
        while True:
            piv = next((i for i, x in enumerate(r) if x != 0), None)
            if piv is None:
                return
            val = r[piv]
            v = 0
            while val % p == 0:
                val //= p
                v += 1
            ui = pow(val, -1, mod)
            r = [(x * ui) % mod for x in r]
            found = next((idx for idx, (bp, _, _) in enumerate(basis) if bp == piv), None)
            if found is None:
                basis.append((piv, v, r))
                if v > 0:
                    shift = p ** (k - v)
                    insert([(x * shift) % mod for x in r])
                return
            bp, bv, br = basis[found]
            if v < bv:
                basis[found] = (piv, v, r)
                q = p ** (bv - v)
                r = [(br[i] - q * r[i]) % mod for i in range(n)]
            else:
                q = p ** (v - bv)
                r = [(r[i] - q * br[i]) % mod for i in range(n)]

    for g in gens:
        insert(g)
    return basis


def howell_contains(p: int, k: int, basis: List[Tuple[int, int, List[int]]], target: List[int]) -> bool:
    mod = p ** k
    n = len(target)
    t = [x % mod for x in target]
    bmap = {bp: (bv, br) for bp, bv, br in basis}
    for i in range(n):
        if t[i] == 0:
            continue
        if i not in bmap:
            return False
        bv, br = bmap[i]
        pv = p ** bv
        if t[i] % pv != 0:
            return False
        q = (t[i] // pv) % mod
        t = [(t[j] - q * br[j]) % mod for j in range(n)]
    return all(x == 0 for x in t)


def smith_basis_1d_zmodpk(p: int, k: int, W: List[int]) -> Tuple[List[List[int]], List[int]]:
    """Return (U_coeffs, exps) where U_coeffs[t] is a poly in (Z/p^kZ)[X]_{< w}
    forming an R-basis of R[X]_{< w}, and I(W) cap R[X]_{< w} = oplus_t p^{exps[t]} R * u_t."""
    mod = p ** k
    w = len(W)
    # Build eval matrix E (w x w): E[row_pt][col_deg] = a^d mod p^k.
    E = [[pow(a, d, mod) for d in range(w)] for a in W]
    # Perform unimodular row & column operations over Z/p^kZ to diagonalize E = U * diag(p^{e_t}) * V.
    L = [[1 if i == j else 0 for j in range(w)] for i in range(w)]
    C = [[1 if i == j else 0 for j in range(w)] for i in range(w)]  # columns of C^-1? Track X_poly = E * C
    A = [row[:] for row in E]
    def vp(x):
        x %= mod
        if x == 0: return k
        v = 0
        while x % p == 0: x //= p; v += 1
        return v
    for s in range(w):
        # Find entry with minimal valuation in A[s:, s:]
        best = None
        best_v = k + 1
        for i in range(s, w):
            for j in range(s, w):
                v = vp(A[i][j])
                if v < best_v:
                    best_v = v
                    best = (i, j)
        if best_v >= k:
            break
        bi, bj = best
        A[s], A[bi] = A[bi], A[s]
        for i in range(w):
            A[i][s], A[i][bj] = A[i][bj], A[i][s]
            C[i][s], C[i][bj] = C[i][bj], C[i][s]
        # Scale col s to make A[s][s] = p^{best_v}
        u = A[s][s] // (p ** best_v)
        ui = pow(u, -1, mod)
        for i in range(w):
            A[i][s] = (A[i][s] * ui) % mod
            C[i][s] = (C[i][s] * ui) % mod
        # Eliminate row s and col s
        pv = p ** best_v
        for i in range(s + 1, w):
            q = (A[i][s] // pv) % mod
            if q:
                for j in range(s, w):
                    A[i][j] = (A[i][j] - q * A[s][j]) % mod
        for j in range(s + 1, w):
            q = (A[s][j] // pv) % mod
            if q:
                for i in range(s, w):
                    A[i][j] = (A[i][j] - q * A[i][s]) % mod
                for i in range(w):
                    C[i][j] = (C[i][j] - q * C[i][s]) % mod
    # Now column t of C defines u_t(X) = sum_d C[d][t] X^d, and E * u_t has valuation A[t][t] = p^{d_t}.
    # Annihilator exponent e_t = k - d_t (so p^{e_t} * u_t vanishes on W!).
    U_coeffs = [[C[d][t] % mod for d in range(w)] for t in range(w)]
    exps = [vp(A[t][t]) for t in range(w)]  # image order = p^{exps[t]} -> kernel exp = k - exps[t]!
    f_exps = [k - v for v in exps]
    # Sanity check: p^{f_t} * u_t vanishes on ALL of W, and for f_t > 0, p^{f_t - 1} * u_t does NOT!
    for t in range(w):
        for a in W:
            val = sum(U_coeffs[t][d] * pow(a, d, mod) for d in range(w)) % mod
            assert (val * (p ** f_exps[t])) % mod == 0
        if f_exps[t] > 0:
            nz = any((sum(U_coeffs[t][d] * pow(a, d, mod) for d in range(w)) * (p ** (f_exps[t] - 1))) % mod != 0 for a in W)
            assert nz
    return U_coeffs, f_exps


def poly_1d_eval_mod(coef: List[int], x: int, mod: int) -> int:
    s = 0
    for c in reversed(coef):
        s = (s * x + c) % mod
    return s


def test_thm3b_zmodpk(p: int, k: int, W_list: List[List[int]], h_bounds: List[int]) -> dict:
    """Verify exact IFF Theorem 4: simultaneous Smith basis diagonalization for m hyperplanes."""
    R = ZModPK(p, k)
    mod = p ** k
    m = len(W_list)
    # Build extended basis u_{i, t} for t in 0..h_i - 1, and f_{i, t}
    bases_1d = []
    f_1d = []
    for i in range(m):
        Wi = W_list[i]
        wi = len(Wi)
        assert h_bounds[i] >= wi
        U_lo, f_lo = smith_basis_1d_zmodpk(p, k, Wi)
        # Monic P_i(X) = prod_{a in Wi} (X - a)
        P_i = [1]
        for a in Wi:
            nxt = [0] * (len(P_i) + 1)
            for d, c in enumerate(P_i):
                nxt[d] = (nxt[d] - c * a) % mod
                nxt[d + 1] = (nxt[d + 1] + c) % mod
            P_i = nxt
        U_all = U_lo[:]
        f_all = f_lo[:]
        for t in range(wi, h_bounds[i]):
            poly = [0] * (t - wi) + P_i
            U_all.append([c % mod for c in poly] + [0] * (h_bounds[i] - len(poly)))
            f_all.append(0)
        # Pad U_all[t] to length h_bounds[i]
        U_all = [u + [0] * (h_bounds[i] - len(u)) for u in U_all]
        bases_1d.append(U_all)
        f_1d.append(f_all)

    # Build basis-change matrices M_i[deg][t] = U_all[t][deg], invert mod p^k!
    def mat_inv_mod(M):
        n = len(M)
        aug = [M[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
        for c in range(n):
            piv = next(i for i in range(c, n) if aug[i][c] % p != 0)
            aug[c], aug[piv] = aug[piv], aug[c]
            ip = pow(aug[c][c], -1, mod)
            aug[c] = [(x * ip) % mod for x in aug[c]]
            for i in range(n):
                if i != c and aug[i][c] != 0:
                    fac = aug[i][c]
                    aug[i] = [(aug[i][j] - fac * aug[c][j]) % mod for j in range(2 * n)]
        return [row[n:] for row in aug]

    Minv = [mat_inv_mod([[bases_1d[i][t][d] for t in range(h_bounds[i])] for d in range(h_bounds[i])]) for i in range(m)]

    def to_smith_coords(G: Poly) -> Dict[Tuple[int, ...], int]:
        # Transform tensor product monomial coeffs -> Smith basis coeffs
        cur = dict(G)
        for ax in range(m):
            nxt: Dict[Tuple[int, ...], int] = {}
            inv_m = Minv[ax]
            for e, c in cur.items():
                d = e[ax]
                for t in range(h_bounds[ax]):
                    w = inv_m[t][d]
                    if w:
                        ne = list(e)
                        ne[ax] = t
                        nt = tuple(ne)
                        nv = (nxt.get(nt, 0) + c * w) % mod
                        if nv == 0:
                            nxt.pop(nt, None)
                        else:
                            nxt[nt] = nv
            cur = nxt
        return cur

    def from_smith_coords(C: Dict[Tuple[int, ...], int]) -> Poly:
        cur = dict(C)
        for ax in range(m):
            nxt: Dict[Tuple[int, ...], int] = {}
            u_ax = bases_1d[ax]
            for t_tup, c in cur.items():
                t = t_tup[ax]
                for d, w in enumerate(u_ax[t]):
                    if w:
                        ne = list(t_tup)
                        ne[ax] = d
                        nt = tuple(ne)
                        nv = (nxt.get(nt, 0) + c * w) % mod
                        if nv == 0:
                            nxt.pop(nt, None)
                        else:
                            nxt[nt] = nv
            cur = nxt
        return cur

    rng = random.Random(1000 + p * 10 + k + m)
    # 1. Positive test: random planted poly of deg < h, extract G_i, verify pairwise CRT & glue!
    gt: Poly = {}
    for e in itertools.product(*(range(hi) for hi in h_bounds)):
        c = rng.randrange(mod)
        if c:
            gt[e] = c
    # Also perturb each G_i by a random element of I(W_i)_{< h_i} x R[X_{-i}]_{< h_{-i}}!
    G_list = []
    for i in range(m):
        Ci = to_smith_coords(gt)
        for t in list(itertools.product(*(range(hi) for hi in h_bounds))):
            fi = f_1d[i][t[i]]
            if fi < k:
                delta = (rng.randrange(p ** (k - fi)) * (p ** fi)) % mod
                nv = (Ci.get(t, 0) + delta) % mod
                if nv == 0:
                    Ci.pop(t, None)
                else:
                    Ci[t] = nv
        G_list.append(from_smith_coords(Ci))

    # Reconstruct via Theorem 4 exact pairwise-CRT formula!
    S_coords = [to_smith_coords(G_list[i]) for i in range(m)]
    C_out: Dict[Tuple[int, ...], int] = {}
    for t in itertools.product(*(range(hi) for hi in h_bounds)):
        # Verify pairwise congruence mod p^{min(f_i, f_j)}
        for i in range(m):
            for j in range(i + 1, m):
                mn = min(f_1d[i][t[i]], f_1d[j][t[j]])
                if mn > 0:
                    assert (S_coords[i].get(t, 0) - S_coords[j].get(t, 0)) % (p ** mn) == 0
        istar = max(range(m), key=lambda i: f_1d[i][t[i]])
        val = S_coords[istar].get(t, 0) if f_1d[istar][t[istar]] > 0 else 0
        if val != 0:
            C_out[t] = val
    g_rec = from_smith_coords(C_out)
    for i in range(m):
        assert p_deg(g_rec, i) < h_bounds[i]
        for a in W_list[i]:
            lhs = p_shift_expand(R, g_rec, [i], {i: a}, m, max_ord=1).get((0,), {})
            rhs = p_shift_expand(R, G_list[i], [i], {i: a}, m, max_ord=1).get((0,), {})
            assert lhs == rhs

    # 2. Negative test: violate pairwise mod p^{min(f_i, f_j)} on a colliding coord!
    bad_t = next(
        t for t in itertools.product(*(range(hi) for hi in h_bounds))
        if sum(1 for i in range(m) if f_1d[i][t[i]] > 0) >= 2
    )
    mn_bad = min(f_1d[i][bad_t[i]] for i in range(m) if f_1d[i][bad_t[i]] > 0)
    assert mn_bad >= 1
    S_bad = [dict(sc) for sc in S_coords]
    S_bad[0][bad_t] = (S_bad[0].get(bad_t, 0) + (p ** (mn_bad - 1))) % mod
    detected_bad = False
    for i in range(m):
        for j in range(i + 1, m):
            mn = min(f_1d[i][bad_t[i]], f_1d[j][bad_t[j]])
            if mn > 0 and (S_bad[i].get(bad_t, 0) - S_bad[j].get(bad_t, 0)) % (p ** mn) != 0:
                detected_bad = True
    assert detected_bad
    # Independent Howell check on the bad datum (no Smith formula used!).
    G_bad = [from_smith_coords(sb) for sb in S_bad]
    exps_all = list(itertools.product(*(range(hi) for hi in h_bounds)))
    col_vecs: List[List[int]] = []
    # Stack polynomial coefficients on every hyperplane (i, a) for deg_j < h_j (j != i).
    free_exps = {i: list(itertools.product(*(range(h_bounds[j]) for j in range(m) if j != i))) for i in range(m)}
    offset = {}
    pos = 0
    for i in range(m):
        for a in W_list[i]:
            offset[(i, a)] = pos
            pos += len(free_exps[i])
    fe_idx = {i: {fe: idx for idx, fe in enumerate(free_exps[i])} for i in range(m)}
    for e in exps_all:
        col = [0] * pos
        for i in range(m):
            fe = tuple(e[j] for j in range(m) if j != i)
            fi = fe_idx[i][fe]
            for a in W_list[i]:
                col[offset[(i, a)] + fi] = pow(a, e[i], mod)
        col_vecs.append(col)
    tgt_bad = [0] * pos
    for i in range(m):
        for a in W_list[i]:
            sl = p_shift_expand(R, G_bad[i], [i], {i: a}, m, max_ord=1).get((0,), {})
            for e_sl, coef in sl.items():
                fe = tuple(e_sl[j] for j in range(m) if j != i)
                tgt_bad[offset[(i, a)] + fe_idx[i][fe]] = int(coef) % mod
    howell_bad_infeasible = not howell_contains(p, k, howell_basis_zmodpk(p, k, col_vecs, pos), tgt_bad)
    assert howell_bad_infeasible
    return {
        "ring": f"Z/{mod}Z", "W": W_list, "h": h_bounds, "f_exps": f_1d,
        "ok": True, "bad_detected": True, "howell_bad_infeasible": True,
    }


# ---------------------------------------------------------------------------
# Main runner
# ---------------------------------------------------------------------------

def run_suite() -> dict:
    F2 = Field(2)
    F3 = Field(3)
    F4 = Field(2, mod_poly=0b111, m=2)
    F5 = Field(5)
    F7 = Field(7)

    # 1. Theorem 1(1): UNPLANTED compatible jet nullspace tests across char 2, 3, 4, 5!
    hermite_unplanted = []
    unplanted_cases = [
        ("m1_r22_F5", F5, 1, [((0,), [(0,), (2,)], 2), ((0,), [(1,)], 2)]),
        ("m1_r32_F3", F3, 1, [((0,), [(0,)], 3), ((0,), [(1,)], 2)]),
        ("m2_hyper_r22_F2", F2, 2, [((0,), [(0,)], 2), ((1,), [(1,)], 2)]),
        ("m2_hyper_r22_F3", F3, 2, [((0,), [(0,), (1,)], 2), ((1,), [(0,), (2,)], 2)]),
        ("m2_dup_diff_r_F5", F5, 2, [((0,), [(0,)], 2), ((0,), [(1,)], 3), ((1,), [(0,)], 2)]),
        ("m2_nested_point_in_line_F3", F3, 2, [((0,), [(0,)], 2), ((0, 1), [(0, 1), (1, 2)], 2)]),
        ("m3_lines_r222_F4", F4, 3, [((1, 2), [(0, 0), (1, 2)], 2), ((0, 2), [(0, 0), (2, 1)], 2), ((0, 1), [(0, 0)], 2)]),
        ("m3_mixed_r221_point_F5", F5, 3, [((0,), [(0,)], 2), ((1, 2), [(0, 0)], 2), ((0, 1, 2), [(0, 0, 0)], 2)]),
        ("m3_triple_same_pt_diff_r_F3", F3, 3, [((0, 1), [(0, 0)], 2), ((1, 2), [(0, 0)], 3), ((0, 2), [(0, 0)], 2)]),
    ]
    rng = random.Random(20261220)
    for name, F, m, fams in unplanted_cases:
        ws = [(I, W, r, local_solve_deltas(F, m, I, W)[0]) for I, W, r in fams]
        hb = [max(1, sum(r * w for I, _, r, w in ws if i in I)) for i in range(m)]
        ns = build_compatible_jet_nullspace(F, m, fams, hb)
        samp = ns  # every basis vector: a sum of extensions extends the sum of the data
        c0 = HERMITE_CALLS
        for dj in samp:
            extend_hermite(F, m, fams, hb, dj)
        hermite_unplanted.append({
            "name": name, "h": hb, "nullspace_dim": len(ns), "tested": len(samp),
            "calls": HERMITE_CALLS - c0, "ok": True,
        })

    # Additional m = 4 planted check (nullspace huge!) incl. mixed r = 1, 2, 3!
    m4_planted = []
    m4_cases = [
        ("m4_mixed_r2121_F5", F5, 4, [((0, 1), [(0, 0)], 2), ((1, 2), [(0, 0), (1, 1)], 1), ((2, 3), [(0, 0)], 2), ((0, 2, 3), [(1, 0, 1)], 1)]),
        ("m4_lines_r2212_F7", F7, 4, [((1, 2, 3), [(0, 0, 0)], 2), ((0, 2, 3), [(0, 0, 0), (1, 1, 0)], 2), ((0, 1, 3), [(0, 0, 0)], 1), ((0, 1, 2), [(0, 0, 0)], 2)]),
        ("m3_mixed_r2232_F5", F5, 3, [((0,), [(0,)], 2), ((1, 2), [(0, 0), (1, 1)], 2), ((0, 2), [(1, 0)], 3), ((0, 1, 2), [(2, 2, 2)], 2)]),
    ]
    for name, F, m, fams in m4_cases:
        ws = [(I, W, r, local_solve_deltas(F, m, I, W)[0]) for I, W, r in fams]
        hb = [max(1, sum(r * w for I, _, r, w in ws if i in I)) for i in range(m)]
        for _ in range(3):
            gt = {tuple(rng.randrange(hb[i]) for i in range(m)): rng.randrange(1, F.q) for _ in range(20)}
            dj = {(fid, p): p_mod_jet(F, gt, I, dict(zip(I, p)), r, m) for fid, (I, W, r) in enumerate(fams) for p in W}
            extend_hermite(F, m, fams, hb, dj)
        m4_planted.append({"name": name, "h": hb, "trials": 3, "ok": True})

    # 2. Theorem 1(2): Independent dual multiplicity-code equality!
    dual_mult = []
    dual_cases = [
        ("m2_r22_F2", F2, [[0, 1], [0, 1]], [((0,), [(0,)], 2), ((1,), [(1,)], 2)], [2, 2]),
        ("m2_r22_F3", F3, [[0, 1, 2], [0, 1, 2]], [((0,), [(0,)], 2), ((1,), [(0,)], 2)], [2, 2]),
        ("m2_nested_F3", F3, [[0, 1, 2], [0, 1, 2]], [((0,), [(0,)], 2), ((0, 1), [(0, 1)], 2)], [4, 2]),
        ("m3_r2_lines_F3", F3, [[0, 1], [0, 1], [0, 1]], [((1, 2), [(0, 0)], 2), ((0, 2), [(0, 0)], 2), ((0, 1), [(1, 1)], 2)], [4, 4, 4]),
        ("m2_r2_w2_F5", F5, [[0, 1, 2], [0, 1, 2]], [((0,), [(0,), (1,)], 2), ((1,), [(2,)], 2)], [4, 2]),
        ("m3_mixed_r21_F4", F4, [F4.elems[:3], F4.elems[:2], F4.elems[:2]], [((0,), [(0,)], 2), ((1, 2), [(0, 0)], 1), ((0, 1, 2), [(1, 1, 1)], 2)], [4, 3, 3]),
        ("m2_boundary_hi_eq_riSi_F3", F3, [[0, 1, 2], [0, 1]], [((0,), [(0,), (1,)], 2), ((1,), [(0,)], 1)], [6, 2]),
    ]
    for name, F, S_list, fams, h in dual_cases:
        bh, ln, nz = check_dual_multiplicity(F, S_list, fams, h)
        assert bh == ln, f"DUAL MULT FAIL {name}: {bh} != {ln}"
        dual_mult.append({"name": name, "h": h, "dim_bh": bh, "dim_L": ln, "Z_jet": nz, "equal": True})

    # Non-uniform per-point rho_alpha(p) verification (field + Z/8Z)
    nonunif_res = []
    fams_nu_f = [((0,), [(0,), (1,)], {(0,): 2, (1,): 1}), ((0, 1), [(0, 1)], {(0, 1): 2})]
    gt_nu_f = {(0, 0): 1, (1, 0): 2, (2, 1): 3, (0, 1): 1, (3, 0): 2, (4, 1): 1}
    dj_nu_f = {
        (fid, p): p_mod_jet(F5, gt_nu_f, I, dict(zip(I, p)), rho[p], 2)
        for fid, (I, W, rho) in enumerate(fams_nu_f) for p in W
    }
    extend_hermite(F5, 2, fams_nu_f, [6, 2], dj_nu_f)
    nonunif_res.append({"name": "F5_m2_nonunif_rho", "h": [6, 2], "ok": True})
    Z8_nu = ZModPK(2, 3)
    fams_nu_z8 = [((0,), [(0,), (1,)], {(0,): 2, (1,): 1}), ((1,), [(0,)], {(0,): 2})]
    gt_nu_z8 = {(0, 0): 3, (1, 0): 5, (2, 1): 7, (3, 1): 1}
    dj_nu_z8 = {
        (fid, p): p_mod_jet(Z8_nu, gt_nu_z8, I, dict(zip(I, p)), rho[p], 2)
        for fid, (I, W, rho) in enumerate(fams_nu_z8) for p in W
    }
    extend_hermite(Z8_nu, 2, fams_nu_z8, [4, 2], dj_nu_z8)
    nonunif_res.append({"name": "Z8_m2_nonunif_rho", "h": [4, 2], "ok": True})
    # random planted data for per-point multiplicities (residuals nonzero at every point)
    nu_random = [
        ("F7_m2_nonunif_random", F7, 2, [((0,), [(0,), (1,), (3,)], {(0,): 3, (1,): 1, (3,): 2}), ((0, 1), [(2, 1)], {(2, 1): 2})]),
        ("F5_m3_nonunif_random", F5, 3, [((0, 1), [(0, 0), (1, 2)], {(0, 0): 2, (1, 2): 1}), ((2,), [(0,), (4,)], {(0,): 1, (4,): 3})]),
        ("Z8_m2_nonunif_random", ZModPK(2, 3), 2, [((0,), [(0,), (1,)], {(0,): 3, (1,): 1}), ((1,), [(0,), (3,)], {(0,): 2, (3,): 1})]),
    ]
    for name, Rn, m, fams in nu_random:
        ws = [(I, W, max(rho.values()), local_solve_deltas(Rn, m, I, W)[0]) for I, W, rho in fams]
        hb = [max(1, sum(r * w for I, _, r, w in ws if i in I)) for i in range(m)]
        for _ in range(4):
            while True:
                gt = {tuple(rng.randrange(hb[i]) for i in range(m)): rng.choice(Rn.elems[1:]) for _ in range(25)}
                dj = {(fid, p): p_mod_jet(Rn, gt, I, dict(zip(I, p)), rho[p], m) for fid, (I, W, rho) in enumerate(fams) for p in W}
                if all(dj[(fid, p)] for fid, (I, W, rho) in enumerate(fams) for p in W):
                    break
            extend_hermite(Rn, m, fams, hb, dj)
        nonunif_res.append({"name": name, "h": hb, "trials": 4, "ok": True})

    # 3. Theorem 2: sharpness witnesses (h_0 = K - 1 fails, h_0 = K passes), and one with K = r_0|S_0|
    # Plus the case K == r_i|S_i|: dim_bh = 2 > dim_L = 0 (Theorem 2(2)).
    sharp = []
    sharp_cases = [
        ("m1_r2w1_r2w1_F5", F5, [[0, 1, 2, 3]], [((0,), [(0,)], 2), ((0,), [(1,)], 2)], [3], [4]),
        ("m2_r2w2_r1w1_F5", F5, [[0, 1, 2], [0, 1]], [((0,), [(0,), (1,)], 2), ((0, 1), [(2, 0)], 1)], [4, 2], [5, 2]),
        ("m3_lines_r2_r2_F5", F5, [[0, 1, 2], [0, 1], [0, 1]], [((0, 2), [(0, 0)], 2), ((0, 1), [(1, 0)], 2)], [3, 4, 4], [4, 4, 4]),
        ("m3_mixed_r2_r1_r2_F5", F5, [[0, 1, 2, 3], [0, 1], [0, 1]], [((0,), [(0,)], 2), ((0, 1), [(1, 0)], 1), ((0, 1, 2), [(2, 0, 0)], 2)], [4, 4, 4], [5, 4, 4]),
    ]
    for name, F, S_list, fams, h_bad, h_good in sharp_cases:
        bh_b, ln_b, _ = check_dual_multiplicity(F, S_list, fams, h_bad)
        bh_g, ln_g, _ = check_dual_multiplicity(F, S_list, fams, h_good)
        assert bh_b > ln_b and bh_g == ln_g, f"SHARP FAIL {name}: bad=({bh_b},{ln_b}), good=({bh_g},{ln_g})"
        sharp.append({"name": name, "h_bad": h_bad, "bad": [bh_b, ln_b], "h_good": h_good, "good": [bh_g, ln_g]})
    bh_eq, ln_eq, _ = check_dual_multiplicity(F5, [[0, 1], [0, 1]], [((0,), [(0,)], 2), ((0,), [(1,)], 2)], [3, 2])
    assert bh_eq == 2 and ln_eq == 0
    thm2_boundary_K_eq_rS = {"name": "m2_r2_S2_K4_eq_rS", "h": [3, 2], "dim_bh": bh_eq, "dim_L": ln_eq, "strict": bh_eq > ln_eq}

    # 4. Theorem 3: Residue-separable LiftAll (ordinary AND Hermite r = 2!) over Z/4Z, Z/8Z, Z/9Z, GR(4, 2)
    local_results = []
    Z4 = ZModPK(2, 2)
    Z8 = ZModPK(2, 3)
    Z9 = ZModPK(3, 2)
    GR42 = GaloisRing4_2()
    local_cases = [
        ("Z4_m3_lines_r1", Z4, 3, [((1, 2), [(0, 0), (1, 1)], 1), ((0, 2), [(0, 0)], 1), ((0, 1), [(0, 0), (1, 1)], 1)]),
        ("Z4_m2_hermite_r2", Z4, 2, [((0,), [(0,)], 2), ((1,), [(1,)], 2)]),
        ("Z8_m3_mixed_r21", Z8, 3, [((0,), [(0,)], 2), ((1, 2), [(0, 0), (1, 1)], 1), ((0, 2), [(1, 0)], 1)]),
        ("Z9_m3_lines_r211", Z9, 3, [((1, 2), [(0, 0), (1, 2)], 2), ((0, 2), [(0, 0)], 1), ((0, 1), [(0, 0), (2, 1)], 1)]),
        ("GR42_m3_lines_r1", GR42, 3, [
            ((1, 2), [((0, 0), (0, 0)), ((0, 1), (1, 0)), ((1, 1), (0, 1))], 1),
            ((0, 2), [((0, 0), (0, 0)), ((1, 0), (1, 1))], 1),
            ((0, 1), [((0, 0), (0, 0))], 1),
        ]),
        ("GR42_m2_hermite_r2", GR42, 2, [
            ((0,), [((0, 0),), ((0, 1),)], 2),
            ((1,), [((1, 0),), ((1, 1),)], 2),
        ]),
    ]
    for name, R, m, fams in local_cases:
        ws = [(I, W, r, local_solve_deltas(R, m, I, W)[0]) for I, W, r in fams]
        hb = [max(1, sum(r * w for I, _, r, w in ws if i in I)) for i in range(m)]
        # Plant random poly over R
        gt: Poly = {}
        for _ in range(18):
            e = tuple(rng.randrange(hb[i]) for i in range(m))
            gt[e] = rng.choice(R.elems)
        dj = {(fid, p): p_mod_jet(R, gt, I, dict(zip(I, p)), r, m) for fid, (I, W, r) in enumerate(fams) for p in W}
        extend_hermite(R, m, fams, hb, dj)
        local_results.append({"name": name, "h": hb, "ok": True})

    # Theorem 3 dual form over Z/9Z: L is orthogonal to H = restriction of im(M) to Z, and |L| |H| = 9^|Z|;
    # by the duality lemma for finite chain rings this gives L = H^perp = B_h cap R^Z.
    # Check Z/9Z with S = [0, 1, 2] (residue-injective mod 3!), m=3 lines-only w=(1,1,1), h=(2,2,2)!
    S3_Z9 = [0, 1, 2]
    Z_z9 = sorted({(a, 0, 0) for a in S3_Z9} | {(0, b, 0) for b in S3_Z9} | {(0, 0, c) for c in S3_Z9})
    idx_z9 = {pt: i for i, pt in enumerate(Z_z9)}
    # Parity weights v(x) = prod_{x' != x} (x - x')^{-1} mod 9
    def pw_z9(S):
        out = {}
        for x in S:
            prod = 1
            for xp in S:
                if xp != x:
                    prod = (prod * (x - xp)) % 9
            out[x] = pow(prod, -1, 9)
        return out
    v_z9 = pw_z9(S3_Z9)
    # Every codeword of B_h on Z_z9 lies in span of 3 lines (dim_free = 1 each: RS(S3, 1) = constants)!
    # Check exact cardinality of span(L) and kernel(H) via Howell form over Z/9Z!
    def howell_size(p, k, basis):
        prod = 1
        for _, v, _ in basis:
            prod *= p ** (k - v)
        return prod
    # L generators: 3 constant-line indicators
    L_gens = []
    for ax in range(3):
        vec = [0] * len(Z_z9)
        for x in S3_Z9:
            pt = [0, 0, 0]
            pt[ax] = x
            vec[idx_z9[tuple(pt)]] = 1
        L_gens.append(vec)
    L_basis = howell_basis_zmodpk(3, 2, L_gens, len(Z_z9))
    # Verify every vector of B_h lies in L_basis! Enumerate? |Z_z9| = 7, only 9^7 too big;
    # instead check dual H_row = v * X^d generates L^perp: |L| * |L^perp| = 9^|Z|!
    H_gens = []
    for d0, d1, d2 in itertools.product(range(2), repeat=3):
        row = [(v_z9[a] * v_z9[b] * v_z9[c] * pow(a, d0, 9) * pow(b, d1, 9) * pow(c, d2, 9)) % 9 for a, b, c in Z_z9]
        if any(row):
            H_gens.append(row)
    H_basis = howell_basis_zmodpk(3, 2, H_gens, len(Z_z9))
    # Check H * L^T = 0 and |H_span| * |L_span| == 9^7!
    for hg in H_gens:
        for lg in L_gens:
            assert sum(x * y for x, y in zip(hg, lg)) % 9 == 0
    l_sz = howell_size(3, 2, L_basis)
    h_sz = howell_size(3, 2, H_basis)
    assert l_sz * h_sz == 9 ** len(Z_z9)
    gr_dual = {"ring": "Z/9Z", "Z_size": len(Z_z9), "L_size": l_sz, "H_size": h_sz, "product_eq_9_pow_Z": True}

    # Additional GR(4, 2) dual multiplicity-code check at r = 2 via Z/4Z Howell size!
    # m = 2, S_0 = S_1 = {(0,0), (1,0)} (residue-injective in F_4), I_0={0}@{(0,0)} r=2, I_1={1}@{(1,0)} r=2, h=(2,2).
    # Represent each GR(4,2) vector v of length N as a Z/4Z vector of length 2N;
    # close a GR(4,2)-submodule by adding both g and t*g for every generator g.
    S_gr = [(0, 0), (1, 0)]
    # Use exact total-order jet condition |e_{I_alpha}| < r_alpha:
    Z_gr = sorted(
        {((x0, x1), (e0, e1))
         for x0 in S_gr for x1 in S_gr for e0 in (0, 1) for e1 in (0, 1)
         if (x0 == (0, 0) and e0 < 2) or (x1 == (1, 0) and e1 < 2)}
    )
    idx_gr = {z: pos for pos, z in enumerate(Z_gr)}
    t_gr = (0, 1)
    def gr_to_z4(vec_gr):
        out_v = []
        for c0, c1 in vec_gr:
            out_v.extend([c0 % 4, c1 % 4])
        return out_v
    def hasse_1d_gr(x, d, e):
        if e > d:
            return (0, 0)
        return GR42.mul(GR42.from_int(_binom_int(d, e)), GR42.pow(x, d - e))
    # Univariate C_k = im(M_k)^perp for S_gr, r = 2, h = 2 (len 4): solve M_k * c = 0 over GR(4,2).
    cols_gr = [(x, e) for x in S_gr for e in (0, 1)]
    # Exact basis of C_k: d = 0 -> [1,0,1,0], d = 1 -> [0,1,1,1]; row-reduce over GR(4,2):
    # c0 = -c2, c1 = -c2 - c3! Free params (c2, c3).
    ck_gr = [
        [(3, 0), (3, 0), (1, 0), (0, 0)],
        [(0, 0), (3, 0), (0, 0), (1, 0)],
    ]
    for cw in ck_gr:
        for d in (0, 1):
            acc = (0, 0)
            for (x, e), c in zip(cols_gr, cw):
                acc = GR42.add(acc, GR42.mul(c, hasse_1d_gr(x, d, e)))
            assert acc == (0, 0)
    L_gr_gens = []
    # Direction 1 fibers at x0 = (0,0), e0 in {0,1}:
    for e0 in (0, 1):
        for cw in ck_gr:
            vg = [(0, 0)] * len(Z_gr)
            for (x1, e1), c in zip(cols_gr, cw):
                vg[idx_gr[(((0, 0), x1), (e0, e1))]] = c
            L_gr_gens.append(gr_to_z4(vg))
            L_gr_gens.append(gr_to_z4([GR42.mul(t_gr, c) for c in vg]))
    # Direction 0 fibers at x1 = (1,0), e1 in {0,1}:
    for e1 in (0, 1):
        for cw in ck_gr:
            vg = [(0, 0)] * len(Z_gr)
            for (x0, e0), c in zip(cols_gr, cw):
                vg[idx_gr[((x0, (1, 0)), (e0, e1))]] = c
            L_gr_gens.append(gr_to_z4(vg))
            L_gr_gens.append(gr_to_z4([GR42.mul(t_gr, c) for c in vg]))
    # Dual H_gr_gens: evaluate X0^{d0} X1^{d1} (d0, d1 in {0, 1}) on Z_gr!
    H_gr_gens = []
    H_gr_raw = []
    for d0, d1 in itertools.product((0, 1), repeat=2):
        vg = [GR42.mul(hasse_1d_gr(x0, d0, e0), hasse_1d_gr(x1, d1, e1)) for (x0, x1), (e0, e1) in Z_gr]
        H_gr_raw.append(vg)
        H_gr_gens.append(gr_to_z4(vg))
        H_gr_gens.append(gr_to_z4([GR42.mul(t_gr, c) for c in vg]))
    # Check GR(4,2) dot product == 0 for every generator pair!
    for hg in H_gr_raw:
        for lg_z in L_gr_gens[::2]:
            lg = [(lg_z[2 * q], lg_z[2 * q + 1]) for q in range(len(Z_gr))]
            acc = (0, 0)
            for a, b in zip(hg, lg):
                acc = GR42.add(acc, GR42.mul(a, b))
            assert acc == (0, 0)
    L_gr_sz = howell_size(2, 2, howell_basis_zmodpk(2, 2, L_gr_gens, 2 * len(Z_gr)))
    H_gr_sz = howell_size(2, 2, howell_basis_zmodpk(2, 2, H_gr_gens, 2 * len(Z_gr)))
    assert L_gr_sz * H_gr_sz == 16 ** len(Z_gr)
    gr42_dual = {"ring": "GR(4,2)", "r": 2, "Z_size": len(Z_gr), "L_size": L_gr_sz, "H_size": H_gr_sz, "product_eq_16_pow_Z": True}

    # 5. Theorem 4: Exact IFF hyperplane gluing with arbitrary mod-p collisions!
    thm3b_results = [
        test_thm3b_zmodpk(2, 2, [[0, 2], [0, 2]], [2, 2]),
        test_thm3b_zmodpk(2, 2, [[0, 1, 2], [0, 2, 3]], [4, 3]),
        test_thm3b_zmodpk(2, 3, [[0, 2, 4], [0, 2, 1]], [4, 4]),
        test_thm3b_zmodpk(3, 2, [[0, 3], [0, 3, 6]], [3, 3]),
        test_thm3b_zmodpk(2, 2, [[0, 2], [0, 2], [0, 2]], [2, 2, 2]),
    ]

    # 6. Theorem 5: Exact m=3 Z/4Z non-distributivity counterexample!
    # W1 = {(0,0), (2,2)} (free X0), W2 = {(0,0)} (free X1), W3 = {(0,0)} (free X2).
    # Data: g_{1,(0,0)}=0, g_{1,(2,2)}=2, g_{2,(0,0)}=0, g_{3,(0,0)}=0.
    # Verify pairwise CRT holds (G1=X1, G2=0, G3=0 => G1-G2=X1 in (X1-X2,2X1,X1^2-2X1,X0,X2)),
    # and no polynomial g in (Z/4Z)[X0, X1, X2] with deg_i < h (h = 2, 3, 4) extends it (any degree: paper).
    S_c = [0, 1, 2, 3]
    Z_3c = sorted(
        {(x0, 0, 0) for x0 in S_c}
        | {(x0, 2, 2) for x0 in S_c}
        | {(0, x1, 0) for x1 in S_c}
        | {(0, 0, x2) for x2 in S_c}
    )
    tgt_3c = [2 if (b == 2 and c == 2) else 0 for a, b, c in Z_3c]
    # Also test purely polynomial constraints: coeff of X0^d at (0,0), (2,2); coeff of X1^d at (0,0); coeff of X2^d at (0,0)!
    # Use h = 4 (every monomial X0^{d0} X1^{d1} X2^{d2} with d_i < 4; note for ANY d_i, (0,2,2)-(0,2,0)-(0,0,2)+(0,0,0) = 0 mod 4!)
    poly_3c_res = {}
    for h_c in (2, 3, 4):
        exps = list(itertools.product(range(h_c), repeat=3))
        # Build vector of ALL line-polynomial coefficients:
        #   4 lines * h_c coeffs each = 4 * h_c entries!
        rows = []
        for d0, d1, d2 in exps:
            vec = [0] * (4 * h_c)
            # Line 1a: (X0, 0, 0)
            if d1 == 0 and d2 == 0:
                vec[d0] = 1
            # Line 1b: (X0, 2, 2)
            vec[h_c + d0] = (pow(2, d1, 4) * pow(2, d2, 4)) % 4
            # Line 2: (0, X1, 0)
            if d0 == 0 and d2 == 0:
                vec[2 * h_c + d1] = 1
            # Line 3: (0, 0, X2)
            if d0 == 0 and d1 == 0:
                vec[3 * h_c + d2] = 1
            rows.append(vec)
        tgt_poly = [0] * (4 * h_c)
        tgt_poly[h_c] = 2  # constant 2 on Line 1b!
        bas = howell_basis_zmodpk(2, 2, rows, 4 * h_c)
        # Each row is the image of one monomial; the Howell basis spans the image of the restriction map.
        poly_3c_res[f"h={h_c}"] = howell_contains(2, 2, bas, tgt_poly)
        assert poly_3c_res[f"h={h_c}"] is False
    # Also verify pointwise failure on S={0,1,2,3}^3!
    pt_3c_gens = [[(pow(a, d0, 4) * pow(b, d1, 4) * pow(c, d2, 4)) % 4 for a, b, c in Z_3c] for d0, d1, d2 in itertools.product(range(4), repeat=3)]
    pt_3c_ok = howell_contains(2, 2, howell_basis_zmodpk(2, 2, pt_3c_gens, len(Z_3c)), tgt_3c)
    assert pt_3c_ok is False
    # Non-distributivity witness: all generators of J1 + (J2 cap J3) vanish at (0,2,2), X1 does not.
    gens_3c = [lambda a, b, c: (b - c) % 4, lambda a, b, c: 2 * b % 4, lambda a, b, c: (b * b - 2 * b) % 4,
               lambda a, b, c: a % 4, lambda a, b, c: b * c % 4]
    witness_3c = all(g(0, 2, 2) == 0 for g in gens_3c) and (2 % 4 != 0)
    assert witness_3c
    thm3c = {"poly_extension_exists": poly_3c_res, "pointwise_extension_exists_h4": pt_3c_ok, "non_distributivity_witness_confirmed": witness_3c}

    n_unpl_vec = sum(r["tested"] for r in hermite_unplanted)
    n_calls = sum(r["calls"] for r in hermite_unplanted)
    out = {
        "theorem1_unplanted": hermite_unplanted,
        "theorem1_m4_planted": m4_planted,
        "theorem1_dual_multiplicity": dual_mult,
        "nonuniform_rho": nonunif_res,
        "theorem2_sharpness": sharp,
        "theorem2_boundary_K_eq_rS": thm2_boundary_K_eq_rS,
        "theorem3a_local_rings": local_results,
        "theorem3a_dual_z9": gr_dual,
        "theorem3a_dual_gr42_r2": gr42_dual,
        "theorem3b_hyperplane_iff": thm3b_results,
        "theorem3c_nondistributivity_cx": thm3c,
    }
    print(json.dumps(out, indent=1))
    print(f"Theorem 1(1) unplanted cases: {len(hermite_unplanted)} ({n_unpl_vec} basis vectors of compatible data, all tested; {n_calls} recursive calls)")
    print(f"Theorem 1(1) planted cases: {len(m4_planted)}; non-uniform multiplicity cases: {len(nonunif_res)}")
    print(f"Theorem 1(2) dual equalities: {len(dual_mult)}")
    print(f"Theorem 2: {len(sharp)} configurations fail at K-1 and pass at K; also strict at the boundary K = r|S|")
    print(f"Theorem 3: {len(local_results)} ring cases of the construction, 2 dual cardinality checks")
    print(f"Theorem 4: {len(thm3b_results)} Smith-basis cases with infeasible violating data")
    print("Theorem 5: no extension for h = 2, 3, 4 and no pointwise extension")
    print("all assertions held: Lemma 7, Theorems 1 to 5 on every tested case")
    return out


def main() -> None:
    run_suite()


if __name__ == "__main__":
    main()
