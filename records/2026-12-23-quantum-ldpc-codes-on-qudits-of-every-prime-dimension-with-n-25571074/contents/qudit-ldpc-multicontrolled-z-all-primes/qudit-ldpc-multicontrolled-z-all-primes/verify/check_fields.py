#!/usr/bin/env python3
"""Exact checks of the field case (F_p and GF(p^d) qudits, gates C^{s-1}Z_p) on small instances.

Checks, in exact arithmetic over the integers, F_p and GF(p^d), the identities behind lem:signs,
lem:fourier, lem:trace, cor:distill, prop:occupancy, lem:frobenius, lem:moduli and lem:dlv for
p in {2, 3, 5} and s in {3, 4}. It does not check the paper's proofs or its asymptotic statements.
Tan-Zhu is arXiv:2611.23762v1; Dinur-Lin-Vidick is arXiv:2402.07476v3.
Run: python3 -B check_fields.py  (--base: p = 2, s = 3 only; --mutate: mutation tests).
Expected last line: check_fields: all assertions passed
"""
from __future__ import annotations

import itertools
import math
import random
import sys
from fractions import Fraction
from typing import Dict, List, Sequence, Tuple

import common

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


# ---------------------------------------------------------------------------
# Exact prime-field and extension-field GF(p^d) arithmetic
# ---------------------------------------------------------------------------

def poly_trim(a: List[int], p: int) -> List[int]:
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_add(a: List[int], b: List[int], p: int) -> List[int]:
    m = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(m)]
    return poly_trim(res, p)


def poly_sub(a: List[int], b: List[int], p: int) -> List[int]:
    m = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(m)]
    return poly_trim(res, p)


def poly_mul(a: List[int], b: List[int], p: int) -> List[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % p
    return poly_trim(res, p)


def poly_mod(a: List[int], mod: List[int], p: int) -> List[int]:
    a = poly_trim(a, p)
    dm = len(mod) - 1
    inv_lc = pow(mod[-1] % p, p - 2, p)
    while len(a) - 1 >= dm:
        coeff = (a[-1] * inv_lc) % p
        shift = len(a) - 1 - dm
        for i in range(dm + 1):
            a[shift + i] = (a[shift + i] - coeff * mod[i]) % p
        a = poly_trim(a, p)
    return a


def poly_is_irreducible(f: List[int], p: int) -> bool:
    d = len(f) - 1
    if d <= 0:
        return False
    if d == 1:
        return True
    # Check no monic factor of degree <= d // 2
    for deg in range(1, d // 2 + 1):
        for coeffs in itertools.product(range(p), repeat=deg):
            g = list(coeffs) + [1]
            if not poly_mod(f, g, p):
                return False
    return True


def find_irreducible(p: int, d: int) -> List[int]:
    if d == 1:
        return [0, 1]
    for coeffs in itertools.product(range(p), repeat=d):
        if coeffs[0] == 0:
            continue
        f = list(coeffs) + [1]
        if poly_is_irreducible(f, p):
            return f
    raise RuntimeError(f"No irreducible polynomial found for p={p}, d={d}")


class GF:
    """Exact GF(p^d) represented as tuples of length d over F_p."""

    def __init__(self, p: int, d: int, mod: List[int] | None = None):
        self.p = p
        self.d = d
        self.q = p ** d
        self.mod = mod if mod is not None else find_irreducible(p, d)
        self.zero = (0,) * d
        self.one = (1,) + (0,) * (d - 1)

    def _norm(self, a: Sequence[int]) -> Tuple[int, ...]:
        t = tuple(x % self.p for x in a)
        if len(t) < self.d:
            t = t + (0,) * (self.d - len(t))
        return t[:self.d]

    def add(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple((x + y) % self.p for x, y in zip(a, b))

    def sub(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple((x - y) % self.p for x, y in zip(a, b))

    def neg(self, a: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple((-x) % self.p for x in a)

    def mul(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        return self._norm(poly_mod(poly_mul(list(a), list(b), self.p), self.mod, self.p))

    def pow(self, a: Tuple[int, ...], e: int) -> Tuple[int, ...]:
        res = self.one
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def inv(self, a: Tuple[int, ...]) -> Tuple[int, ...]:
        assert a != self.zero
        return self.pow(a, self.q - 2)

    def scalar(self, c: int) -> Tuple[int, ...]:
        return (c % self.p,) + (0,) * (self.d - 1)

    def trace(self, a: Tuple[int, ...]) -> int:
        s = self.zero
        cur = a
        for _ in range(self.d):
            s = self.add(s, cur)
            cur = self.pow(cur, self.p)
        assert all(s[i] == 0 for i in range(1, self.d)), "trace must land in F_p"
        return s[0]

    def elements(self) -> List[Tuple[int, ...]]:
        return list(itertools.product(range(self.p), repeat=self.d))

    def primitive_element(self) -> Tuple[int, ...]:
        M = self.q - 1
        primes = []
        n = M
        k = 2
        while k * k <= n:
            if n % k == 0:
                primes.append(k)
                while n % k == 0:
                    n //= k
            k += 1
        if n > 1:
            primes.append(n)
        for el in self.elements():
            if el == self.zero:
                continue
            if all(self.pow(el, M // pr) != self.one for pr in primes):
                return el
        raise RuntimeError("No primitive element")


def mat_mul_mod(A: List[List[int]], B: List[List[int]], p: int) -> List[List[int]]:
    r, m, c = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) % p for j in range(c)] for i in range(r)]


def mat_T(A: List[List[int]]) -> List[List[int]]:
    if not A:
        return []
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_inv_mod(A: List[List[int]], p: int) -> List[List[int]]:
    n = len(A)
    M = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(A)]
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] % p != 0), None)
        assert piv is not None, "matrix not invertible"
        M[col], M[piv] = M[piv], M[col]
        inv_pv = pow(M[col][col], p - 2, p)
        M[col] = [(x * inv_pv) % p for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [(M[r][j] - fac * M[col][j]) % p for j in range(2 * n)]
    return [row[n:] for row in M]


def kron_mod(A: List[List[int]], B: List[List[int]], p: int) -> List[List[int]]:
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = [[0] * (ca * cb) for _ in range(ra * rb)]
    for i in range(ra):
        for j in range(ca):
            aij = A[i][j]
            if aij == 0:
                continue
            for u in range(rb):
                for v in range(cb):
                    out[i * rb + u][j * cb + v] = (aij * B[u][v]) % p
    return out


# ---------------------------------------------------------------------------
# Check 1 (lem:signs): Koszul-signed s-dimensional complex and local-view bicomplex
# ---------------------------------------------------------------------------

def incidence_sign(I_f: Tuple[int, ...], i_new: int, end_bit: int, drop_koszul: bool = False) -> int:
    """Standard cubical incidence sign eps(f, f') = (-1)^{pos_{I(f')}(i_new)} * sigma_end(v_i, e_i).

    end_bit = 0 for v_- (tail, -1), 1 for v_+ (head, +1).
    """
    sigma = -1 if end_bit == 0 else 1
    if drop_koszul:
        return sigma
    pos = sum(1 for j in I_f if j < i_new)
    return (-1) ** pos * sigma


def check_koszul_cubical_and_local_views(p: int, s: int, drop_koszul: bool = False) -> None:
    """Check delta^2 = 0, Delta_j^2 = 0, partial_L^2 = 0, partial_L Delta_j = Delta_{j-1} partial_L,
    Delta_s E = E delta_h^perp, partial_L E = 0, the sign in Dinur-Lin-Vidick Claim 8.8, and the
    shift sign eta_f(u), on a product of s graphs with vertex-dependent local codes over F_p.
    """
    # Part 1a: Full s-cube incidence diamond identity for every 2-step face interval f < f1, f2 < f''
    for d in range(s - 1):
        for I_f in itertools.combinations(range(s), d):
            inactive = [i for i in range(s) if i not in I_f]
            for i, j in itertools.combinations(inactive, 2):
                for b_i in (0, 1):
                    for b_j in (0, 1):
                        I_f1 = tuple(sorted(I_f + (i,)))
                        I_f2 = tuple(sorted(I_f + (j,)))
                        s1 = incidence_sign(I_f, i, b_i, drop_koszul) * incidence_sign(I_f1, j, b_j, drop_koszul)
                        s2 = incidence_sign(I_f, j, b_j, drop_koszul) * incidence_sign(I_f2, i, b_i, drop_koszul)
                        assert (s1 + s2) % p == 0, (
                            f"Diamond identity failed for p={p}, s={s}, I_f={I_f}, ({i},{j}): {s1}+{s2}"
                        )

    # Part 1b: s-dimensional product complex of 2-vertex, 2-edge graphs with distinct
    # vertex-dependent local code maps h_{i,v}^T : F_p^k -> F_p^n (n = 2, k = 1).
    rng = random.Random(1000 * p + 17 * s)
    n, k = 2, 1
    # For each direction i, vertex v in {0, 1} has a nonzero 1x2 generator row h_{i,v} and a
    # 1x2 parity-check row h_{i,v}^perp with h_{i,v} (h_{i,v}^perp)^T = 0 mod p.
    def make_pair(seed_idx: int) -> Tuple[List[List[int]], List[List[int]]]:
        # [1, a] and [-a, 1] over F_p (a in 1..p-1)
        a = 1 + (seed_idx % (p - 1))
        h = [[1, a]]           # k x n (1 x 2), h^T : F_p^1 -> F_p^2 embeds C
        hperp = [[(-a) % p, 1]]  # (n-k) x n (1 x 2), hperp^T embeds C^perp
        assert mat_mul_mod(h, mat_T(hperp), p) == [[0]]
        return h, hperp

    h_maps: List[List[List[List[int]]]] = []
    hp_maps: List[List[List[List[int]]]] = []
    for i in range(s):
        hm0, hpm0 = make_pair(i + 0)
        hm1, hpm1 = make_pair(i + 1)
        h_maps.append([hm0, hm1])
        hp_maps.append([hpm0, hpm1])

    # A face f is a tuple of length s: entry 0 or 1 for vertex (v_- or v_+) or ('e', c) for edge color c in 0..n-1.
    def faces_of_dim(dim: int) -> List[Tuple]:
        res = []
        for I_f in itertools.combinations(range(s), dim):
            slots = [[('e', c) for c in range(n)] if i in I_f else [0, 1] for i in range(s)]
            res.extend(itertools.product(*slots))
        return res

    def I_of(f: Tuple) -> Tuple[int, ...]:
        return tuple(i for i, x in enumerate(f) if isinstance(x, tuple))

    def stalk_dim(f: Tuple, dim_one: int) -> int:
        return dim_one ** (s - len(I_of(f)))

    def res_map(f: Tuple, f_up: Tuple, maps_list) -> Tuple[int, List[List[int]]]:
        """Return (eps(f, f_up), matrix) for immediate coface f < f_up."""
        diff = [i for i in range(s) if f[i] != f_up[i]]
        assert len(diff) == 1
        i_act = diff[0]
        v_bit = f[i_act]
        c = f_up[i_act][1]
        I_f = I_of(f)
        eps = incidence_sign(I_f, i_act, v_bit, drop_koszul)
        # Tensor product over i not in I_f of (I_dim for i != i_act, row/col eval at c for i == i_act)
        mat = [[1]]
        for i in range(s):
            if i in I_f:
                continue
            if i == i_act:
                hT = mat_T(maps_list[i][v_bit])  # n x d
                sub = [[hT[c][col] for col in range(len(hT[0]))]]  # 1 x d
            else:
                d = len(maps_list[i][f[i]])
                sub = [[1 if a == b else 0 for b in range(d)] for a in range(d)]
            mat = kron_mod(mat, sub, p)
        return eps, mat

    def immediate_cofaces(f: Tuple) -> List[Tuple]:
        out = []
        for i in range(s):
            if not isinstance(f[i], tuple):
                for c in range(n):
                    nf = list(f)
                    nf[i] = ('e', c)
                    out.append(tuple(nf))
        return out

    def immediate_faces(f: Tuple) -> List[Tuple]:
        out = []
        for i in range(s):
            if isinstance(f[i], tuple):
                for vb in (0, 1):
                    nf = list(f)
                    nf[i] = vb
                    out.append(tuple(nf))
        return out

    # Check delta^2 = 0 in all degrees on BOTH primal (h_maps) and dual (hp_maps)
    for maps_list in (h_maps, hp_maps):
        for dim in range(s - 1):
            for f in faces_of_dim(dim):
                d_in = len(maps_list[0][0]) ** (s - dim)
                for vec_idx in range(d_in):
                    v = [1 if t == vec_idx else 0 for t in range(d_in)]
                    # apply delta twice
                    d1: Dict[Tuple, List[int]] = {}
                    for f1 in immediate_cofaces(f):
                        eps, M = res_map(f, f1, maps_list)
                        acc = d1.setdefault(f1, [0] * len(M))
                        for r_idx, row in enumerate(M):
                            acc[r_idx] = (acc[r_idx] + eps * sum(row[c_idx] * v[c_idx] for c_idx in range(len(v)))) % p
                    d2: Dict[Tuple, List[int]] = {}
                    for f1, w in d1.items():
                        for f2 in immediate_cofaces(f1):
                            eps, M = res_map(f1, f2, maps_list)
                            acc = d2.setdefault(f2, [0] * len(M))
                            for r_idx, row in enumerate(M):
                                acc[r_idx] = (acc[r_idx] + eps * sum(row[c_idx] * w[c_idx] for c_idx in range(len(w)))) % p
                    for f2, w2 in d2.items():
                        assert all(x % p == 0 for x in w2), f"delta^2 != 0 at {f} -> {f2}: {w2}"

    # Part 1c: Local-view bicomplex T^{q, j} (0 <= q <= j <= s)
    # Test random vectors y in T^{q, j} for partial_L^2 = 0, Delta_j^2 = 0, partial_L Delta_j = Delta_{j-1} partial_L
    def upper_star(f: Tuple, j: int) -> List[Tuple]:
        I_f = I_of(f)
        rem = [i for i in range(s) if i not in I_f]
        need = j - len(I_f)
        if need < 0:
            return []
        res = []
        for add in itertools.combinations(rem, need):
            slots = [
                [f[i]] if i in I_f else ([('e', c) for c in range(n)] if i in add else [f[i]])
                for i in range(s)
            ]
            res.extend(itertools.product(*slots))
        return res

    def apply_partial_L(y: Dict[Tuple, Dict[Tuple, List[int]]], q: int, j: int) -> Dict[Tuple, Dict[Tuple, List[int]]]:
        out: Dict[Tuple, Dict[Tuple, List[int]]] = {}
        if j <= q:
            return out
        for f, view in y.items():
            ov: Dict[Tuple, List[int]] = {}
            for w, vec in view.items():
                for u in immediate_faces(w):
                    if not all(u[i] == f[i] for i in range(s) if isinstance(f[i], tuple)):
                        continue
                    # Check f <= u
                    if any((not isinstance(f[i], tuple)) and (not isinstance(u[i], tuple)) and f[i] != u[i] for i in range(s)):
                        continue
                    eps, M = res_map(u, w, h_maps)
                    MT = mat_T(M)
                    acc = ov.setdefault(u, [0] * len(MT))
                    for r_idx, row in enumerate(MT):
                        acc[r_idx] = (acc[r_idx] + eps * sum(row[c_idx] * vec[c_idx] for c_idx in range(len(vec)))) % p
            out[f] = ov
        return out

    def apply_Delta(y: Dict[Tuple, Dict[Tuple, List[int]]], q: int, j: int) -> Dict[Tuple, Dict[Tuple, List[int]]]:
        out: Dict[Tuple, Dict[Tuple, List[int]]] = {}
        if q >= j:
            return out
        for fp in faces_of_dim(q + 1):
            ov: Dict[Tuple, List[int]] = {}
            for f in immediate_faces(fp):
                if f not in y:
                    continue
                eps = incidence_sign(I_of(f), [i for i in range(s) if f[i] != fp[i]][0], f[[i for i in range(s) if f[i] != fp[i]][0]], drop_koszul)
                for u in upper_star(fp, j):
                    vec = y[f].get(u)
                    if vec is None:
                        continue
                    acc = ov.setdefault(u, [0] * len(vec))
                    for idx in range(len(vec)):
                        acc[idx] = (acc[idx] + eps * vec[idx]) % p
            out[fp] = ov
        return out

    def dicts_equal(a: Dict, b: Dict) -> bool:
        keys = set(a.keys()) | set(b.keys())
        for f in keys:
            va, vb = a.get(f, {}), b.get(f, {})
            for u in set(va.keys()) | set(vb.keys()):
                xa = va.get(u, [0] * len(vb.get(u, [])))
                xb = vb.get(u, [0] * len(va.get(u, [])))
                if any((t1 - t2) % p != 0 for t1, t2 in zip(xa, xb)):
                    return False
        return True

    def dict_is_zero(a: Dict) -> bool:
        return all(all(x % p == 0 for x in vec) for view in a.values() for vec in view.values())

    def combine(a: Dict, b: Dict, sgn: int) -> Dict:
        """Entrywise a + sgn * b of two elements of the same T^{q, j}."""
        out: Dict[Tuple, Dict[Tuple, List[int]]] = {}
        for f in set(a.keys()) | set(b.keys()):
            va, vb = a.get(f, {}), b.get(f, {})
            ov: Dict[Tuple, List[int]] = {}
            for u in set(va.keys()) | set(vb.keys()):
                xa = va.get(u, [0] * len(vb.get(u, [])))
                xb = vb.get(u, [0] * len(va.get(u, [])))
                ov[u] = [(t1 + sgn * t2) % p for t1, t2 in zip(xa, xb)]
            out[f] = ov
        return out

    # Pairs (q, j) tested: (0, 3), (1, 3), (0, 2) for s = 3 and (0, 4), (1, 4) for s = 4
    test_pairs = [(0, 3), (1, 3), (0, 2)] if s == 3 else [(0, 4), (1, 4)]
    for q, j in test_pairs:
        y: Dict[Tuple, Dict[Tuple, List[int]]] = {}
        for f in faces_of_dim(q):
            dim_u = stalk_dim(tuple(0 for _ in range(s - j)) + (('e', 0),) * j, k)
            y[f] = {u: [rng.randrange(p) for _ in range(dim_u)] for u in upper_star(f, j)}
        lhs = apply_partial_L(apply_Delta(y, q, j), q + 1, j)
        rhs = apply_Delta(apply_partial_L(y, q, j), q, j - 1)
        assert dicts_equal(lhs, rhs), f"partial_L Delta != Delta partial_L for (p={p},s={s},q={q},j={j})"
        assert dict_is_zero(apply_partial_L(apply_partial_L(y, q, j), q, j - 1)), "partial_L^2 != 0"
        assert dict_is_zero(apply_Delta(apply_Delta(y, q, j), q + 1, j)), "Delta^2 != 0"

    # Part 1d: Check E : C^q(Y; F^perp) -> T^{q, s} satisfies partial_L E = 0 and Delta_s E = E delta^perp
    for q in range(s):
        x_dual: Dict[Tuple, List[int]] = {
            f: [rng.randrange(p) for _ in range(n - k)] * (1 if (s - q) == 1 else (n - k) ** (s - q - 1))
            for f in faces_of_dim(q)
        }
        # Build E(x_dual) in T^{q, s}: E_f = tensor_{i not in I(f)} (h_{i, v_i}^perp)^T
        Ex: Dict[Tuple, Dict[Tuple, List[int]]] = {}
        for f, vec in x_dual.items():
            I_f = I_of(f)
            mat = [[1]]
            for i in range(s):
                if i not in I_f:
                    mat = kron_mod(mat, mat_T(hp_maps[i][f[i]]), p)
            # eval mat @ vec into upper_star(f, s)
            ov: Dict[Tuple, List[int]] = {}
            rem = [i for i in range(s) if i not in I_f]
            for row_idx, colors in enumerate(itertools.product(range(n), repeat=len(rem))):
                u = list(f)
                for idx_r, i in enumerate(rem):
                    u[i] = ('e', colors[idx_r])
                val = sum(mat[row_idx][c_idx] * vec[c_idx] for c_idx in range(len(vec))) % p
                ov[tuple(u)] = [val]
            Ex[f] = ov
        assert dict_is_zero(apply_partial_L(Ex, q, s)), f"partial_L E != 0 for p={p}, s={s}, q={q}"
        # Compute E(delta^perp x_dual)
        dx: Dict[Tuple, List[int]] = {}
        for f, vec in x_dual.items():
            for fp in immediate_cofaces(f):
                eps, M = res_map(f, fp, hp_maps)
                acc = dx.setdefault(fp, [0] * len(M))
                for r_idx, row in enumerate(M):
                    acc[r_idx] = (acc[r_idx] + eps * sum(row[c_idx] * vec[c_idx] for c_idx in range(len(vec)))) % p
        Edx: Dict[Tuple, Dict[Tuple, List[int]]] = {}
        for fp, vec in dx.items():
            I_fp = I_of(fp)
            mat = [[1]]
            for i in range(s):
                if i not in I_fp:
                    mat = kron_mod(mat, mat_T(hp_maps[i][fp[i]]), p)
            ov = {}
            rem = [i for i in range(s) if i not in I_fp]
            for row_idx, colors in enumerate(itertools.product(range(n), repeat=len(rem))):
                u = list(fp)
                for idx_r, i in enumerate(rem):
                    u[i] = ('e', colors[idx_r])
                val = sum(mat[row_idx][c_idx] * vec[c_idx] for c_idx in range(len(vec))) % p
                ov[tuple(u)] = [val]
            Edx[fp] = ov
        assert dicts_equal(apply_Delta(Ex, q, s), Edx), f"Delta_s E != E delta^perp for p={p}, s={s}, q={q}"
        # Sign in Dinur-Lin-Vidick Claim 8.8 (w = x_dual here). y_ker is a nonzero element of
        # ker Delta_s built without E: the local views y_f(u) = g(u) of a random global cochain g
        # on the s-faces. Then z := E(w) + y_ker satisfies Delta_s(z) = E(delta^perp w); the
        # correction z - E(w) is a Delta_s-cocycle, while z + E(w) has image 2 E(delta^perp w),
        # which is nonzero for odd p whenever E(delta^perp w) != 0.
        top_faces = faces_of_dim(s)
        g_top = {u: rng.randrange(p) for u in top_faces}
        g_top[top_faces[0]] = 1 + rng.randrange(p - 1)
        y_ker = {f: {u: [g_top[u]] for u in upper_star(f, s)} for f in faces_of_dim(q)}
        assert not dict_is_zero(y_ker)
        assert dict_is_zero(apply_Delta(y_ker, q, s)), f"global local views not in ker Delta_s (p={p}, s={s}, q={q})"
        z = combine(Ex, y_ker, 1)
        assert dicts_equal(apply_Delta(z, q, s), Edx)
        assert dict_is_zero(apply_Delta(combine(z, Ex, -1), q, s))
        if p >= 3 and not dict_is_zero(Edx):
            image_plus = apply_Delta(combine(z, Ex, 1), q, s)
            assert not dict_is_zero(image_plus), "z + E(w) must not be a cocycle for odd p"
            assert dicts_equal(image_plus, combine(Edx, Edx, 1))

    # Part 1e: the shift sign eta_f(u) turns eps(u, w) on L_*(f) into the Koszul tensor differential
    for q in range(1, s):
        for I_f in itertools.combinations(range(s), q):
            rem = [i for i in range(s) if i not in I_f]
            for m_len in range(len(rem)):
                for add in itertools.combinations(rem, m_len):
                    I_u = tuple(sorted(I_f + add))
                    inv_u = sum(1 for a in I_f for b in add if a < b)
                    eta_u = (-1) ** inv_u
                    for i_new in rem:
                        if i_new in add:
                            continue
                        add_w = tuple(sorted(add + (i_new,)))
                        inv_w = sum(1 for a in I_f for b in add_w if a < b)
                        eta_w = (-1) ** inv_w
                        for v_bit in (0, 1):
                            lhs = (eta_w * eta_u) * incidence_sign(I_u, i_new, v_bit, drop_koszul)
                            kosz_rem = (-1) ** sum(1 for b in add if b < i_new) * (-1 if v_bit == 0 else 1)
                            assert (lhs - kosz_rem) % p == 0, "eta_f shift sign mismatch"


# ---------------------------------------------------------------------------
# Check 2 (lem:signs): Koszul cup product, graded Leibniz rule, associativity, staircase sign +1
# ---------------------------------------------------------------------------

def graph_cup(a_deg: int, a_val, b_deg: int, b_val, p: int):
    """Cup product on a single oriented edge e: v_- (0) -> v_+ (1).
    Degree 0 values are tuples (val_v0, val_v1); degree 1 values are scalars (val_e).
    """
    if a_deg == 0 and b_deg == 0:
        return 0, ((a_val[0] * b_val[0]) % p, (a_val[1] * b_val[1]) % p)
    if a_deg == 0 and b_deg == 1:
        return 1, (a_val[0] * b_val) % p
    if a_deg == 1 and b_deg == 0:
        return 1, (a_val * b_val[1]) % p
    return 2, 0


def graph_delta(deg: int, val, p: int):
    if deg == 0:
        return 1, (val[1] - val[0]) % p
    return 2, 0


def cube_cup(a: Dict[Tuple[int, ...], int], b: Dict[Tuple[int, ...], int],
             p_vec: Tuple[int, ...], q_vec: Tuple[int, ...], p: int,
             drop_koszul: bool = False) -> Dict[Tuple[int, ...], int]:
    """External tensor cup product of a pure face-degree-p_vec cochain with q_vec cochain on [0,1]^s.
    Each face is indexed by a tuple in {0, 1, 2}^s where 0=v_-, 1=v_+, 2=edge.
    """
    s = len(p_vec)
    # Disjoint active sets required (otherwise graph 1 \smile 1 = 0)
    if any(p_vec[i] == 1 and q_vec[i] == 1 for i in range(s)):
        return {}
    # Koszul sign: sum_{i > j} p_vec[i] * q_vec[j]
    sign = 1 if drop_koszul else (-1) ** sum(p_vec[i] * q_vec[j] for i in range(s) for j in range(i))
    out: Dict[Tuple[int, ...], int] = {}
    r_vec = tuple(p_vec[i] + q_vec[i] for i in range(s))
    slots = [[2] if r_vec[i] == 1 else [0, 1] for i in range(s)]
    for face in itertools.product(*slots):
        fa = []
        fb = []
        for i in range(s):
            if p_vec[i] == 1 and q_vec[i] == 0:
                fa.append(2)
                fb.append(1)  # back vertex v_+
            elif p_vec[i] == 0 and q_vec[i] == 1:
                fa.append(0)  # front vertex v_-
                fb.append(2)
            else:
                fa.append(face[i])
                fb.append(face[i])
        val = (sign * a.get(tuple(fa), 0) * b.get(tuple(fb), 0)) % p
        out[face] = val
    return out


def cube_delta(a: Dict[Tuple[int, ...], int], p_vec: Tuple[int, ...], p: int) -> List[Tuple[Tuple[int, ...], Dict[Tuple[int, ...], int]]]:
    s = len(p_vec)
    res = []
    for i in range(s):
        if p_vec[i] == 1:
            continue
        r_vec = list(p_vec)
        r_vec[i] = 1
        r_tup = tuple(r_vec)
        sign = (-1) ** sum(p_vec[:i])
        slots = [[2] if r_tup[j] == 1 else [0, 1] for j in range(s)]
        d: Dict[Tuple[int, ...], int] = {}
        for face in itertools.product(*slots):
            f_plus = list(face); f_plus[i] = 1
            f_minus = list(face); f_minus[i] = 0
            d[face] = (sign * (a.get(tuple(f_plus), 0) - a.get(tuple(f_minus), 0))) % p
        res.append((r_tup, d))
    return res


def check_koszul_cup_leibniz(p: int, s: int, drop_koszul: bool = False) -> None:
    rng = random.Random(2000 * p + 31 * s)

    # 2a. Graph cup product Leibniz & associativity
    for _ in range(10):
        a0 = (rng.randrange(p), rng.randrange(p))
        b0 = (rng.randrange(p), rng.randrange(p))
        c0 = (rng.randrange(p), rng.randrange(p))
        a1, b1, c1 = rng.randrange(p), rng.randrange(p), rng.randrange(p)
        # Leibniz (0, 0)
        lhs = graph_delta(*graph_cup(0, a0, 0, b0, p), p)[1]
        t1 = graph_cup(*graph_delta(0, a0, p), 0, b0, p)[1]
        t2 = graph_cup(0, a0, *graph_delta(0, b0, p), p)[1]
        assert (lhs - (t1 + t2)) % p == 0
        # Associativity for all triples summing <= 1
        for da, va in ((0, a0), (1, a1)):
            for db, vb in ((0, b0), (1, b1)):
                for dc, vc in ((0, c0), (1, c1)):
                    if da + db + dc <= 1:
                        l = graph_cup(*graph_cup(da, va, db, vb, p), dc, vc, p)
                        r = graph_cup(da, va, *graph_cup(db, vb, dc, vc, p), p)
                        assert l == r

    # 2b. Full graded Leibniz rule for ALL pairs (p_vec, q_vec) on [0, 1]^s
    for p_vec in itertools.product((0, 1), repeat=s):
        for q_vec in itertools.product((0, 1), repeat=s):
            if sum(p_vec) + sum(q_vec) >= s:
                continue
            slots_p = [[2] if p_vec[i] == 1 else [0, 1] for i in range(s)]
            slots_q = [[2] if q_vec[i] == 1 else [0, 1] for i in range(s)]
            a = {f: rng.randrange(p) for f in itertools.product(*slots_p)}
            b = {f: rng.randrange(p) for f in itertools.product(*slots_q)}
            acc_lhs: Dict[Tuple[int, ...], Dict[Tuple[int, ...], int]] = {}
            acc_rhs: Dict[Tuple[int, ...], Dict[Tuple[int, ...], int]] = {}

            def add_to(store, r_tup, d):
                if not d:
                    return
                cur = store.setdefault(r_tup, {})
                for k, v in d.items():
                    cur[k] = (cur.get(k, 0) + v) % p

            ab = cube_cup(a, b, p_vec, q_vec, p, drop_koszul)
            if ab:
                for r_tup, d in cube_delta(ab, tuple(p_vec[i] + q_vec[i] for i in range(s)), p):
                    add_to(acc_lhs, r_tup, d)
            for p_next, da in cube_delta(a, p_vec, p):
                add_to(acc_rhs, tuple(p_next[i] + q_vec[i] for i in range(s)), cube_cup(da, b, p_next, q_vec, p, drop_koszul))
            sgn_a = (-1) ** sum(p_vec)
            for q_next, db in cube_delta(b, q_vec, p):
                d = cube_cup(a, db, p_vec, q_next, p, drop_koszul)
                d = {k: (sgn_a * v) % p for k, v in d.items()}
                add_to(acc_rhs, tuple(p_vec[i] + q_next[i] for i in range(s)), d)

            all_r = set(acc_lhs.keys()) | set(acc_rhs.keys())
            for r_tup in all_r:
                dl = acc_lhs.get(r_tup, {})
                dr = acc_rhs.get(r_tup, {})
                for face in set(dl.keys()) | set(dr.keys()):
                    assert (dl.get(face, 0) - dr.get(face, 0)) % p == 0, (
                        f"Graded Leibniz failed for p={p}, s={s}, p_vec={p_vec}, q_vec={q_vec}, r={r_tup}"
                    )

    # 2c. The staircase product phi_1 cup ... cup phi_s has sign +1
    g_vals = [rng.randrange(1, p) for _ in range(s)]
    phis = []
    pvecs = []
    for h in range(s):
        pv = tuple(1 if i == h else 0 for i in range(s))
        slots = [[2] if i == h else [0, 1] for i in range(s)]
        coch = {f: g_vals[h] for f in itertools.product(*slots)}
        phis.append(coch)
        pvecs.append(pv)
    cur = phis[0]
    cur_pv = pvecs[0]
    for h in range(1, s):
        cur = cube_cup(cur, phis[h], cur_pv, pvecs[h], p, drop_koszul)
        cur_pv = tuple(cur_pv[i] + pvecs[h][i] for i in range(s))
    expected = 1
    for gv in g_vals:
        expected = (expected * gv) % p
    assert cur[(2,) * s] == expected, f"Staircase sign mismatch: got {cur[(2,)*s]}, expected {expected}"

    # 2d. Lambda o delta^{s-1} = 0 on a product of s directed 2-cycles. In each factor the
    # vertices are 0, 1, edge 0 runs 0 -> 1 and edge 1 runs 1 -> 0; lambda_i = (l_i, l_i) on the
    # two edges annihilates the image of delta^0. Faces are tuples of cells ('v', b) or ('e', c).
    def head_tail(c: int) -> Tuple[int, int]:
        return (1, 0) if c == 0 else (0, 1)

    def lambda_of_delta(cochain: Dict[Tuple, int], lam_pairs: List[Tuple[int, int]]) -> int:
        total = 0
        for edges in itertools.product((0, 1), repeat=s):
            weight = math.prod(lam_pairs[i][edges[i]] for i in range(s))
            val = 0
            for i0 in range(s):
                hd, tl = head_tail(edges[i0])
                sign = (-1) ** i0  # i0 degree-one factors precede factor i0
                f_head = tuple(('v', hd) if i == i0 else ('e', edges[i]) for i in range(s))
                f_tail = tuple(('v', tl) if i == i0 else ('e', edges[i]) for i in range(s))
                val += sign * (cochain.get(f_head, 0) - cochain.get(f_tail, 0))
            total += weight * val
        return total % p

    codim1_faces = [
        tuple(('v', b) if i == i0 else ('e', rest[i - (1 if i > i0 else 0)]) for i in range(s))
        for i0 in range(s) for b in (0, 1) for rest in itertools.product((0, 1), repeat=s - 1)
    ]
    lam_vals = [rng.randrange(1, p) for _ in range(s)]
    for _ in range(5):
        c_rand = {f: rng.randrange(p) for f in codim1_faces}
        assert lambda_of_delta(c_rand, [(l, l) for l in lam_vals]) == 0, "Lambda o delta != 0"
    if p >= 3:
        # Control: lambda_0 = (1, 2) does not annihilate im(delta^0); on the indicator of
        # vertex 1 in factor 0 the same functional equals -prod_{i >= 1} 2 l_i != 0 mod p.
        c_ind = {f: 1 for f in codim1_faces if f[0] == ('v', 1)}
        bad = [(1, 2)] + [(l, l) for l in lam_vals[1:]]
        expected_bad = (-math.prod(2 * l for l in lam_vals[1:])) % p
        assert lambda_of_delta(c_ind, bad) == expected_bad != 0


# ---------------------------------------------------------------------------
# Check 3 (lem:fourier): group algebra F[H], Fourier idempotents with Q^{-1}, Q = (-1)^t mod p
# ---------------------------------------------------------------------------

def check_fourier_and_balanced_product(p: int, d: int, t: int, s_list: Sequence[int], wrong_Q_inv: bool = False) -> None:
    F = GF(p, d)
    M = F.q - 1
    assert math.gcd(p, M) == 1
    Q = M ** t
    Q_mod_p = Q % p
    assert Q_mod_p == ((-1) ** t) % p
    gen = F.primitive_element()
    H = list(itertools.product(range(M), repeat=t))
    assert len(H) == Q

    def chi(alpha: Tuple[int, ...], x: Tuple[int, ...]) -> Tuple[int, ...]:
        exp = sum(a * xi for a, xi in zip(alpha, x)) % M
        return F.pow(gen, exp)

    def add_H(x, y):
        return tuple((a + b) % M for a, b in zip(x, y))

    def conv(u: Dict, v: Dict) -> Dict:
        out = {x: F.zero for x in H}
        for x in H:
            ux = u[x]
            if ux == F.zero:
                continue
            for y in H:
                xy = add_H(x, y)
                out[xy] = F.add(out[xy], F.mul(ux, v[y]))
        return out

    Q_inv = F.one if wrong_Q_inv else F.inv(F.scalar(Q_mod_p))
    # Construct idempotents e_alpha = Q^{-1} sum_x chi_alpha(x)^{-1} [x]
    idems = {}
    for alpha in H:
        idems[alpha] = {x: F.mul(Q_inv, chi(alpha, tuple((-xi) % M for xi in x))) for x in H}

    # Check resolution of identity sum_alpha e_alpha = [0]
    zero_H = (0,) * t
    for x in H:
        s_val = F.zero
        for alpha in H:
            s_val = F.add(s_val, idems[alpha][x])
        assert s_val == (F.one if x == zero_H else F.zero), "sum e_alpha != 1_R"

    # Check orthogonality and idempotency e_alpha * e_beta = delta_{alpha, beta} e_alpha
    sample = H[:min(len(H), 6)]
    for a in sample:
        for b in sample:
            ab = conv(idems[a], idems[b])
            expected = idems[a] if a == b else {x: F.zero for x in H}
            assert ab == expected, f"e_a e_b mismatch for p={p}, d={d}, t={t}, a={a}, b={b}"

    # Check [g] e_alpha = chi_alpha(g) e_alpha and [chi_alpha]^s = Q^{s-1} [chi_alpha]
    for a in sample[:3]:
        g = H[1]
        g_vec = {x: (F.one if x == g else F.zero) for x in H}
        lhs = conv(g_vec, idems[a])
        rhs = {x: F.mul(chi(a, g), idems[a][x]) for x in H}
        assert lhs == rhs
        chi_arr = {x: chi(a, x) for x in H}
        for s in s_list:
            pw = chi_arr
            for _ in range(s - 1):
                pw = conv(pw, chi_arr)
            K_mod = F.scalar((Q ** (s - 1)) % p)
            assert K_mod in (F.one, F.neg(F.one))
            expected_pw = {x: F.mul(K_mod, chi_arr[x]) for x in H}
            assert pw == expected_pw, f"[chi_a]^{s} != Q^{s-1} [chi_a]"


# ---------------------------------------------------------------------------
# Check 4 (lem:trace, cor:distill): trace-dual bases, C^{s-1}Z_p^c expansion, CCZ_3 stabilizers
# ---------------------------------------------------------------------------

def check_trace_dual_and_phase_expansion(p: int, d: int, s_list: Sequence[int]) -> None:
    F = GF(p, d)
    # Standard power basis theta_i = U^i
    theta = [tuple(1 if j == i else 0 for j in range(d)) for i in range(d)]
    G_mat = [[F.trace(F.mul(theta[i], theta[j])) for j in range(d)] for i in range(d)]
    G_inv = mat_inv_mod(G_mat, p)
    theta_star = []
    for j in range(d):
        el = F.zero
        for i in range(d):
            el = F.add(el, F.mul(F.scalar(G_inv[i][j]), theta[i]))
        theta_star.append(el)
    for i in range(d):
        for j in range(d):
            assert F.trace(F.mul(theta[i], theta_star[j])) == (1 if i == j else 0)

    # gamma_tr with Tr(gamma_tr) = 1; for p in {3, 5} and d = 2, Tr(1) = 2, so gamma_tr != 1
    gamma_tr = next(el for el in F.elements() if F.trace(el) == 1)
    if p in (3, 5) and d == 2:
        assert F.trace(F.one) == 2 % p != 1

    def phi(a):
        return F.trace(F.mul(gamma_tr, a))

    for a in range(p):
        assert phi(F.scalar(a)) == a

    rng = random.Random(3000 * p + d)
    els = F.elements()
    for s in s_list:
        for _ in range(15):
            c = rng.choice(els)
            xs = [rng.choice(els) for _ in range(s)]
            prod = c
            for x in xs:
                prod = F.mul(prod, x)
            lhs = phi(prod)
            rhs = 0
            for idxs in itertools.product(range(d), repeat=s):
                m_el = c
                coef_x = 1
                for h in range(s):
                    m_el = F.mul(m_el, theta[idxs[h]])
                    coef_x = (coef_x * xs[h][idxs[h]]) % p
                rhs = (rhs + phi(m_el) * coef_x) % p
            assert lhs == rhs, "Trace phase expansion mismatch"


def check_qutrit_ccz_twirling_eigenbasis() -> None:
    """cor:distill for p = 3: S_1 = X_1 CZ_{2,3}, S_2 = X_2 CZ_{1,3}, S_3 = X_3 CZ_{1,2}
    commute, have order 3, and separate all 27 states Z_1^{z1} Z_2^{z2} Z_3^{z3} |CCZ_3>.
    A state on F_3^3 is stored by its phase exponents mod 3 (amplitude 3^{-3/2} omega_3^{phase[x]}).
    """
    pts = list(itertools.product(range(3), repeat=3))
    # Phase exponents of Z^z |CCZ_3>
    def state_phase(z: Tuple[int, int, int]) -> Dict[Tuple[int, int, int], int]:
        return {x: (x[0] * x[1] * x[2] + sum(z[i] * x[i] for i in range(3))) % 3 for x in pts}

    def apply_S(i: int, ph: Dict[Tuple[int, int, int], int]) -> Dict[Tuple[int, int, int], int]:
        # S_i = X_i CZ_{j,k}: maps |x> -> omega_3^{+x_j x_k} |x + e_i>
        # So amplitude at y comes from x = y - e_i, picking up phase +y_j y_k mod 3.
        j, k = [t for t in range(3) if t != i]
        out = {}
        for y in pts:
            x = tuple((y[t] - (1 if t == i else 0)) % 3 for t in range(3))
            out[y] = (ph[x] + y[j] * y[k]) % 3
        return out

    # Pairwise commutativity S_i S_j = S_j S_i and S_i^3 = I on the 27 states Z^z |CCZ_3>,
    # which form an orthogonal basis
    for z0 in pts:
        base_ph = state_phase(z0)
        for i in range(3):
            p3 = apply_S(i, apply_S(i, apply_S(i, base_ph)))
            assert p3 == base_ph, f"S_{i}^3 != I"
            for j in range(i + 1, 3):
                assert apply_S(i, apply_S(j, base_ph)) == apply_S(j, apply_S(i, base_ph)), f"S_{i}, S_{j} do not commute"

    # Check eigenvalues S_i (Z^z |CCZ_3>) = omega_3^{-z_i} (Z^z |CCZ_3>)
    seen_chars = set()
    for z in pts:
        ph = state_phase(z)
        ev = []
        for i in range(3):
            ph2 = apply_S(i, ph)
            diff = {(ph2[y] - ph[y]) % 3 for y in pts}
            assert len(diff) == 1, f"Not an eigenstate for z={z}, i={i}: {diff}"
            e_val = next(iter(diff))
            assert e_val == (-z[i]) % 3, f"Expected {-z[i]%3}, got {e_val}"
            ev.append(e_val)
        seen_chars.add(tuple(ev))
    assert len(seen_chars) == 27

    # CCZ_3 teleportation with CX_{x_i -> a_i}^{-1} (a_i -> a_i - x_i) and the correction
    # phase(a = x + m) - m_1 x_2 x_3 - m_2 x_1 x_3 - m_3 x_1 x_2 - m_1 m_2 x_3 - m_1 m_3 x_2 - m_2 m_3 x_1 - m_1 m_2 m_3:
    # CZ_{j,k}^{-m_i} contributes -m_i x_j x_k, Z_k^{-m_i m_j} contributes -m_i m_j x_k, and -m_1 m_2 m_3 is global.
    for x in pts:
        for m in pts:
            a = tuple((x[t] + m[t]) % 3 for t in range(3))
            # After CX_{x_i -> a_i}^{-1}, outcome m = a - x leaves ancilla in m and phase a_1 a_2 a_3.
            ph_after = (
                a[0] * a[1] * a[2]
                - m[0] * x[1] * x[2] - m[1] * x[0] * x[2] - m[2] * x[0] * x[1]
                - m[1] * m[2] * x[0] - m[0] * m[2] * x[1] - m[0] * m[1] * x[2]
                - m[0] * m[1] * m[2]
            ) % 3
            assert ph_after == (x[0] * x[1] * x[2]) % 3
    # Expand prod_i (x_i + m_i) - prod_i x_i into monomials in x and m (coefficients counted over Z).
    # For s = 3 every monomial has x-degree <= 2, so the teleportation correction is a product of
    # CZ, Z and a global phase (Clifford). For s = 4 the monomial m1 x2 x3 x4 has x-degree 3.
    def correction_monomials(s: int) -> Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], int]:
        mons: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], int] = {}
        for pick in itertools.product((0, 1), repeat=s):  # 1 = take x_i, 0 = take m_i
            key = (tuple(pick), tuple(1 - b for b in pick))
            mons[key] = mons.get(key, 0) + 1
        mons[((1,) * s, (0,) * s)] -= 1
        return {key: c for key, c in mons.items() if c != 0}

    mons3 = correction_monomials(3)
    assert len(mons3) == 7 and max(sum(xe) for xe, _ in mons3) == 2
    mons4 = correction_monomials(4)
    assert mons4[((0, 1, 1, 1), (1, 0, 0, 0))] % 3 == 1
    assert max(sum(xe) for xe, _ in mons4) == 3


# ---------------------------------------------------------------------------
# Check 5: prop:occupancy, lem:frobenius, lem:moduli, lem:dlv constants, kappa_m(P)
# ---------------------------------------------------------------------------

def check_occupancy_condition(use_log3: bool = False) -> None:
    """prop:occupancy. Tan-Zhu's condition (39) uses log 3, but for odd p the modulus
    M = p^{fm} - 1 is even, so the union bound needs (2 D delta - 1) log 2 > 2 h(delta).

    At delta = 1/10: 2 h(delta) = (1/5) log(10^10 / 9^9). If 5 (2 D delta - 1) = k is an integer,
    then (2 D delta - 1) log b > 2 h(delta) iff b^k * 9^9 > 10^10. D = 8 gives k = 3, D = 10 gives k = 5.
    """
    delta = Fraction(1, 10)
    # 10 h(1/10) = log(delta^{-1} (1 - delta)^{-9}) and delta^{-1} (1 - delta)^{-9} = 10^10 / 9^9
    assert delta ** -1 * (1 - delta) ** -9 == Fraction(10 ** 10, 9 ** 9)

    def exponent(D: int) -> int:
        k = 5 * (2 * D * delta - 1)
        assert k.denominator == 1 and k > 0
        return int(k)

    def condition(D: int, b: int) -> bool:
        return b ** exponent(D) * 9 ** 9 > 10 ** 10

    assert exponent(8) == 3 and exponent(10) == 5
    assert 3 ** 3 * 9 ** 9 > 10 ** 10 > 2 ** 3 * 9 ** 9
    assert 2 ** 5 * 9 ** 9 > 10 ** 10
    if use_log3:
        # Mutation: accept D = 8 because the log 3 form of (39) holds, then require the same
        # conclusion for the divisor 2 of the even M. The second assertion must fail.
        assert condition(8, 3)
        assert condition(8, 2), "divisor 2 of an even M violates the condition at D = 8, delta = 1/10"
    else:
        assert condition(8, 3) and not condition(8, 2)
        # D = 10 satisfies the log 2 condition, hence the condition for every divisor b >= 2 of M
        assert condition(10, 2)
        for p in (3, 5, 7, 11):
            for fm in (1, 2, 3, 6):
                assert (p ** fm - 1) % 2 == 0


def check_frobenius_and_character_sum() -> None:
    # lem:frobenius for odd p: (c - a)^e = prod_j (c^{P^{j mod m_i}} - a^{P^j})^{e_j},
    # e = sum_j e_j P^j, c in the subfield K_i of order P^{m_i}
    for p in (3, 5):
        F = GF(p, 6)
        P = p
        m1, m2, m = 2, 3, 6
        # Subfields K_1 = {x : x^{P^2} = x} and K_2 = {x : x^{P^3} = x}
        els = F.elements()
        K1 = [x for x in els if F.pow(x, P ** m1) == x]
        K2 = [x for x in els if F.pow(x, P ** m2) == x]
        assert len(K1) == P ** m1 and len(K2) == P ** m2
        rng = random.Random(4000 * p)
        a = next(x for x in els if x not in K1 and x not in K2)
        for _ in range(10):
            e = rng.randrange(1, F.q - 1)
            digits = []
            tmp = e
            for _j in range(m):
                digits.append(tmp % P)
                tmp //= P
            for m_i, Ki in ((m1, K1), (m2, K2)):
                for c in Ki[:5]:
                    lhs = F.pow(F.sub(c, a), e)
                    rhs = F.one
                    for j, ej in enumerate(digits):
                        if ej == 0:
                            continue
                        term = F.sub(F.pow(c, P ** (j % m_i)), F.pow(a, P ** j))
                        rhs = F.mul(rhs, F.pow(term, ej))
                    assert lhs == rhs, f"Frobenius identity failed for p={p}, m_i={m_i}, e={e}"

    # Character-sum instance relevant to character selection (Tan-Zhu Lemma 3.34): K = F_3 inside
    # F = F_9, a in F_9 \ F_3, psi the quadratic character (trivial on F_3^*). The sum
    # sum_{c in K} psi(c - a) equals -1, within the bound |sum| <= sqrt(3), checked as sum^2 <= 3.
    F9 = GF(3, 2)
    gen = F9.primitive_element()
    K3 = [F9.scalar(c) for c in range(3)]
    a = next(x for x in F9.elements() if x not in K3)
    dlog = {}
    cur = F9.one
    for e in range(8):
        dlog[cur] = e
        cur = F9.mul(cur, gen)
    assert len(dlog) == 8
    # psi(gen^e) = (-1)^e; F_3^* = {gen^0, gen^4}, so psi is trivial on F_3^*
    assert dlog[F9.scalar(1)] == 0 and dlog[F9.scalar(2)] == 4
    total = sum((-1) ** dlog[F9.sub(c, a)] for c in K3)
    assert total == -1, f"expected character sum -1, got {total}"
    assert total * total <= 3


def primorial(s: int) -> int:
    """L_s = product of the primes < s."""
    L_s = 1
    for q in range(2, s):
        if all(q % d != 0 for d in range(2, q)):
            L_s *= q
    return L_s


def check_primorial_moduli() -> None:
    # lem:moduli: m_i = r + (i - 1) L_s with r = 1 mod L_s are pairwise coprime
    assert [primorial(s) for s in (3, 4, 5, 6)] == [2, 6, 6, 30]
    for s in (3, 4, 5, 6):
        L_s = primorial(s)
        for step in range(1, 6):
            r = 1 + step * L_s
            ms = [r + i * L_s for i in range(s)]
            for i in range(s):
                for j in range(i + 1, s):
                    assert math.gcd(ms[i], ms[j]) == 1, f"Not coprime: {ms}"
            # Parameter inequalities n/2 - u >= n / (2(2s+1)) and k >= n / (2s+2)
            n = (2 * s + 1) * (2 * s + 2) * 3
            k = n // (2 * s + 1)
            u = s * (k - 1) + 1
            assert Fraction(n, 2) - u >= Fraction(n, 2 * (2 * s + 1))
            assert k >= Fraction(n, 2 * s + 2)


def kappa_table() -> Dict[Tuple[int, int], int]:
    """Constants of doi:10.5281/zenodo.25461804, Corollary 3:
    kappa_1(P) = 2, kappa_2(P) = 2P + 3, kappa_m(P) = sum_{k=1}^{m-1} C(m-1, k-1) kappa_k(P) + 2(m-1).
    """
    out: Dict[Tuple[int, int], int] = {}
    for P in (2, 3, 4, 5):
        K = {1: 2, 2: 2 * P + 3}
        for m in (3, 4, 5):
            K[m] = sum(math.comb(m - 1, k - 1) * K[k] for k in range(1, m)) + 2 * (m - 1)
        for m, val in K.items():
            out[(P, m)] = val
    return out


def check_constants_and_kappa() -> None:
    # lem:dlv. Constants of the s = 3 distance argument (Tan-Zhu Proposition 5.3)
    assert 18 * 432 == 7776
    assert 12 * 36 == 432
    assert 216 // 6 == 36
    for s in (3, 4, 5, 6):
        # With |Y(j)| = 2^s |B(j)|: r_* |Y(j)| = (1/(2^s t^{s-1})) * (2^s |B(j)|) = |B(j)| / t^{s-1}
        b1_coeff = Fraction(s * 2 ** (s - 1))            # |B(1)| / (t^s n Q)
        bs1_coeff = Fraction(s * 2)                       # |B(s-1)| / (t^s n^{s-1} Q)
        n0_max_coeff = Fraction(s * 2 ** (s - 1))         # upper bound for N_0 / (t^s n^s Q)
        # mu_cosyst^B(1) >= A_{s,k} * b1_coeff * t Q / n^{s-1}
        # mu_syst^B(1)   >= (2 n s)^{-s} * A_{s,k} * bs1_coeff * t Q / n = A_{s,k} * bs1_coeff / (2s)^s * t Q / n^{s+1}
        cosyst_vs_n0 = b1_coeff / n0_max_coeff
        syst_vs_n0 = (bs1_coeff / Fraction((2 * s) ** s)) / n0_max_coeff
        common_factor = Fraction(1, (2 ** (2 * s - 2)) * (s ** s))
        assert syst_vs_n0 == common_factor and cosyst_vs_n0 >= common_factor
        if s == 3:
            assert (2 ** (2 * s - 2)) * (s ** s) == 432
            assert (2 * s) ** s == 6 ** 3
    # kappa_m(P) and the exact value rho = (1/s) (nu / kappa_s(P))^s with nu = 1/(2s+2)
    kp = kappa_table()
    assert kp[(2, 3)] == 20 and kp[(2, 4)] == 89 and kp[(2, 5)] == 514
    assert kp[(3, 3)] == 24 and kp[(3, 4)] == 107
    assert kp[(4, 3)] == 28 and kp[(5, 3)] == 32
    for P in (2, 3, 4, 5):
        for s in (3, 4):
            nu = Fraction(1, 2 * s + 2)
            rho = Fraction(1, s) * (nu / kp[(P, s)]) ** s
            assert rho > 0
            if (P, s) == (2, 3):
                assert rho == Fraction(1, 3 * 160 ** 3)
                # Ratio to the same expression with the constant K_3(2) = 23472 of the
                # Tan-Zhu product-expansion manuscript
                rho_old = Fraction(1, 3) * (nu / 23472) ** 3
                ratio = rho / rho_old
                assert ratio == Fraction(23472, 20) ** 3 == Fraction(202055332032, 125) == Fraction("1616442656.256")


def run_base_calibration() -> None:
    """Base case of Tan-Zhu: p = 2, s = 3."""
    check_koszul_cubical_and_local_views(p=2, s=3, drop_koszul=False)
    check_koszul_cup_leibniz(p=2, s=3, drop_koszul=False)
    check_fourier_and_balanced_product(p=2, d=2, t=1, s_list=(3,))  # F_4, Z/3Z
    check_trace_dual_and_phase_expansion(p=2, d=2, s_list=(3,))
    check_constants_and_kappa()
    print("base case p = 2, s = 3: lem:signs, lem:fourier, lem:trace and lem:dlv identities checked")


def run_full_suite() -> None:
    for p in (3, 5):
        for s in (3, 4):
            check_koszul_cubical_and_local_views(p=p, s=s)
    print("lem:signs: delta^2 = 0, local-view bicomplex identities and the Claim 8.8 sign checked for p in {3, 5}, s in {3, 4}")
    for p in (3, 5):
        for s in (3, 4):
            check_koszul_cup_leibniz(p=p, s=s)
    print("lem:signs: graded Leibniz rule, staircase sign +1 and Lambda o delta = 0 checked for p in {3, 5}, s in {3, 4}")
    check_fourier_and_balanced_product(p=3, d=2, t=1, s_list=(3, 4))  # F_9, M = 8, Q = -1 mod 3
    check_fourier_and_balanced_product(p=3, d=2, t=2, s_list=(3, 4))  # F_9, M = 8, Q = +1 mod 3
    check_fourier_and_balanced_product(p=5, d=1, t=1, s_list=(3, 4))  # F_5, M = 4, Q = -1 mod 5
    print("lem:fourier: idempotents with Q^{-1} and [chi]^s = Q^{s-1} [chi] checked over F_9 (t = 1, 2) and F_5 (t = 1), s in {3, 4}")
    check_trace_dual_and_phase_expansion(p=3, d=2, s_list=(3, 4))
    check_trace_dual_and_phase_expansion(p=5, d=2, s_list=(3, 4))
    print("lem:trace: trace-dual bases and phase expansion checked over F_9 and F_25, s in {3, 4}")
    check_qutrit_ccz_twirling_eigenbasis()
    print("cor:distill: S_1, S_2, S_3 commute, have order 3, 27 distinct eigenvalue triples; Clifford correction at s = 3, cubic term at s = 4")
    check_occupancy_condition(use_log3=False)
    print("prop:occupancy: 3^3 * 9^9 > 10^10 > 2^3 * 9^9 (D = 8) and 2^5 * 9^9 > 10^10 (D = 10), delta = 1/10")
    check_frobenius_and_character_sum()
    print("lem:frobenius: Frobenius digit identity checked in GF(3^6) and GF(5^6)")
    check_primorial_moduli()
    print("lem:moduli: primorial moduli pairwise coprime for s in {3, 4, 5, 6}")
    check_constants_and_kappa()
    kp = kappa_table()
    print(
        "lem:dlv: common factor 2^{2s-2} s^s for s in {3, 4, 5, 6} (432 at s = 3); "
        f"kappa_3(2) = {kp[(2, 3)]}, kappa_3(3) = {kp[(3, 3)]}, kappa_4(2) = {kp[(2, 4)]}, kappa_4(3) = {kp[(3, 4)]}"
    )


MUTANTS = [
    ("M1_drop_koszul_diff", lambda: check_koszul_cubical_and_local_views(p=3, s=3, drop_koszul=True)),
    ("M2_drop_koszul_cup", lambda: check_koszul_cup_leibniz(p=3, s=3, drop_koszul=True)),
    ("M3_assume_Q_eq_1_mod_p", lambda: check_fourier_and_balanced_product(p=3, d=2, t=1, s_list=(3,), wrong_Q_inv=True)),
    ("M4_use_log3_for_even_M", lambda: check_occupancy_condition(use_log3=True)),
]


def run_mutants() -> int:
    """Run every mutation; each must be rejected by an AssertionError. Returns the count."""
    killed = 0
    for name, fn in MUTANTS:
        try:
            fn()
        except AssertionError:
            killed += 1
            print(f"{name}: killed")
        else:
            raise AssertionError(f"mutation {name} was not rejected")
    assert killed == len(MUTANTS)
    print(f"check_fields: {killed} of {len(MUTANTS)} mutations killed")
    return killed


if __name__ == "__main__":
    args = sys.argv[1:]
    if args == ["--base"]:
        run_base_calibration()
    elif args == ["--mutate"]:
        run_mutants()
    else:
        assert args == [], f"unknown arguments: {args}"
        run_full_suite()
    print("check_fields: all assertions passed")
