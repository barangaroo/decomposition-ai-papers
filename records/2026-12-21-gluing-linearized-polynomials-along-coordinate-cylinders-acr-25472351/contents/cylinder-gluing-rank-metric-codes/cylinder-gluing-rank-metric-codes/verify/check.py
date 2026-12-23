#!/usr/bin/env python3
"""Exact finite-field checks for the paper "Gluing data on coordinate cylinders with Gabidulin and
sum-rank codes: the Reed-Solomon degree threshold fails by a factor that grows with the dimension".

All arithmetic is exact (GF(p^n) by integer polynomial arithmetic, ranks by Gaussian elimination).
Every printed "ok" line and the final line are reached only after the asserts before them hold.

Checks (section numbers refer to the printed lines):
  1. Proposition 4(1): Gab(S, h)^perp = Gab(u, n-h), u = v^{q^{-(n-h-1)}}, over GF(2^4), GF(2^6) with
     q = 2 and q = 4, and GF(3^4), for every 1 <= h < n.
  2. Proposition 4(2): LRS(a, b, h)^perp = LRS(a', b^{-1}, n-h) over GF(3^4), length 8, two
     conjugacy classes, every 1 <= h <= 7.
  3. Proposition 2: the explicit lift of the proof is run on every vector of a basis of the compatible
     data, and dim(B cap F^Z) = dim L is computed directly, for Gabidulin (q = 2, 4), skew
     Reed-Solomon, linearized Reed-Solomon and non-MDS codes, the empty family, point cylinders,
     and a control (non-surjective restriction) where the gap is 1.
  4. Corollary 3 (sharpness of |T_i| <= h_i) and the remark that |T_i| is not necessary in general.
  5. Theorem 6 and Corollary 8: witnesses over GF(2^6), GF(3^6) (r = 1, two different subspaces),
     the common-subspace construction over GF(2^6), GF(2^10), GF(2^12), GF(2^18), GF(2^20) for
     (m, w) = (2,2), (3,2), (2,3), (4,2), (2,4); Gabidulin gap versus Reed-Solomon gap on the same
     sets; the explicit vanishing polynomial; the line family for m = 3; the inclusion-exclusion
     identity used in the proof of Theorem 6.
  6. Proposition 9: slice ranks of free skew polynomials over GF(2^6) and GF(3^4).

Modes:
  (default)  checks 0 (base cases) to 6, prints a JSON summary and a final line.
  --mutate   four false statements, each of which must be rejected by an assertion; exits 0 only if
             all four are rejected.
Requires Python 3 (standard library). Refuses to run under python -O.
"""

import json
import math
import random
import sys
import time
from itertools import product

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


# ---------------------------------------------------------------------------
# Exact finite field arithmetic GF(p^n)
# ---------------------------------------------------------------------------
class GF:
    def __init__(self, p, mod):
        self.p = p
        self.mod = mod
        self.n = len(mod) - 1
        self.size = p ** self.n
        self._verify_irreducible()

    def _verify_irreducible(self):
        # Verify x^{p^n} = x and x^{p^{n/d}} != x for every prime divisor d | n.
        p, n = self.p, self.n
        x = p  # monomial X
        if self.pow(x, self.size) != x:
            raise ValueError(f"Polynomial {self.mod} over GF({p}) failed X^{{p^n}} = X")
        tmp = n
        d = 2
        while d * d <= tmp:
            if tmp % d == 0:
                if self.pow(x, p ** (n // d)) == x:
                    raise ValueError(f"Polynomial {self.mod} over GF({p}) is reducible (div {d})")
                while tmp % d == 0:
                    tmp //= d
            d += 1
        if tmp > 1 and self.pow(x, p ** (n // tmp)) == x:
            raise ValueError(f"Polynomial {self.mod} over GF({p}) is reducible (div {tmp})")

    def _dec(self, x):
        p = self.p
        out = []
        while x:
            out.append(x % p)
            x //= p
        return out

    def _enc(self, a):
        p = self.p
        res = 0
        pw = 1
        for v in a:
            res += (v % p) * pw
            pw *= p
        return res

    def add(self, x, y):
        if self.p == 2:
            return x ^ y
        if x == 0:
            return y
        if y == 0:
            return x
        a, b = self._dec(x), self._dec(y)
        p = self.p
        L = max(len(a), len(b))
        c = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(L)]
        return self._enc(c)

    def neg(self, x):
        if self.p == 2 or x == 0:
            return x
        p = self.p
        return self._enc([(-v) % p for v in self._dec(x)])

    def sub(self, x, y):
        if self.p == 2:
            return x ^ y
        return self.add(x, self.neg(y))

    def mul(self, x, y):
        if x == 0 or y == 0:
            return 0
        if self.p == 2:
            n = self.n
            mod_mask = 0
            for i in range(n):
                if self.mod[i]:
                    mod_mask |= 1 << i
            res = 0
            a, b = x, y
            while b:
                if b & 1:
                    res ^= a
                b >>= 1
                a <<= 1
                if a & (1 << n):
                    a ^= (1 << n) | mod_mask
            return res
        a, b = self._dec(x), self._dec(y)
        p, n, mod = self.p, self.n, self.mod
        c = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    c[i + j] = (c[i + j] + ai * bj) % p
        while len(c) > n:
            lead = c.pop()
            if lead:
                shift = len(c) - n
                for i in range(n):
                    if mod[i]:
                        c[shift + i] = (c[shift + i] - lead * mod[i]) % p
        return self._enc(c)

    def pow(self, x, e):
        res = 1
        base = x
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def inv(self, x):
        if x == 0:
            raise ZeroDivisionError("inverse of 0 in GF")
        return self.pow(x, self.size - 2)

    def div(self, x, y):
        return self.mul(x, self.inv(y))

    def frob(self, x, q, e=1):
        # Fast Frobenius x^{q^e} via repeated squaring / p-th powering.
        if e == 0 or x == 0 or x == 1:
            return x
        return self.pow(x, q ** e)


def make_gf2(n, bits):
    mod = [0] * (n + 1)
    for b in bits:
        mod[b] = 1
    return GF(2, mod)


# ---------------------------------------------------------------------------
# Exact linear algebra over GF(p^n) and GF(p)
# ---------------------------------------------------------------------------
def rref_F(F, rows, ncols, piv_ncols=None):
    if piv_ncols is None:
        piv_ncols = ncols
    mat = [r[:] for r in rows]
    piv = 0
    pcols = []
    for c in range(piv_ncols):
        hit = None
        for r in range(piv, len(mat)):
            if mat[r][c] != 0:
                hit = r
                break
        if hit is None:
            continue
        mat[piv], mat[hit] = mat[hit], mat[piv]
        invp = F.inv(mat[piv][c])
        mat[piv] = [F.mul(v, invp) if v else 0 for v in mat[piv]]
        rowp = mat[piv]
        for r in range(len(mat)):
            if r != piv and mat[r][c] != 0:
                fac = mat[r][c]
                mat[r] = [F.sub(mat[r][j], F.mul(fac, rowp[j])) for j in range(ncols)]
        pcols.append(c)
        piv += 1
    return piv, pcols, mat[:piv]


def nullspace_F(F, rows, ncols):
    _, pcols, rr = rref_F(F, rows, ncols)
    free = [c for c in range(ncols) if c not in pcols]
    basis = []
    for fc in free:
        vec = [0] * ncols
        vec[fc] = 1
        for ri, pc in enumerate(pcols):
            if rr[ri][fc] != 0:
                vec[pc] = F.neg(rr[ri][fc])
        basis.append(vec)
    return basis


def invert_F(F, M):
    n = len(M)
    aug = [M[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    rk, pcols, rr = rref_F(F, aug, 2 * n)
    if rk < n or pcols[:n] != list(range(n)):
        raise ValueError("Matrix not invertible")
    return [row[n:] for row in rr]


def mat_mul_F(F, A, B):
    m, k, n = len(A), len(A[0]), len(B[0])
    out = [[0] * n for _ in range(m)]
    for i in range(m):
        for r in range(k):
            air = A[i][r]
            if air:
                for j in range(n):
                    brj = B[r][j]
                    if brj:
                        out[i][j] = F.add(out[i][j], F.mul(air, brj))
    return out


def gf2_indep(vecs):
    basis = []
    for v in vecs:
        x = v
        for b in basis:
            if x & (1 << (b.bit_length() - 1)):
                x ^= b
        if x == 0:
            return False
        basis.append(x)
        basis.sort(reverse=True)
    return True


def gf2_tau_cols(F, a):
    cols = []
    for j in range(F.n):
        ej = 1 << j
        cols.append(F.add(F.frob(ej, 2, 1), F.mul(a, ej)))
    return cols


def gf2_eval_lin(cols, x):
    res = 0
    j = 0
    while x:
        if x & 1:
            res ^= cols[j]
        x >>= 1
        j += 1
    return res


def gf2_tau_sub_cols(F, A):
    cols = [1 << j for j in range(F.n)]
    for a in A:
        val = gf2_eval_lin(cols, a)
        if val == 0:
            raise ValueError("A is not F_2-linearly independent")
        tcols = gf2_tau_cols(F, val)
        cols = [gf2_eval_lin(tcols, c) for c in cols]
    return cols


def gf2_solve_preimages(cols, n):
    basis = []
    for j in range(n):
        out_v, in_v = cols[j], 1 << j
        for bo, bi in basis:
            if out_v & (1 << (bo.bit_length() - 1)):
                out_v ^= bo
                in_v ^= bi
        if out_v != 0:
            basis.append((out_v, in_v))
            basis.sort(key=lambda t: t[0], reverse=True)
    return basis


def gf2_preimage(basis, target):
    rem, inp = target, 0
    for bo, bi in basis:
        if rem & (1 << (bo.bit_length() - 1)):
            rem ^= bo
            inp ^= bi
    if rem != 0:
        raise ValueError("Target not in image")
    return inp


def gf2_intersect(b1, b2):
    rows = [(v, v) for v in b1] + [(v, 0) for v in b2]
    pivs = []
    inter = []
    for l, r in rows:
        for pl, pr in pivs:
            if l & (1 << (pl.bit_length() - 1)):
                l ^= pl
                r ^= pr
        if l != 0:
            pivs.append((l, r))
            pivs.sort(key=lambda t: t[0], reverse=True)
        elif r != 0:
            inter.append(r)
    ib = []
    for v in inter:
        for p in ib:
            if v & (1 << (p.bit_length() - 1)):
                v ^= p
        if v != 0:
            ib.append(v)
            ib.sort(reverse=True)
    return ib


def gf3_vec(x, n):
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out


def gf3_int(v):
    res, pw = 0, 1
    for x in v:
        res += (x % 3) * pw
        pw *= 3
    return res


def gf3_rref(rows, ncols):
    mat = [r[:] for r in rows]
    piv = 0
    pcols = []
    for c in range(ncols):
        hit = next((r for r in range(piv, len(mat)) if mat[r][c] % 3 != 0), None)
        if hit is None:
            continue
        mat[piv], mat[hit] = mat[hit], mat[piv]
        inv = 1 if mat[piv][c] % 3 == 1 else 2
        mat[piv] = [(v * inv) % 3 for v in mat[piv]]
        for r in range(len(mat)):
            if r != piv and mat[r][c] % 3 != 0:
                fac = mat[r][c] % 3
                mat[r] = [(mat[r][j] - fac * mat[piv][j]) % 3 for j in range(ncols)]
        pcols.append(c)
        piv += 1
    return piv, pcols, mat


# ---------------------------------------------------------------------------
# Code families: Gabidulin, LRS (sum-rank), Skew-RS, RS
# ---------------------------------------------------------------------------
def norm_q(F, b, q, e):
    res, cur = 1, b
    for _ in range(e):
        res = F.mul(res, cur)
        cur = F.frob(cur, q, 1)
    return res


def gab_G(F, S, q, h):
    return [[F.frob(s, q, e) for s in S] for e in range(h)]


def rs_G(F, S, h):
    return [[F.pow(s, e) for s in S] for e in range(h)]


def lrs_G(F, q, pts, h):
    return [[F.mul(norm_q(F, b, q, e), F.frob(a, q, e)) for (a, b) in pts] for e in range(h)]


def skew_G(F, q, S, h):
    return [[norm_q(F, a, q, e) for a in S] for e in range(h)]


def frob_inv_shift(F, q, s):
    # q^{-s} on GF(p^n) where q = p^k, so q^{n/k} = 1 on GF(p^n).
    order = 0
    cur = 1
    while True:
        cur *= q
        order += 1
        if (cur - 1) % (F.size - 1) == 0:
            break
    return (-s) % order


def check_orthogonal_exact(F, A, B):
    if len(A) + len(B) != len(A[0]):
        return False
    if rref_F(F, A, len(A[0]))[0] != len(A):
        return False
    if rref_F(F, B, len(B[0]))[0] != len(B):
        return False
    for r1 in A:
        for r2 in B:
            acc = 0
            for x, y in zip(r1, r2):
                if x and y:
                    acc = F.add(acc, F.mul(x, y))
            if acc != 0:
                return False
    return True


# ---------------------------------------------------------------------------
# Dual equality & Compat computations
# ---------------------------------------------------------------------------
def build_Z(sizes, constraints):
    m = len(sizes)
    Z_set = set()
    for I, W in constraints:
        Ic = [i for i in range(m) if i not in I]
        for p in W:
            for rest in product(*[range(sizes[i]) for i in Ic]):
                pt = [0] * m
                for k, i in enumerate(I):
                    pt[i] = p[k]
                for k, i in enumerate(Ic):
                    pt[i] = rest[k]
                Z_set.add(tuple(pt))
    return sorted(Z_set)


def eval_tensor_on_pts(F, A_list, pts):
    m = len(A_list)
    dims = [len(A) for A in A_list]
    mons = list(product(*[range(d) for d in dims]))
    mat = []
    for pt in pts:
        row = []
        for e in mons:
            v = 1
            for i in range(m):
                v = F.mul(v, A_list[i][e[i]][pt[i]])
                if v == 0:
                    break
            row.append(v)
        mat.append(row)
    return mons, mat


def dual_gap_direct(F, A_list, constraints):
    """Return (dim_BhZ, dim_L, gap) computed directly from parity-check matrices B_i = A_i^perp."""
    m = len(A_list)
    sizes = [len(A[0]) for A in A_list]
    B_list = [nullspace_F(F, A, len(A[0])) for A in A_list]
    Z = build_Z(sizes, constraints)
    if not Z:
        return 0, 0, 0
    zidx = {pt: k for k, pt in enumerate(Z)}
    nZ = len(Z)

    # Free-direction line codewords in B_j contained in cylinders
    L_rows = []
    for I, W in constraints:
        Ic = [i for i in range(m) if i not in I]
        if not Ic:
            continue
        for p in W:
            for j in Ic:
                other = [i for i in Ic if i != j]
                for rest in product(*[range(sizes[i]) for i in other]):
                    for bvec in B_list[j]:
                        row = [0] * nZ
                        for xj in range(sizes[j]):
                            val = bvec[xj]
                            if val == 0:
                                continue
                            pt = [0] * m
                            for k, i in enumerate(I):
                                pt[i] = p[k]
                            for k, i in enumerate(other):
                                pt[i] = rest[k]
                            pt[j] = xj
                            row[zidx[tuple(pt)]] = val
                        L_rows.append(row)
    dim_L = rref_F(F, L_rows, nZ)[0] if L_rows else 0

    # dim(B ∩ F^Z) = |Z| - dim(A|_Z)
    _, AZ_T = eval_tensor_on_pts(F, A_list, Z)
    rk_AZ = rref_F(F, AZ_T, len(AZ_T[0]))[0] if AZ_T else 0
    dim_BhZ = nZ - rk_AZ
    return dim_BhZ, dim_L, dim_BhZ - dim_L


def compat_basis_Z(F, A_list, constraints):
    """Return (Z, basis of Compat(F; A) as vectors in F^Z)."""
    m = len(A_list)
    sizes = [len(A[0]) for A in A_list]
    Z = build_Z(sizes, constraints)
    if not Z:
        return [], []
    zidx = {pt: k for k, pt in enumerate(Z)}
    nZ = len(Z)
    B_list = [nullspace_F(F, A, len(A[0])) for A in A_list]
    eqs = []
    for I, W in constraints:
        Ic = [i for i in range(m) if i not in I]
        if not Ic:
            continue
        for p in W:
            for j in Ic:
                other = [i for i in Ic if i != j]
                for rest in product(*[range(sizes[i]) for i in other]):
                    for bvec in B_list[j]:
                        row = [0] * nZ
                        for xj in range(sizes[j]):
                            val = bvec[xj]
                            if val == 0:
                                continue
                            pt = [0] * m
                            for k, i in enumerate(I):
                                pt[i] = p[k]
                            for k, i in enumerate(other):
                                pt[i] = rest[k]
                            pt[j] = xj
                            row[zidx[tuple(pt)]] = val
                        eqs.append(row)
    return Z, nullspace_F(F, eqs, nZ)


# ---------------------------------------------------------------------------
# Explicit Proposition 2 Commuting-Projection Lifter
# ---------------------------------------------------------------------------
def build_proj_data(F, A, T):
    """Given A (h x n matrix, rows span A) and T subset of [n] such that A -> F^T
    is surjective, return (e_vecs, pi_mat) where:
      - e_vecs[t] in A satisfies e_vecs[t][t'] = delta_{t, t'} for t, t' in T,
      - pi_mat(u) = u - sum_{t in T} u[t] * e_vecs[t] projects A -> A(T).
    """
    n = len(A[0])
    h = len(A)
    T = sorted(T)
    if not T:
        return {}, None
    # Restrict rows of A to T (h x |T| matrix), solve c * (A|_T) = I_{|T|}.
    AT = [[A[r][t] for t in T] for r in range(h)]
    # Transpose to |T| x h, augment with I_{|T|}? Better: solve for each t in T via A^T_T * x = e_t.
    ATT = [[A[r][t] for r in range(h)] for t in T]  # |T| x h
    e_vecs = {}
    for idx_t, t in enumerate(T):
        rhs = [1 if i == idx_t else 0 for i in range(len(T))]
        aug = [ATT[i][:] + [rhs[i]] for i in range(len(T))]
        rk, pcols, rr = rref_F(F, aug, h + 1, piv_ncols=h)
        if rk < len(T):
            raise ValueError(f"Restriction A -> F^T is NOT surjective (rank {rk} < {len(T)})")
        coeffs = [0] * h
        for ri, pc in enumerate(pcols):
            coeffs[pc] = rr[ri][h]
        vec = [0] * n
        for r in range(h):
            cr = coeffs[r]
            if cr:
                for c in range(n):
                    if A[r][c]:
                        vec[c] = F.add(vec[c], F.mul(cr, A[r][c]))
        # Verify delta property
        for t2 in T:
            assert vec[t2] == (1 if t2 == t else 0)
        e_vecs[t] = vec
    return e_vecs, T


def apply_pi_coords(F, func_dict, free_coords, proj_data, target_coords):
    """Apply tensor_{i in target_coords} pi_i to a function on S_{free_coords}."""
    # func_dict maps tuple x in prod S_{free_coords} -> F
    # Since pi_i(u)(x_i) = u(x_i) - sum_{t in T_i} u(t) e_{i,t}(x_i),
    # apply sequentially for each coordinate i in target_coords!
    cur = dict(func_dict)
    for i in target_coords:
        pos = free_coords.index(i)
        e_vecs, T = proj_data[i]
        if not T:
            continue
        nxt = {}
        for x, val in cur.items():
            s = val
            for t in T:
                ev = e_vecs[t][x[pos]]
                if ev:
                    xt = list(x)
                    xt[pos] = t
                    ut = cur[tuple(xt)]
                    if ut:
                        s = F.sub(s, F.mul(ut, ev))
            nxt[x] = s
        cur = nxt
    return cur


def lift_theorem1(F, A_list, constraints, g_on_Z, Z):
    """Constructive Proposition 2 lifter using commuting projections rho_i + pi_i = id.
    Returns lifted function f on the full grid S_1 x ... x S_m."""
    m = len(A_list)
    sizes = [len(A[0]) for A in A_list]
    zidx = {pt: k for k, pt in enumerate(Z)}

    # Coordinate-projection supports T_i = union_{alpha: i in I_alpha} pi_i(W_alpha)
    T_sets = [set() for _ in range(m)]
    for I, W in constraints:
        for p in W:
            for k, i in enumerate(I):
                T_sets[i].add(p[k])
    proj_data = [build_proj_data(F, A_list[i], T_sets[i]) for i in range(m)]

    # Precompute F_K(t_K, .) for all K subset [m] and active t_K in T_K
    FK_cache = {}
    for mask in range(1 << m):
        K = tuple(i for i in range(m) if (mask >> i) & 1)
        Kc = tuple(i for i in range(m) if not ((mask >> i) & 1))
        TK = list(product(*[sorted(T_sets[i]) for i in K]))
        for tK in TK:
            # Check if there exists alpha with I_alpha <= K and tK|_{I_alpha} in W_alpha
            t_map = {K[r]: tK[r] for r in range(len(K))}
            hit = False
            for I, W in constraints:
                if all(i in t_map for i in I):
                    sub_p = tuple(t_map[i] for i in I)
                    if sub_p in W:
                        hit = True
                        break
            if not hit:
                continue
            # Build g_alpha|_{X_K = tK} on S_{Kc}
            g_slice = {}
            for rest in product(*[range(sizes[i]) for i in Kc]):
                pt = [0] * m
                for r, i in enumerate(K):
                    pt[i] = tK[r]
                for r, i in enumerate(Kc):
                    pt[i] = rest[r]
                g_slice[rest] = g_on_Z[zidx[tuple(pt)]]
            FK_cache[(K, tK)] = apply_pi_coords(F, g_slice, Kc, proj_data, Kc)

    # Assemble full grid function F_out = sum_{K, tK} e_{K, tK} * F_K(tK, .)
    grid = list(product(*[range(sz) for sz in sizes]))
    F_out = {}
    for x in grid:
        acc = 0
        for (K, tK), fslice in FK_cache.items():
            # Product prod_{i in K} e_{i, t_i}(x_i)
            prod_e = 1
            for r, i in enumerate(K):
                ei = proj_data[i][0][tK[r]][x[i]]
                if ei == 0:
                    prod_e = 0
                    break
                prod_e = F.mul(prod_e, ei)
            if prod_e == 0:
                continue
            Kc = tuple(i for i in range(m) if i not in K)
            rest = tuple(x[i] for i in Kc)
            fv = fslice[rest]
            if fv:
                acc = F.add(acc, F.mul(prod_e, fv))
        F_out[x] = acc
    return F_out


LIFT_COUNT = [0, 0]  # basis vectors lifted, cases


def verify_theorem1_case(F, A_list, constraints, label, expect_gap=0, check_lifter=True):
    sizes = [len(A[0]) for A in A_list]
    dim_BhZ, dim_L, gap = dual_gap_direct(F, A_list, constraints)
    assert gap == expect_gap, f"[{label}] expected gap={expect_gap}, got {gap} (dim_BhZ={dim_BhZ}, dim_L={dim_L})"
    if check_lifter and expect_gap == 0:
        Z, cbasis = compat_basis_Z(F, A_list, constraints)
        # Run the explicit lift on every basis vector of Compat (hence, by linearity, on all compatible data)
        B_list = [nullspace_F(F, A, len(A[0])) for A in A_list]
        m = len(A_list)
        test_vecs = cbasis
        LIFT_COUNT[0] += len(test_vecs)
        LIFT_COUNT[1] += 1
        for gvec in test_vecs:
            F_out = lift_theorem1(F, A_list, constraints, gvec, Z)
            # 1) Exact match on Z
            for k, pt in enumerate(Z):
                assert F_out[pt] == gvec[k], f"[{label}] lifter mismatch on Z at {pt}"
            # 2) Membership in A_1 ⊗ ... ⊗ A_m (every axis-parallel line orthogonal to B_i)
            for i in range(m):
                other = [j for j in range(m) if j != i]
                for rest in product(*[range(sizes[j]) for j in other]):
                    for bvec in B_list[i]:
                        acc = 0
                        for xi in range(sizes[i]):
                            if bvec[xi]:
                                pt = [0] * m
                                for r, j in enumerate(other):
                                    pt[j] = rest[r]
                                pt[i] = xi
                                val = F_out[tuple(pt)]
                                if val:
                                    acc = F.add(acc, F.mul(bvec[xi], val))
                        assert acc == 0, f"[{label}] lifted function failed line membership in coord {i}"
    return dim_BhZ, dim_L, gap


# ---------------------------------------------------------------------------
# Theorem 6 builder & verifier
# ---------------------------------------------------------------------------
def build_common_V_witness(F, m_vars, w, seed=7, require_rs=True):
    """Build exact Theorem 6 witness with single common V of dim r=w over GF(2^n), n >= w + w^m."""
    assert F.p == 2 and F.n >= w + (w ** m_vars)
    A = [1 << j for j in range(w)]
    c_cols = gf2_tau_sub_cols(F, A)
    basis_pre = gf2_solve_preimages(c_cols, F.n)
    k_pts = w ** m_vars
    u_list = [bo for bo, _ in basis_pre][:k_pts]
    assert len(u_list) == k_pts and gf2_indep(u_list)
    V_els = [v for v in range(1 << w)]
    x0 = [gf2_preimage(basis_pre, u) for u in u_list]

    rng = random.Random(seed)
    Xs = [[] for _ in range(m_vars)]
    mons = list(product(range(w), repeat=m_vars))
    rows_so_far = []
    rs_rows_so_far = []
    for k in range(k_pts):
        found = False
        attempts = 400 if (len(V_els) ** m_vars) > 512 else 0
        candidates = (
            [tuple(rng.choice(V_els) for _ in range(m_vars)) for _ in range(attempts)]
            if attempts
            else list(product(V_els, repeat=m_vars))
        )
        for vs in candidates:
            pts_k = [x0[k] ^ vs[i] for i in range(m_vars)]
            pws = [[F.frob(pts_k[i], 2, e) for e in range(w)] for i in range(m_vars)]
            rvec = []
            for e in mons:
                val = 1
                for i in range(m_vars):
                    val = F.mul(val, pws[i][e[i]])
                rvec.append(val)
            if rref_F(F, rows_so_far + [rvec], k_pts)[0] != k + 1:
                continue
            if require_rs:
                rpws = [[F.pow(pts_k[i], e) for e in range(w)] for i in range(m_vars)]
                rs_vec = []
                for e in mons:
                    val = 1
                    for i in range(m_vars):
                        val = F.mul(val, rpws[i][e[i]])
                    rs_vec.append(val)
                if rref_F(F, rs_rows_so_far + [rs_vec], k_pts)[0] != k + 1:
                    continue
                rs_rows_so_far.append(rs_vec)
            rows_so_far.append(rvec)
            for i in range(m_vars):
                Xs[i].append(pts_k[i])
            found = True
            break
        if not found:
            raise RuntimeError(f"Greedy selection failed at k={k} for m={m_vars}, w={w}")
    S_list = [A + Xs[i] for i in range(m_vars)]
    for i in range(m_vars):
        assert gf2_indep(S_list[i])
        for x, u in zip(Xs[i], u_list):
            assert gf2_eval_lin(c_cols, x) == u
    return A, Xs, S_list, u_list, c_cols


def verify_delta_rank(F, G_list, W_pts, expected):
    m = len(G_list)
    dims = [len(G) for G in G_list]
    mons = list(product(*[range(d) for d in dims]))
    M = []
    for p in W_pts:
        row = []
        for e in mons:
            v = 1
            for i in range(m):
                v = F.mul(v, G_list[i][e[i]][p[i]])
                if v == 0:
                    break
            row.append(v)
        M.append(row)
    rk = rref_F(F, M, len(mons))[0]
    assert rk == expected, f"Expected delta rank {expected}, got {rk}"
    return rk


def build_gf3_r1_w2_witness():
    # GF(3^6) mod x^6 + 2x^2 + 1
    F729 = GF(3, [1, 0, 2, 0, 0, 0, 1])
    def tau_cols(a):
        aqm1 = F729.pow(a, 2)
        return [F729.sub(F729.frob(3 ** j, 3, 1), F729.mul(aqm1, 3 ** j)) for j in range(6)]
    c1, c2 = tau_cols(1), tau_cols(3)
    M_int = [
        [gf3_vec(c1[j], 6)[i] for j in range(6)] + [(-gf3_vec(c2[j], 6)[i]) % 3 for j in range(6)]
        for i in range(6)
    ]
    piv, pcols, rr = gf3_rref(M_int, 12)
    free = [c for c in range(12) if c not in pcols]
    picked = []
    for fc in free:
        sol = [0] * 12
        sol[fc] = 1
        for ri, pc in enumerate(pcols):
            sol[pc] = (-rr[ri][fc]) % 3
        x, y = gf3_int(sol[:6]), gf3_int(sol[6:])
        u = 0
        for j in range(6):
            if sol[j]:
                u = F729.add(u, F729.mul(sol[j], c1[j]))
        if u != 0:
            u_vecs = [gf3_vec(p[2], 6) for p in picked] + [gf3_vec(u, 6)]
            if gf3_rref(u_vecs, 6)[0] == len(u_vecs):
                picked.append((x, y, u))
                if len(picked) == 4:
                    break
    assert len(picked) == 4
    S1 = [1] + [p[0] for p in picked]
    S2 = [3] + [p[1] for p in picked]
    u_list = [p[2] for p in picked]
    assert gf3_rref([gf3_vec(v, 6) for v in S1], 6)[0] == 5
    assert gf3_rref([gf3_vec(v, 6) for v in S2], 6)[0] == 5
    return F729, S1, S2, u_list


def build_gf2_r1_w2_witness():
    F64 = make_gf2(6, [0, 1, 6])
    a1, a2 = 1, 2
    c1, c2 = gf2_tau_cols(F64, a1), gf2_tau_cols(F64, a2)
    b1, b2 = gf2_solve_preimages(c1, 6), gf2_solve_preimages(c2, 6)
    inter = gf2_intersect([bo for bo, _ in b1], [bo for bo, _ in b2])
    assert len(inter) == 4
    u_list = inter
    xs = [gf2_preimage(b1, u) for u in u_list]
    ys = [gf2_preimage(b2, u) for u in u_list]
    S1, S2 = [a1] + xs, [a2] + ys
    assert gf2_indep(S1) and gf2_indep(S2)
    return F64, S1, S2, u_list


# ---------------------------------------------------------------------------
# Verification suites
# ---------------------------------------------------------------------------
def run_base():
    t0 = time.time()
    # 1. m=1 Gabidulin over GF(2^4)
    F16 = make_gf2(4, [0, 1, 4])
    B4 = [1, 2, 4, 8]
    verify_theorem1_case(F16, [gab_G(F16, B4, 2, 2)], [((0,), [(0,), (1,)])], "BASE-m1-GF16-Gab", 0)
    # 2. m=2 Gabidulin over GF(2^4) (|T|=[2,2], h=[2,2])
    cons = [((0,), [(0,)]), ((1,), [(0,)]), ((0, 1), [(1, 1)])]
    verify_theorem1_case(F16, [gab_G(F16, B4, 2, 2)] * 2, cons, "BASE-m2-GF16-Gab", 0)
    # 3. m=1 LRS over GF(3^4)
    F81 = GF(3, [2, 1, 0, 0, 1])
    B3_4 = [1, 3, 9, 27]
    pts = [(a, 1) for a in B3_4] + [(a, 3) for a in B3_4]
    verify_theorem1_case(F81, [lrs_G(F81, 3, pts, 3)], [((0,), [(0,), (4,), (5,)])], "BASE-m1-GF81-LRS", 0)
    print("ok 0. base cases: m = 1 Gabidulin, m = 2 Gabidulin, m = 1 linearized Reed-Solomon (3 cases)")
    return 3


def run_full():
    t0 = time.time()
    F16 = make_gf2(4, [0, 1, 4])
    F64 = make_gf2(6, [0, 1, 6])
    F81 = GF(3, [2, 1, 0, 0, 1])

    # --- 1. Exact Gabidulin dual (GF(2^4), GF(2^6) q=2 & q=4, GF(3^4)) ---
    for lbl, F, q, S in [
        ("GF16-q2", F16, 2, [1, 2, 4, 8]),
        ("GF64-q2", F64, 2, [1, 2, 4, 8, 16]),
        ("GF64-q4", F64, 4, [1, 2, 4]),  # deg_F4(F64)=3
        ("GF81-q3", F81, 3, [1, 3, 9, 27]),
    ]:
        nS = len(S)
        ns = nullspace_F(F, gab_G(F, S, q, nS - 1), nS)
        assert len(ns) == 1
        v = ns[0]
        assert all(vi != 0 for vi in v)
        for h in range(1, nS):
            sh = frob_inv_shift(F, q, h - 1)
            u = [F.frob(vi, q, sh) for vi in v]
            assert check_orthogonal_exact(F, gab_G(F, S, q, nS - h), gab_G(F, u, q, h)), f"Gab dual failed {lbl} h={h}"
    SUMMARY["gab_dual_fields"] = 4
    print("ok 1. Gabidulin duals over GF(2^4), GF(2^6) (q = 2, 4), GF(3^4), every 1 <= h < n")

    # --- 2. Exact LRS (sum-rank) dual over GF(3^4) (length 8, 2 conjugacy classes) ---
    B3_4 = [1, 3, 9, 27]
    assert F81.pow(1, 40) == 1 and F81.pow(3, 40) == 2
    lrs_pts = [(a, 1) for a in B3_4] + [(a, 3) for a in B3_4]
    ns_lrs = nullspace_F(F81, lrs_G(F81, 3, lrs_pts, 7), 8)
    assert len(ns_lrs) == 1
    v_lrs = ns_lrs[0]
    assert all(vi != 0 for vi in v_lrs)
    for h in range(1, 8):
        s = h - 1
        sh = frob_inv_shift(F81, 3, s)
        dual_pts = [
            (F81.frob(F81.mul(v_lrs[r], norm_q(F81, lrs_pts[r][1], 3, s)), 3, sh), F81.inv(lrs_pts[r][1]))
            for r in range(8)
        ]
        assert check_orthogonal_exact(F81, lrs_G(F81, 3, lrs_pts, 8 - h), lrs_G(F81, 3, dual_pts, h))
    print("ok 2. linearized Reed-Solomon duals over GF(3^4), length 8, two classes, h = 1..7")

    # --- 3. Proposition 2 constructive lifter + direct dual equality ---
    # 3a. Empty family edge case
    verify_theorem1_case(F16, [gab_G(F16, [1, 2, 4], 2, 2)] * 3, [], "T1-empty", 0)
    # 3b. GF(2^4) Gabidulin m=3 lines-only overlapping + non-product! (sum_w=4, |T|=[3,3,2])
    B4 = [1, 2, 4, 8]
    cons_np = [((0, 1), [(0, 0), (1, 1)]), ((0, 2), [(2, 1)]), ((1, 2), [(1, 0), (2, 1)])]
    # T_0={0,1,2} (3), T_1={0,1,2} (3), T_2={0,1} (2)
    verify_theorem1_case(F16, [gab_G(F16, B4, 2, 3), gab_G(F16, B4, 2, 3), gab_G(F16, B4, 2, 2)], cons_np, "T1-GF16-Gab-np", 0)
    # 3c. GF(2^6) q=4 Gabidulin m=3 mixed planes+lines+points
    B_f4 = [1, 2, 4]
    cons_mix = [((0,), [(0,)]), ((1, 2), [(0, 1), (1, 0)]), ((0, 1, 2), [(2, 2, 2)])]
    # T_0={0,2}(2), T_1={0,1,2}(3), T_2={0,1,2}(3)
    verify_theorem1_case(F64, [gab_G(F64, B_f4, 4, 2), gab_G(F64, B_f4, 4, 3), gab_G(F64, B_f4, 4, 3)], cons_mix, "T1-GF64-q4-mix", 0)
    # 3d. GF(2^6) q=2 Skew-RS (Hilbert 90 orbit b_i = a_i^{2-1}) m=3 non-product
    B5 = [1, 2, 4, 8, 16]
    S_skew = [F64.div(F64.frob(a, 2, 1), a) for a in B5]
    cons_sk = [((0, 1), [(0, 1), (1, 2), (2, 0)]), ((0, 2), [(0, 3)]), ((1, 2), [(2, 3)])]
    # T_0={0,1,2}(3), T_1={0,1,2}(3), T_2={3}(1)
    verify_theorem1_case(F64, [skew_G(F64, 2, S_skew, 3), skew_G(F64, 2, S_skew, 3), skew_G(F64, 2, S_skew, 1)], cons_sk, "T1-GF64-SkewRS", 0)
    # 3e. GF(3^4) q=3 LRS (sum-rank, cross-block!) m=3 overlapping product, |T|=(3,4,3) < sum_w=(4,5,4)!
    pts5 = lrs_pts[:5]
    cons_lrs = [
        ((0, 1), [(0, 0), (0, 1), (1, 0), (1, 1)]),
        ((0, 2), [(1, 2), (1, 3), (2, 2), (2, 3)]),
        ((1, 2), [(1, 3), (2, 3), (3, 3), (1, 4), (2, 4), (3, 4)]),
    ]
    d1, d2, _ = verify_theorem1_case(F81, [lrs_G(F81, 3, pts5, 3), lrs_G(F81, 3, pts5, 4), lrs_G(F81, 3, pts5, 3)], cons_lrs, "T1-GF81-LRS-343", 0)
    assert d1 == d2 == 24
    # 3f. family with an added slice cylinder (K, {a}), K={0}, a=4 -> |T|=(4,4,3)
    cons_lrs_K = cons_lrs + [((0,), [(4,)])]
    verify_theorem1_case(F81, [lrs_G(F81, 3, pts5, 4), lrs_G(F81, 3, pts5, 4), lrs_G(F81, 3, pts5, 3)], cons_lrs_K, "T1-GF81-LRS-slice", 0)
    # 3g. Non-MDS linear code (col 0 = col 1 in code, NOT MDS!) with T_i excluding col 1 -> still surjective!
    A_nonmds = [[1, 1, 0, 0], [0, 0, 1, 0]]  # dim 2, cols 0 and 1 identical (NOT MDS!)
    cons_nmds = [((0,), [(0,)]), ((1,), [(2,)]), ((0, 1), [(2, 0)])]  # T_0={0,2}, T_1={0,2}
    verify_theorem1_case(F16, [A_nonmds, A_nonmds], cons_nmds, "T1-nonMDS-surj", 0)
    # Control: when T_0 = {0, 1} (NOT surjective for A_nonmds), dual equality FAILS!
    cons_nmds_bad = [((0,), [(0,), (1,)]), ((1,), [(2,)])]
    _, _, gap_bad = verify_theorem1_case(F16, [A_nonmds, A_nonmds], cons_nmds_bad, "T1-nonMDS-fail-ctrl", 1, check_lifter=False)
    assert gap_bad == 1
    print("ok 3. Proposition 2: explicit lift on a basis of the compatible data and dim(B cap F^Z) = dim L (Gabidulin q = 2, 4; skew RS; LRS; non-MDS; control with gap 1)")

    # --- 4. Proposition 2 exact sharpness (|T_i| - 1 fails even with h_j = |S_j|) + basepoint-free remark ---
    # Use basepoint-aligned disjoint lines on coord 0: K=3 -> |T_0|=3, h=(2,4,4) fails, h=(3,4,4) exact!
    cons_sh3 = [((0, 1), [(0, 0), (1, 0)]), ((0, 2), [(2, 0)])]
    verify_theorem1_case(F16, [gab_G(F16, B4, 2, 2), gab_G(F16, B4, 2, 4), gab_G(F16, B4, 2, 4)], cons_sh3, "Sharp-GF16-244", 1, check_lifter=False)
    verify_theorem1_case(F16, [gab_G(F16, B4, 2, 3), gab_G(F16, B4, 2, 4), gab_G(F16, B4, 2, 4)], cons_sh3, "Sharp-GF16-344", 0)
    # LRS sharpness: (2,4,3) fails by 3!
    verify_theorem1_case(F81, [lrs_G(F81, 3, pts5, 2), lrs_G(F81, 3, pts5, 4), lrs_G(F81, 3, pts5, 3)], cons_lrs, "Sharp-GF81-LRS-243", 3, check_lifter=False)
    # Basepoint-free remark: m=2, W={(0,0)}, {(1,1)} has |T_0|=|T_1|=2 yet h=(1,2) is exact!
    cons_nobp = [((0, 1), [(0, 0)]), ((0, 1), [(1, 1)])]
    verify_theorem1_case(F16, [gab_G(F16, B4, 2, 1), gab_G(F16, B4, 2, 2)], cons_nobp, "Remark-nobasepoint", 0, check_lifter=False)
    print("ok 4. Corollary 3 sharpness (gaps 1 and 3 at |T_i| - 1, 0 at |T_i|) and the remark (gap 0 at h = (1, 2))")

    # --- 5. Theorem 6: Non-product Gabidulin counterexamples & Omega(m) scaling ---
    # 5a. Minimal r=1, w=2 in GF(2^6) (q=2)
    F64_w, S1_r1, S2_r1, u_r1 = build_gf2_r1_w2_witness()
    W4 = [(i, i) for i in range(1, 5)]
    cons_r1 = [((0,), [(0,)]), ((1,), [(0,)]), ((0, 1), W4)]
    verify_delta_rank(F64_w, [gab_G(F64_w, S1_r1[1:], 2, 2), gab_G(F64_w, S2_r1[1:], 2, 2)], [(i, i) for i in range(4)], 4)
    verify_delta_rank(F64_w, [rs_G(F64_w, S1_r1[1:], 2), rs_G(F64_w, S2_r1[1:], 2)], [(i, i) for i in range(4)], 4)
    dB, dL, gp = dual_gap_direct(F64_w, [gab_G(F64_w, S1_r1, 2, 3), gab_G(F64_w, S2_r1, 2, 3)], cons_r1)
    assert (dB, dL, gp) == (5, 4, 1), f"GF64 r1 got {(dB, dL, gp)}"
    dBr, dLr, gpr = dual_gap_direct(F64_w, [rs_G(F64_w, S1_r1, 3), rs_G(F64_w, S2_r1, 3)], cons_r1)
    assert gpr == 0
    # Verify explicit annihilator tau_1(X)^2 tau_2(Y) + tau_1(X) tau_2(Y)^2
    def tau_x(F, q, a, x):
        return F.sub(F.frob(x, q, 1), F.mul(F.pow(a, q - 1), x))
    nz_cnt = 0
    for i, x in enumerate(S1_r1):
        for j, y in enumerate(S2_r1):
            tx, ty = tau_x(F64_w, 2, S1_r1[0], x), tau_x(F64_w, 2, S2_r1[0], y)
            val = F64_w.sub(F64_w.mul(F64_w.frob(tx, 2, 1), ty), F64_w.mul(tx, F64_w.frob(ty, 2, 1)))
            if i == 0 or j == 0 or (i == j and 1 <= i <= 4):
                assert val == 0
            elif val != 0:
                nz_cnt += 1
    assert nz_cnt > 0
    # Also verify Proposition 2 rescues the SAME non-product witness at h = (|T_1|, |T_2|) = (5, 5)!
    verify_theorem1_case(F64_w, [gab_G(F64_w, S1_r1, 2, 5), gab_G(F64_w, S2_r1, 2, 5)], cons_r1, "T1-rescues-r1-55", 0)
    SUMMARY["w_gf64_r1"] = dict(field="GF(2^6)", q=2, m=2, w=2, h=[3, 3], gab_gap=gp, dB=dB, dL=dL, rs_gap=gpr, rs_direct=True, nz=nz_cnt)
    print(f"ok 5a. r = 1, w = 2, GF(2^6): Gabidulin gap {gp} (dim B cap F^Z = {dB}, dim L = {dL}), RS gap {gpr}; vanishing polynomial nonzero at {nz_cnt} of 25 grid points")

    # 5b. Minimal r=1, w=2 in GF(3^6) (q=3)
    F729, S1_3, S2_3, u_3 = build_gf3_r1_w2_witness()
    verify_delta_rank(F729, [gab_G(F729, S1_3[1:], 3, 2), gab_G(F729, S2_3[1:], 3, 2)], [(i, i) for i in range(4)], 4)
    verify_delta_rank(F729, [rs_G(F729, S1_3[1:], 2), rs_G(F729, S2_3[1:], 2)], [(i, i) for i in range(4)], 4)
    _, _, gp3 = dual_gap_direct(F729, [gab_G(F729, S1_3, 3, 3), gab_G(F729, S2_3, 3, 3)], cons_r1)
    _, _, gp3_rs = dual_gap_direct(F729, [rs_G(F729, S1_3, 3), rs_G(F729, S2_3, 3)], cons_r1)
    assert gp3 == 1 and gp3_rs == 0
    SUMMARY["w_gf729_r1"] = dict(field="GF(3^6)", q=3, m=2, w=2, h=[3, 3], gab_gap=gp3, rs_gap=gp3_rs, rs_direct=True)
    print(f"ok 5b. r = 1, w = 2, GF(3^6): Gabidulin gap {gp3}, RS gap {gp3_rs}")

    # 5c. common subspace r=w=2 in GF(2^6), and the line family for m = 3 (Corollary 8)
    A_v, Xs_v, S_v, u_v, cols_v = build_common_V_witness(F64, 2, 2)
    cons_v = [((0,), [(0,), (1,)]), ((1,), [(0,), (1,)]), ((0, 1), [(i, i) for i in range(2, 6)])]
    dBv, dLv, gpv = dual_gap_direct(F64, [gab_G(F64, S_v[0], 2, 4), gab_G(F64, S_v[1], 2, 4)], cons_v)
    assert (dBv, dLv, gpv) == (9, 8, 1)
    dBv5, dLv5, gpv5 = dual_gap_direct(F64, [gab_G(F64, S_v[0], 2, 5), gab_G(F64, S_v[1], 2, 4)], cons_v)
    assert (dBv5, dLv5, gpv5) == (6, 6, 0)
    dBrv, dLrv, gprv = dual_gap_direct(F64, [rs_G(F64, S_v[0], 4), rs_G(F64, S_v[1], 4)], cons_v)
    assert (dBrv, dLrv, gprv) == (8, 8, 0)
    # Line family, m = 3 (Corollary 8)
    S3_cg = [1, 2, 4, 8]
    cons_cg3 = [((0, 2), [(0, 0), (1, 0)]), ((1, 2), [(0, 0), (1, 0)]), ((0, 1), [(i, i) for i in range(2, 6)])]
    dBc, dLc, gpc = dual_gap_direct(F64, [gab_G(F64, S_v[0], 2, 4), gab_G(F64, S_v[1], 2, 4), gab_G(F64, S3_cg, 2, 4)], cons_cg3)
    assert (dBc, dLc, gpc) == (9, 8, 1)
    _, _, gpc2 = dual_gap_direct(F64, [gab_G(F64, S_v[0], 2, 4), gab_G(F64, S_v[1], 2, 4), gab_G(F64, S3_cg, 2, 2)], cons_cg3)
    assert gpc2 == 1
    dBcr, dLcr, gpcr = dual_gap_direct(F64, [rs_G(F64, S_v[0], 4), rs_G(F64, S_v[1], 4), rs_G(F64, S3_cg, 4)], cons_cg3)
    assert (dBcr, dLcr, gpcr) == (8, 8, 0)
    SUMMARY["w_gf64_commonV"] = dict(field="GF(2^6)", q=2, m=2, w=2, h=[4, 4], gab_gap=gpv, dB=dBv, dL=dLv, rs_gap=gprv, rs_direct=True, h54_gap=gpv5)
    SUMMARY["w_gf64_lines"] = dict(field="GF(2^6)", q=2, m=3, w=2, h=[4, 4, 4], gab_gap=gpc, dB=dBc, dL=dLc, rs_gap=gpcr, rs_direct=True, h442_gap=gpc2)
    print("ok 5c. common subspace r = w = 2, GF(2^6): dim B cap F^Z = 9 vs dim L = 8 at h = (4, 4), 6 vs 6 at (5, 4), RS 8 vs 8; line family m = 3: 9 vs 8 at (4, 4, 4), gap 1 at (4, 4, 2), RS 8 vs 8")

    # 5d. Scaling family (m, w) via common-V greedy construction (verifying exact delta=w^m, RS delta=w^m, and shifted rank!)
    scaling_specs = [
        (2, 2, 6, [0, 1, 6], 1),
        (2, 3, 12, [0, 3, 4, 7, 12], 3),
        (2, 4, 20, [0, 3, 20], 6),
        (3, 2, 10, [0, 3, 10], 4),
        (4, 2, 18, [0, 7, 18], 11),
    ]
    for m_v, w_v, n_v, poly_v, exp_gap0 in scaling_specs:
        Fn = make_gf2(n_v, poly_v)
        A_m, Xs_m, S_m, u_m, cols_m = build_common_V_witness(Fn, m_v, w_v, seed=17 + m_v * 10 + w_v)
        k_pts = w_v ** m_v
        W_idx = [(k,) * m_v for k in range(k_pts)]
        verify_delta_rank(Fn, [gab_G(Fn, Xs_m[i], 2, w_v) for i in range(m_v)], W_idx, k_pts)
        verify_delta_rank(Fn, [rs_G(Fn, Xs_m[i], w_v) for i in range(m_v)], W_idx, k_pts)
        # Verify shifted space rank at c=0 (h = (2w)^m) equals binom(w + m - 1, m)
        Gu = gab_G(Fn, u_m, 2, w_v)
        rk_sh0 = verify_delta_rank(Fn, [Gu] * m_v, W_idx, math.comb(w_v + m_v - 1, m_v))
        gap0 = k_pts - rk_sh0
        assert gap0 == exp_gap0
        # Direct computation dim(B cap F^Z) - dim L on the actual sets (m <= 3), which must equal gap0
        direct = None
        if m_v <= 3:
            cons_d = [((i,), [(a,) for a in range(w_v)]) for i in range(m_v)] + [(tuple(range(m_v)), [(w_v + k,) * m_v for k in range(k_pts)])]
            _, _, direct = dual_gap_direct(Fn, [gab_G(Fn, S_m[i], 2, 2 * w_v) for i in range(m_v)], cons_d)
            assert direct == gap0, f"direct gap {direct} != {gap0}"
            if (m_v, w_v) == (2, 2):
                # Theorem 6(2) for h < 2w (Corollary 7(a)): gap >= w^m - binom(h^+ + m - 1, m) > 0
                for hh in range(1, 2 * w_v):
                    _, _, dh = dual_gap_direct(Fn, [gab_G(Fn, S_m[i], 2, hh) for i in range(m_v)], cons_d)
                    hp = max(hh - w_v, 0)
                    assert dh >= k_pts - math.comb(hp + m_v - 1, m_v) and dh > 0, (hh, dh)
                    SUMMARY.setdefault("below_2w", []).append([hh, dh])
        # Check c=1 bound (h = (2w+1)^m) where binom(w + m, m) < w^m
        sym_c1 = math.comb(w_v + m_v, m_v)
        if sym_c1 < k_pts:
            # Verify c=1 shifted rank <= sym_c1 directly!
            Gu1 = gab_G(Fn, u_m, 2, w_v + 1)
            mons1 = list(product(range(w_v + 1), repeat=m_v))
            M1 = []
            for k in range(k_pts):
                row = []
                for e in mons1:
                    val = 1
                    for i in range(m_v):
                        val = Fn.mul(val, Gu1[e[i]][k])
                    row.append(val)
                M1.append(row)
            rk_sh1 = rref_F(Fn, M1, len(mons1))[0]
            assert rk_sh1 <= sym_c1 < k_pts
            gap1, bound1 = k_pts - rk_sh1, k_pts - sym_c1
            if m_v <= 3:
                _, _, direct1 = dual_gap_direct(Fn, [gab_G(Fn, S_m[i], 2, 2 * w_v + 1) for i in range(m_v)], cons_d)
                assert direct1 == gap1, f"direct gap {direct1} != {gap1} at c = 1"
            c1_str = f", gap {gap1} at c = 1"
        else:
            gap1, bound1 = None, None
            c1_str = ""
        SUMMARY["scaling"].append(dict(field=f"GF(2^{n_v})", q=2, m=m_v, w=w_v, n=n_v, delta=k_pts, rs_delta=k_pts, gap0=gap0, direct0=direct, bound0=k_pts - math.comb(w_v + m_v - 1, m_v), gap1=gap1, bound1=bound1))
        how = "; direct dim(B cap F^Z) - dim L agrees" if direct is not None else "; gap = w^m - rank of the restriction of E_0 (proof of Theorem 6)"
        print(f"ok 5d. m = {m_v}, w = {w_v}, GF(2^{n_v}): linearized and ordinary delta ranks {k_pts}/{k_pts}, gap {gap0} at c = 0{c1_str}{how}")

    # 5e. Verify multilinearity polarization identity on a random bilinearized/trilinearized F over GF(2^6) & GF(3^4)
    for F, q, m_p, x0_p, v_p in [
        (F64, 2, 3, [5, 9, 13], [1, 2, 4]),
        (F81, 3, 3, [4, 7, 11], [1, 3, 9]),
    ]:
        # Random F in L_{<2}^3
        rng = random.Random(31)
        coeffs = {e: rng.randrange(1, F.size) for e in product(range(2), repeat=m_p)}
        def eval_F(pt):
            acc = 0
            for e, ce in coeffs.items():
                val = ce
                for i in range(m_p):
                    val = F.mul(val, F.frob(pt[i], q, e[i]))
                acc = F.add(acc, val)
            return acc
        lhs = 0
        for mask in range(1 << m_p):
            bits = [(mask >> i) & 1 for i in range(m_p)]
            pt = [F.add(x0_p[i], v_p[i]) if bits[i] else x0_p[i] for i in range(m_p)]
            term = eval_F(pt)
            if (m_p - sum(bits)) % 2 == 1:
                term = F.neg(term)
            lhs = F.add(lhs, term)
        assert lhs == eval_F(v_p)
    print("ok 5e. inclusion-exclusion identity of the proof of Theorem 6 over GF(2^6) and GF(3^4)")

    # --- 6. Proposition 9: Non-commutative Free Ore Evaluation Slice-Rank Asymmetry ---
    for lbl, F, q, base in [
        ("GF64-q2", F64, 2, [1, 2, 4, 8, 16]),
        ("GF81-q3", F81, 3, [1, 3, 9, 27]),
    ]:
        S_o = [F.div(F.frob(x, q, 1), x) for x in base]
        nS = len(S_o)
        for h1, h2 in [(1, 3), (2, 2), (2, 3), (3, 2)]:
            mons = list(product(range(h1), range(h2)))
            M1 = [[F.mul(norm_q(F, S_o[0], q, e1), F.frob(norm_q(F, a2, q, e2), q, e1)) for e1, e2 in mons] for a2 in S_o]
            M2 = [[F.mul(norm_q(F, a1, q, e1), F.frob(norm_q(F, S_o[0], q, e2), q, e1)) for e1, e2 in mons] for a1 in S_o]
            rk1 = rref_F(F, M1, len(mons))[0]
            rk2 = rref_F(F, M2, len(mons))[0]
            ub1 = min(nS, 1 + h1 * (h2 - 1))
            assert rk1 <= ub1 and rk2 == min(nS, h1)
            if lbl == "GF64-q2":
                assert rk1 == ub1  # exact saturation on GF(2^6) witness!
    print("ok 6. Proposition 9 slice ranks: upper bound attained for 4 pairs over GF(2^6), upper bound holds over GF(3^4)")

    return 0


def run_mutate():
    """Run 4 false-claim mutants; each MUST fail its assertion (so this exits 1)."""
    F16 = make_gf2(4, [0, 1, 4])
    F64 = make_gf2(6, [0, 1, 6])
    B4 = [1, 2, 4, 8]
    killed = []

    # Mutant 1: claiming h_i = |T_i| - 1 suffices in Proposition 2
    try:
        cons_sh3 = [((0, 1), [(0, 0), (1, 0)]), ((0, 2), [(2, 0)])]
        verify_theorem1_case(F16, [gab_G(F16, B4, 2, 2), gab_G(F16, B4, 2, 4), gab_G(F16, B4, 2, 4)], cons_sh3, "M1", expect_gap=0, check_lifter=False)
    except AssertionError:
        killed.append("M1_drop_support_bound")

    # Mutant 2: claiming h_i = sum w_alpha suffices for Gabidulin codes (refuted by Theorem 6)
    try:
        F64_w, S1_r1, S2_r1, _ = build_gf2_r1_w2_witness()
        cons_r1 = [((0,), [(0,)]), ((1,), [(0,)]), ((0, 1), [(i, i) for i in range(1, 5)])]
        _, _, gp = dual_gap_direct(F64_w, [gab_G(F64_w, S1_r1, 2, 3), gab_G(F64_w, S2_r1, 2, 3)], cons_r1)
        assert gp == 0, f"gap={gp}"
    except AssertionError:
        killed.append("M2_gabidulin_sum_threshold")

    # Mutant 3: omitting the Frobenius shift q^{-(h-1)} in the Gabidulin dual
    try:
        S5 = [1, 2, 4, 8, 16]
        v = nullspace_F(F64, gab_G(F64, S5, 2, 4), 5)[0]
        assert check_orthogonal_exact(F64, gab_G(F64, S5, 2, 3), gab_G(F64, v, 2, 2))
    except AssertionError:
        killed.append("M3_drop_gab_dual_frob_shift")

    # Mutant 4: claiming free Ore X_1-slice has rank <= h_2
    try:
        B5 = [1, 2, 4, 8, 16]
        S_o = [F64.div(F64.frob(x, 2, 1), x) for x in B5]
        h1, h2 = 2, 3
        mons = list(product(range(h1), range(h2)))
        M1 = [[F64.mul(norm_q(F64, S_o[0], 2, e1), F64.frob(norm_q(F64, a2, 2, e2), 2, e1)) for e1, e2 in mons] for a2 in S_o]
        rk1 = rref_F(F64, M1, len(mons))[0]
        assert rk1 <= h2, f"rk1={rk1} > h2={h2}"
    except AssertionError:
        killed.append("M4_free_ore_slice_sym")

    assert len(killed) == 4, f"only {len(killed)} of 4 false statements rejected: {killed}"
    print(f"all 4 false statements rejected by assertions: {', '.join(killed)}")
    return 0


SUMMARY = {"scaling": []}

if __name__ == "__main__":
    if "--mutate" in sys.argv:
        sys.exit(run_mutate())
    t0 = time.time()
    nbase = run_base()
    run_full()
    SUMMARY["lift_vectors"], SUMMARY["lift_cases"] = LIFT_COUNT
    print(f"explicit lift run on {LIFT_COUNT[0]} basis vectors of compatible data in {LIFT_COUNT[1]} cases")
    print("SUMMARY " + json.dumps(SUMMARY, sort_keys=True))
    print("all assertions held: Propositions 2, 4, 9, Corollaries 3, 8 and Theorem 6 on every tested case")
