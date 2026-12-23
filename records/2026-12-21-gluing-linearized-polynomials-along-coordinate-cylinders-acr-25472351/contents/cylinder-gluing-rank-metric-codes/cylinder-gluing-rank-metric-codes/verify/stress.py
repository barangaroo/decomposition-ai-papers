#!/usr/bin/env python3
"""Stress tests for the paper "Gluing data on coordinate cylinders with Gabidulin and sum-rank codes".

This file tries to break the results by routes independent of verify/check.py: its own GF(p^n)
arithmetic (polynomial-ring representation), different irreducible polynomials, its own
construction of the Theorem 6 witnesses (following the proof step by step), the gap computed
directly as dim(B cap F^Z) - dim L and as dim Compat - dim im(res_Z), with dim Compat computed
from its definition (not through Lemma 1), and free skew polynomials
evaluated by actual right division instead of the closed formula. It also checks boundary cases
and runs mutation tests: altered copies of check.py, each of which must fail, and the false
statements of check.py --mutate. Every check asserts; the last line is printed only if all hold.
Requires Python 3 (standard library). Refuses to run under python -O.
"""
import math
import random
import time
from itertools import product
import os
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


# ---------------------------------------------------------------------------
# Independent polynomial-ring GF(p^n) arithmetic
# ---------------------------------------------------------------------------
def poly_trim(a, p):
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_mod(a, m, p):
    a = poly_trim(a, p)
    dm = len(m) - 1
    inv_lm = pow(m[-1], p - 2, p)
    while len(a) - 1 >= dm:
        lead = (a[-1] * inv_lm) % p
        shift = len(a) - 1 - dm
        for i in range(dm + 1):
            a[shift + i] = (a[shift + i] - lead * m[i]) % p
        a = poly_trim(a, p)
    return a


def poly_mul(a, b, p):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res, p)


def poly_gcd(a, b, p):
    a, b = poly_trim(a, p), poly_trim(b, p)
    while b:
        a, b = b, poly_mod(a, b, p)
    if a:
        inv = pow(a[-1], p - 2, p)
        a = [(c * inv) % p for c in a]
    return a


def is_irred(m, p):
    n = len(m) - 1
    if n <= 0 or m[-1] % p == 0:
        return False
    # Check gcd(X^{p^k} - X, m) == 1 for 1 <= k <= n // 2
    x = [0, 1]
    cur = x[:]
    for k in range(1, n // 2 + 1):
        # cur = cur^p mod m
        base = cur[:]
        e = p
        nxt = [1]
        while e:
            if e & 1:
                nxt = poly_mod(poly_mul(nxt, base, p), m, p)
            base = poly_mod(poly_mul(base, base, p), m, p)
            e >>= 1
        cur = nxt
        diff = cur[:]
        while len(diff) < 2:
            diff.append(0)
        diff[1] = (diff[1] - 1) % p
        if len(poly_gcd(diff, m, p)) > 1:
            return False
    return True


def find_alt_irred(p, n, skip_polys=()):
    """Deterministically find an irreducible monic poly of deg n over GF(p), skipping given ones."""
    skip = {tuple(s) for s in skip_polys}
    # Try sparse trinomials / pentanomials first, then sequential
    for c0 in range(1, p):
        for i in range(1, n):
            m = [0] * (n + 1)
            m[0] = c0
            m[i] = 1
            m[n] = 1
            if tuple(m) not in skip and is_irred(m, p):
                return m
        for i in range(1, n):
            for c1 in range(1, p):
                m = [0] * (n + 1)
                m[0] = c0
                m[i] = c1
                m[n] = 1
                if tuple(m) not in skip and is_irred(m, p):
                    return m
    # General search
    rng = random.Random(1000 + p * 31 + n)
    while True:
        m = [rng.randrange(1, p)] + [rng.randrange(0, p) for _ in range(n - 1)] + [1]
        if tuple(m) not in skip and is_irred(m, p):
            return m


class Field:
    def __init__(self, p, mod):
        assert is_irred(mod, p), f"Not irreducible: {mod} over GF({p})"
        self.p = p
        self.mod = mod
        self.n = len(mod) - 1
        self.size = p ** self.n
        self._p_pow = [p ** i for i in range(self.n)]

    def enc(self, poly):
        v = 0
        for i, c in enumerate(poly):
            if c:
                v += (c % self.p) * self._p_pow[i]
        return v

    def dec(self, x):
        out = []
        p = self.p
        while x:
            out.append(x % p)
            x //= p
        return out

    def add(self, a, b):
        if self.p == 2:
            return a ^ b
        da, db = self.dec(a), self.dec(b)
        L = max(len(da), len(db))
        p = self.p
        res = [((da[i] if i < len(da) else 0) + (db[i] if i < len(db) else 0)) % p for i in range(L)]
        return self.enc(poly_trim(res, p))

    def neg(self, a):
        if self.p == 2 or a == 0:
            return a
        return self.enc([(self.p - c) % self.p for c in self.dec(a)])

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        if self.p == 2:
            n = self.n
            mm = sum((1 << i) for i in range(n + 1) if self.mod[i])
            res = 0
            while b:
                if b & 1:
                    res ^= a
                b >>= 1
                a <<= 1
                if a & (1 << n):
                    a ^= mm
            return res
        return self.enc(poly_mod(poly_mul(self.dec(a), self.dec(b), self.p), self.mod, self.p))

    def pow(self, a, e):
        assert e >= 0
        res = 1
        base = a
        while e:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def inv(self, a):
        if a == 0:
            raise ZeroDivisionError
        return self.pow(a, self.size - 2)

    def div(self, a, b):
        return self.mul(a, self.inv(b))

    def frob(self, a, q, k=1):
        """Compute a^{q^k} for any integer k (including negative!)."""
        if a == 0 or a == 1:
            return a
        # Reduce k modulo extension degree [F:F_q]
        r = 1
        deg = 0
        while True:
            r *= q
            deg += 1
            if r == self.size:
                break
            assert r < self.size, f"F_{q} is not a subfield of GF({self.p}^{self.n})"
        kk = k % deg
        if kk == 0:
            return a
        return self.pow(a, q ** kk)

    def norm_Fq(self, a, q):
        r = 1
        deg = 0
        while r < self.size:
            r *= q
            deg += 1
        assert r == self.size
        return self.pow(a, (self.size - 1) // (q - 1))

    def skew_norm(self, a, q, e):
        res = 1
        cur = a
        for _ in range(e):
            res = self.mul(res, cur)
            cur = self.frob(cur, q, 1)
        return res

    def basis_over_Fp(self):
        return [self.p ** i for i in range(self.n)]

    def vec_Fp(self, a):
        d = self.dec(a)
        return d + [0] * (self.n - len(d))

    def indep_Fq(self, elems, q):
        """Exact linear independence over F_q (where q = p^s)."""
        if not elems:
            return True
        if q == self.p:
            # RREF over F_p
            rows = [self.vec_Fp(x) for x in elems]
            return rref_modp(rows, self.n, self.p)[0] == len(elems)
        # Find subfield F_q = {x : x^q = x}
        fq = [x for x in range(self.size) if self.pow(x, q) == x]
        assert len(fq) == q
        # Build F_q-basis of F by greedy expansion, then coordinate vectors over F_q
        fq_basis = []
        span = {0}
        for b in self.basis_over_Fp():
            if b not in span:
                fq_basis.append(b)
                new_span = set(span)
                for s in span:
                    for c in fq:
                        if c:
                            new_span.add(self.add(s, self.mul(c, b)))
                span = new_span
        assert len(span) == self.size
        # Map each element to F_q coordinates
        coord_map = {0: (0,) * len(fq_basis)}
        def fill(idx, acc, tup):
            if idx == len(fq_basis):
                coord_map[acc] = tup
                return
            for c in fq:
                fill(idx + 1, self.add(acc, self.mul(c, fq_basis[idx])), tup + (c,))
        fill(0, 0, ())
        rows = [list(coord_map[x]) for x in elems]
        return rref_F(self, rows, len(fq_basis))[0] == len(elems)


def rref_modp(rows, ncols, p):
    mat = [r[:] for r in rows]
    piv = 0
    pcols = []
    for c in range(ncols):
        hit = next((r for r in range(piv, len(mat)) if mat[r][c] % p != 0), None)
        if hit is None:
            continue
        mat[piv], mat[hit] = mat[hit], mat[piv]
        inv = pow(mat[piv][c] % p, p - 2, p)
        mat[piv] = [(v * inv) % p for v in mat[piv]]
        for r in range(len(mat)):
            if r != piv and mat[r][c] % p != 0:
                fac = mat[r][c] % p
                mat[r] = [(mat[r][j] - fac * mat[piv][j]) % p for j in range(ncols)]
        pcols.append(c)
        piv += 1
    return piv, pcols, mat[:piv]


def nullspace_modp(rows, ncols, p):
    rk, pcols, rr = rref_modp(rows, ncols, p)
    free = [c for c in range(ncols) if c not in pcols]
    out = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for ri, pc in enumerate(pcols):
            v[pc] = (-rr[ri][fc]) % p
        out.append(v)
    return out


def rref_F(F, rows, ncols):
    mat = [r[:] for r in rows]
    piv = 0
    pcols = []
    for c in range(ncols):
        hit = next((r for r in range(piv, len(mat)) if mat[r][c] != 0), None)
        if hit is None:
            continue
        mat[piv], mat[hit] = mat[hit], mat[piv]
        inv = F.inv(mat[piv][c])
        rowp = [F.mul(v, inv) if v else 0 for v in mat[piv]]
        mat[piv] = rowp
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
        v = [0] * ncols
        v[fc] = 1
        for ri, pc in enumerate(pcols):
            if rr[ri][fc]:
                v[pc] = F.neg(rr[ri][fc])
        basis.append(v)
    return basis


def same_subspace(F, A_rows, B_rows):
    if not A_rows and not B_rows:
        return True
    ncols = len((A_rows or B_rows)[0])
    ra, pa, rra = rref_F(F, A_rows, ncols)
    rb, pb, rrb = rref_F(F, B_rows, ncols)
    return ra == rb and pa == pb and rra == rrb


def dot_F(F, u, v):
    acc = 0
    for x, y in zip(u, v):
        if x and y:
            acc = F.add(acc, F.mul(x, y))
    return acc


def invert_F(F, M):
    n = len(M)
    aug = [M[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    rk, pcols, rr = rref_F(F, aug, 2 * n)
    if rk < n or pcols[:n] != list(range(n)):
        raise ValueError("singular")
    return [row[n:] for row in rr]


def gab_mat(F, S, q, h):
    return [[F.frob(s, q, e) for s in S] for e in range(h)]


def rs_mat(F, S, h):
    return [[F.pow(s, e) for s in S] for e in range(h)]


def lrs_mat(F, pts, q, h):
    return [[F.mul(F.skew_norm(b, q, e), F.frob(a, q, e)) for (a, b) in pts] for e in range(h)]


def skew_mat(F, S, q, h):
    return [[F.skew_norm(s, q, e) for s in S] for e in range(h)]


def direct_dual_and_compat(F, A_list, constraints, sizes=None):
    """Compute (dim B cap F^Z, dim L, dim Compat, dim im res_Z, gap) directly.
    sizes may be given explicitly (needed when some A_i has dimension 0)."""
    m = len(A_list)
    if sizes is None:
        sizes = [len(A[0]) for A in A_list]
    B_list = [nullspace_F(F, A, sizes[i]) if A else [[1 if r == c else 0 for c in range(sizes[i])] for r in range(sizes[i])] for i, A in enumerate(A_list)]
    Z = set()
    for I, W in constraints:
        Ic = [i for i in range(m) if i not in I]
        for p in W:
            for rest in product(*[range(sizes[i]) for i in Ic]):
                pt = [0] * m
                for k, i in enumerate(I):
                    pt[i] = p[k]
                for k, i in enumerate(Ic):
                    pt[i] = rest[k]
                Z.add(tuple(pt))
    Z = sorted(Z)
    zidx = {pt: k for k, pt in enumerate(Z)}
    nZ = len(Z)

    L_rows = []
    for I, W in constraints:
        Ic = [i for i in range(m) if i not in I]
        for p in W:
            for j in Ic:
                other = [i for i in Ic if i != j]
                for rest in product(*[range(sizes[i]) for i in other]):
                    for b in B_list[j]:
                        row = [0] * nZ
                        for xj in range(sizes[j]):
                            if b[xj]:
                                pt = [0] * m
                                for k, i in enumerate(I):
                                    pt[i] = p[k]
                                for k, i in enumerate(other):
                                    pt[i] = rest[k]
                                pt[j] = xj
                                row[zidx[tuple(pt)]] = b[xj]
                        L_rows.append(row)
    dim_L = rref_F(F, L_rows, nZ)[0] if L_rows else 0
    dim_Compat = nZ - dim_L  # L^perp cap F^Z = Compat by Lemma 1; compared with compat_primal() in gap_both_ways

    # Tensor eval matrix on Z (rows = points of Z, cols = basis of tensor A_i)
    dims = [len(A) for A in A_list]
    mons = list(product(*[range(d) for d in dims]))
    ev = []
    for pt in Z:
        row = []
        for e in mons:
            v = 1
            for i in range(m):
                v = F.mul(v, A_list[i][e[i]][pt[i]])
                if not v:
                    break
            row.append(v)
        ev.append(row)
    dim_im = rref_F(F, ev, len(mons))[0] if ev else 0
    dim_BhZ = nZ - dim_im
    return dim_BhZ, dim_L, dim_Compat, dim_im, dim_BhZ - dim_L


def eval_tau_subspace(F, q, A, x):
    """tau_V(x) by the recursion of Lemma 5, compared with prod_{v in V}(x - v) when V is small."""
    # Build subspace V by enumerating F_q-linear combinations
    fq = [c for c in range(F.size) if F.pow(c, q) == c]
    assert len(fq) == q
    if len(A) <= 3 and q ** len(A) <= 64:
        V = {0}
        for a in A:
            V = {F.add(v, F.mul(c, a)) for v in V for c in fq}
        prod_val = 1
        for v in V:
            prod_val = F.mul(prod_val, F.sub(x, v))
        # Inductive formula
        def ind_eval(basis, t):
            if not basis:
                return t
            prev_t = ind_eval(basis[:-1], t)
            prev_a = ind_eval(basis[:-1], basis[-1])
            assert prev_a != 0
            return F.sub(F.pow(prev_t, q), F.mul(F.pow(prev_a, q - 1), prev_t))
        iv = ind_eval(A, x)
        assert iv == prod_val, f"tau mismatch: {iv} != {prod_val}"
        return iv
    # Larger V: inductive formula only
    def ind_eval(basis, t):
        if not basis:
            return t
        prev_t = ind_eval(basis[:-1], t)
        prev_a = ind_eval(basis[:-1], basis[-1])
        assert prev_a != 0
        return F.sub(F.pow(prev_t, q), F.mul(F.pow(prev_a, q - 1), prev_t))
    return ind_eval(A, x)


def build_theorem2_from_scratch(F, q, m, w, A, require_rs=False, seed=42):
    """Independent construction following the proof of Theorem 6 step by step."""
    assert F.indep_Fq(A, q) and len(A) == w
    # Compute linear map tau on F_p-basis (since q = p here for p-prime cases)
    assert q == F.p
    tau_cols = [eval_tau_subspace(F, q, A, b) for b in F.basis_over_Fp()]
    # Find image basis and preimages via F_p linear algebra
    M = [[F.vec_Fp(tau_cols[j])[i] for j in range(F.n)] for i in range(F.n)]
    # Augment with I_n to track preimages
    # Perform column ops: keep pairs (image_vec, preimage_vec)
    pairs = [(F.vec_Fp(tau_cols[j]), [1 if i == j else 0 for i in range(F.n)]) for j in range(F.n)]
    piv_basis = []
    ker_basis = []
    for img, pre in pairs:
        img, pre = img[:], pre[:]
        for pc, pimg, ppre in piv_basis:
            if img[pc]:
                fac = img[pc]
                img = [(img[i] - fac * pimg[i]) % F.p for i in range(F.n)]
                pre = [(pre[i] - fac * ppre[i]) % F.p for i in range(F.n)]
        pc = next((i for i in range(F.n) if img[i]), None)
        if pc is None:
            ker_basis.append(pre)
        else:
            inv = pow(img[pc], F.p - 2, F.p)
            img = [(v * inv) % F.p for v in img]
            pre = [(v * inv) % F.p for v in pre]
            piv_basis.append((pc, img, pre))
    assert len(ker_basis) == w
    assert len(piv_basis) == F.n - w
    k_pts = w ** m
    assert len(piv_basis) >= k_pts
    u_list = [F.enc(pimg) for _, pimg, _ in piv_basis[:k_pts]]
    x0_list = [F.enc(ppre) for _, _, ppre in piv_basis[:k_pts]]
    for u, x0 in zip(u_list, x0_list):
        assert eval_tau_subspace(F, q, A, x0) == u
    assert F.indep_Fq(u_list, q)

    # Enumerate V (or sample if large)
    V_list = []
    for coeffs in product(range(q), repeat=w):
        val = 0
        for c, a in zip(coeffs, A):
            if c:
                val = F.add(val, F.mul(c, a))
        V_list.append(val)
    assert len(V_list) == q ** w
    for v in V_list:
        assert eval_tau_subspace(F, q, A, v) == 0

    mons = list(product(range(w), repeat=m))
    rng = random.Random(seed)
    rows_gab = []
    rows_rs = []
    Xs = [[] for _ in range(m)]
    for k in range(k_pts):
        # Strictly follow proof: pick nonzero F in L_{<(w,...,w)} vanishing on p_1,...,p_{k-1}
        ns = nullspace_F(F, rows_gab, k_pts) if rows_gab else [[1] + [0] * (k_pts - 1)]
        F_vec = ns[0]
        assert any(F_vec)
        chosen = None
        if (len(V_list) ** m) <= 4096:
            cands = product(V_list, repeat=m)
        else:
            cands = (tuple(rng.choice(V_list) for _ in range(m)) for _ in range(1000))
        for vs in cands:
            pt = [F.add(x0_list[k], vs[i]) for i in range(m)]
            pws = [[F.frob(pt[i], q, e) for e in range(w)] for i in range(m)]
            rvec = []
            for e in mons:
                val = 1
                for i in range(m):
                    val = F.mul(val, pws[i][e[i]])
                rvec.append(val)
            if dot_F(F, F_vec, rvec) == 0:
                continue
            if require_rs:
                rpws = [[F.pow(pt[i], e) for e in range(w)] for i in range(m)]
                rs_vec = []
                for e in mons:
                    val = 1
                    for i in range(m):
                        val = F.mul(val, rpws[i][e[i]])
                    rs_vec.append(val)
                if rref_F(F, rows_rs + [rs_vec], k_pts)[0] != k + 1:
                    continue
                chosen = (pt, rvec, rs_vec)
                break
            else:
                chosen = (pt, rvec, None)
                break
        assert chosen is not None, f"Failed to find v_k at k={k}"
        pt, rvec, rs_vec = chosen
        rows_gab.append(rvec)
        if require_rs:
            rows_rs.append(rs_vec)
        for i in range(m):
            Xs[i].append(pt[i])

    # Verify explicit delta interpolants by inverting the w^m x w^m evaluation matrix!
    inv_gab = invert_F(F, rows_gab)
    for idx in range(k_pts):
        coeffs = [inv_gab[j][idx] for j in range(k_pts)]
        for j in range(k_pts):
            val = dot_F(F, rows_gab[j], coeffs)
            assert val == (1 if j == idx else 0)
    # Verify NO delta interpolant of q-degree < w-1 exists in var 0 (dim = (w-1)*w^{m-1} < w^m)
    if w >= 2:
        small_mons = [e for e in mons if e[0] < w - 1]
        assert len(small_mons) < k_pts

    S_list = [A + Xs[i] for i in range(m)]
    for i in range(m):
        assert F.indep_Fq(S_list[i], q), f"S_{i} not F_q-indep"
        assert len(set(S_list[i])) == w + k_pts
        for k in range(k_pts):
            assert Xs[i][k] not in A
            assert eval_tau_subspace(F, q, A, Xs[i][k]) == u_list[k]
    return S_list, Xs, u_list, rows_gab, rows_rs


def compat_primal(F, A_list, constraints, sizes):
    """dim Compat computed from its definition (slices of g lie in tensor products of the A_j),
    without parity checks: unknowns are the values of g on Z and the coefficients of every slice in
    the tensor basis of the generator rows; Compat is the projection of the solution space to the
    g-part, and that projection is injective because generator rows are independent."""
    m = len(A_list)
    Z = set()
    for I, W in constraints:
        Ic = [i for i in range(m) if i not in I]
        for p in W:
            for rest in product(*[range(sizes[i]) for i in Ic]):
                pt = [0] * m
                for k, i in enumerate(I):
                    pt[i] = p[k]
                for k, i in enumerate(Ic):
                    pt[i] = rest[k]
                Z.add(tuple(pt))
    Z = sorted(Z)
    zidx = {pt: k for k, pt in enumerate(Z)}
    blocks = []
    ncoef = 0
    for I, W in constraints:
        Ic = [i for i in range(m) if i not in I]
        if not Ic:
            continue
        mons = list(product(*[range(len(A_list[i])) for i in Ic]))
        for p in W:
            blocks.append((I, Ic, p, mons, len(Z) + ncoef))
            ncoef += len(mons)
    nun = len(Z) + ncoef
    eqs = []
    for I, Ic, p, mons, off in blocks:
        for rest in product(*[range(sizes[i]) for i in Ic]):
            pt = [0] * m
            for k, i in enumerate(I):
                pt[i] = p[k]
            for k, i in enumerate(Ic):
                pt[i] = rest[k]
            row = [0] * nun
            row[zidx[tuple(pt)]] = 1
            for c, e in enumerate(mons):
                v = 1
                for k, i in enumerate(Ic):
                    v = F.mul(v, A_list[i][e[k]][rest[k]])
                    if not v:
                        break
                if v:
                    row[off + c] = F.neg(v)
            eqs.append(row)
    rk = rref_F(F, eqs, nun)[0] if eqs else 0
    return nun - rk


COUNTS = {"dual": 0, "gap": 0, "boundary": 0, "mutations": 0, "ore": 0}


def section_duals():
    configs = [
        ("GF(2^5) q=2", Field(2, find_alt_irred(2, 5, [[1, 0, 1, 0, 0, 1]])), 2, [1, 2, 4, 8, 16]),
        ("GF(2^6) q=2", Field(2, find_alt_irred(2, 6, [[1, 1, 0, 0, 0, 0, 1]])), 2, [1, 2, 4, 8, 16, 32]),
        ("GF(2^6) q=4", Field(2, find_alt_irred(2, 6, [[1, 1, 0, 0, 0, 0, 1]])), 4, [1, 2, 4]),
        ("GF(3^4) q=3", Field(3, find_alt_irred(3, 4, [[2, 1, 0, 0, 1]])), 3, [1, 3, 9, 27]),
        ("GF(5^3) q=5", Field(5, find_alt_irred(5, 3)), 5, [1, 5, 25]),
    ]
    for name, F, q, S in configs:
        assert F.indep_Fq(S, q)
        nS = len(S)
        ns = nullspace_F(F, gab_mat(F, S, q, nS - 1), nS)
        assert len(ns) == 1
        v = ns[0]
        assert F.indep_Fq(v, q)  # the independence step in the proof of Proposition 4(1)
        for h in range(1, nS):
            u = [F.frob(vi, q, -(nS - h - 1)) for vi in v]
            assert same_subspace(F, nullspace_F(F, gab_mat(F, S, q, h), nS), gab_mat(F, u, q, nS - h))
            COUNTS["dual"] += 1
        assert nullspace_F(F, gab_mat(F, S, q, nS), nS) == []  # boundary h = n: dual is {0}
        COUNTS["boundary"] += 1
    print("ok duals 1: Gabidulin over GF(2^5), GF(2^6) (q = 2, 4), GF(3^4), GF(5^3), other moduli; h = n gives {0}")

    F81 = Field(3, find_alt_irred(3, 4, [[2, 1, 0, 0, 1]]))
    b2 = next(x for x in range(1, F81.size) if F81.norm_Fq(x, 3) == 2)
    blocks = [[(1, 1), (3, 1), (9, 1), (27, 1)], [(2, b2), (6, b2), (18, b2)]]
    F125 = Field(5, find_alt_irred(5, 3))
    norms = {}
    for x in range(1, F125.size):
        norms.setdefault(F125.norm_Fq(x, 5), x)
        if len(norms) == 3:
            break
    bs = list(norms.values())
    blocks5 = [[(1, bs[0]), (5, bs[0])], [(1, bs[1]), (5, bs[1]), (25, bs[1])], [(1, bs[2]), (25, bs[2])]]
    for F, q, blks in [(F81, 3, blocks), (F125, 5, blocks5)]:
        pts = [pt for b in blks for pt in b]
        nP = len(pts)
        ns = nullspace_F(F, lrs_mat(F, pts, q, nP - 1), nP)
        assert len(ns) == 1
        v = ns[0]
        for h in range(1, nP):
            s = nP - h - 1
            dpts = [(F.frob(F.mul(v[r], F.skew_norm(pts[r][1], q, s)), q, -s), F.inv(pts[r][1])) for r in range(nP)]
            off = 0
            for b in blks:
                assert F.indep_Fq([dpts[off + j][0] for j in range(len(b))], q)
                off += len(b)
            assert same_subspace(F, nullspace_F(F, lrs_mat(F, pts, q, h), nP), lrs_mat(F, dpts, q, nP - h))
            COUNTS["dual"] += 1
    print("ok duals 2: linearized Reed-Solomon, blocks 4+3 over GF(3^4) and 2+3+2 over GF(5^3), every h")

    # skew Reed-Solomon over GF(2^6), sigma = Frob_2 and sigma = Frob_4 (two conjugacy classes)
    for q_s in (2, 4):
        F64 = Field(2, find_alt_irred(2, 6, [[1, 1, 0, 0, 0, 0, 1]]))
        norms_s = {}
        for x in range(1, F64.size):
            norms_s.setdefault(F64.norm_Fq(x, q_s), x)
        b_list = list(norms_s.values())
        a_blk = [1, 2] if q_s == 4 else [1, 2, 4, 8]
        assert F64.indep_Fq(a_blk, q_s)
        if q_s == 4:  # two conjugacy classes (norms in F_4^x)
            pts_sk = [(a, b_list[0]) for a in a_blk] + [(a, b_list[1]) for a in a_blk]
        else:  # F_2^x = {1}: one class, take b = a non-trivial element of norm 1
            pts_sk = [(a, b_list[0]) for a in a_blk]
        S_skew = [F64.mul(b, F64.div(F64.frob(a, q_s, 1), a)) for a, b in pts_sk]
        nP = len(pts_sk)
        v_sk = nullspace_F(F64, lrs_mat(F64, pts_sk, q_s, nP - 1), nP)[0]
        for h in range(1, nP):
            A_sk = skew_mat(F64, S_skew, q_s, h)
            A_lrs = lrs_mat(F64, pts_sk, q_s, h)
            assert all(A_sk[r][c] == F64.div(A_lrs[r][c], pts_sk[c][0]) for r in range(h) for c in range(nP))
            s = nP - h - 1
            dpts = [(F64.frob(F64.mul(v_sk[c], F64.skew_norm(pts_sk[c][1], q_s, s)), q_s, -s), F64.inv(pts_sk[c][1])) for c in range(nP)]
            B_lrs = lrs_mat(F64, dpts, q_s, nP - h)
            B_sk = [[F64.mul(B_lrs[r][c], pts_sk[c][0]) for c in range(nP)] for r in range(nP - h)]
            assert same_subspace(F64, nullspace_F(F64, A_sk, nP), B_sk)
            COUNTS["dual"] += 1
    print("ok duals 3: skew Reed-Solomon = LRS diag(a^-1) and its dual LRS' diag(a), GF(2^6), sigma = Frob_2 (one class) and Frob_4 (two classes)")


def gap_both_ways(F, A_list, cons, primal=True):
    dB, dL, dC, dI, gp = direct_dual_and_compat(F, A_list, cons)
    if primal:
        sizes = [len(A[0]) for A in A_list]
        assert compat_primal(F, A_list, cons, sizes) == dC  # Compat from its definition = L^perp cap F^Z
    COUNTS["gap"] += 1
    return dB, dL, gp


def section_theorem6():
    F64 = Field(2, find_alt_irred(2, 6, [[1, 1, 0, 0, 0, 0, 1]]))
    S, Xs, u, _, _ = build_theorem2_from_scratch(F64, 2, 2, 2, [3, 5], require_rs=True, seed=99)
    cons2 = [((0,), [(0,), (1,)]), ((1,), [(0,), (1,)]), ((0, 1), [(k, k) for k in range(2, 6)])]
    dB, dL, gp = gap_both_ways(F64, [gab_mat(F64, S[i], 2, 4) for i in range(2)], cons2)
    _, _, gpr = gap_both_ways(F64, [rs_mat(F64, S[i], 4) for i in range(2)], cons2)
    assert gp >= 4 - math.comb(3, 2) and gp >= 1 and gpr == 0
    print(f"ok thm6 a: m = 2, w = 2, GF(2^6), V = <3, 5>: Gabidulin gap {gp} ({dB} vs {dL}), RS gap {gpr}")
    F4096 = Field(2, find_alt_irred(2, 12, [[1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1]]))
    S23, _, _, _, _ = build_theorem2_from_scratch(F4096, 2, 2, 3, [1, 4, 17], require_rs=True, seed=123)
    cons23 = [((0,), [(0,), (1,), (2,)]), ((1,), [(0,), (1,), (2,)]), ((0, 1), [(k, k) for k in range(3, 12)])]
    dB, dL, gp = gap_both_ways(F4096, [gab_mat(F4096, S23[i], 2, 6) for i in range(2)], cons23)
    _, _, gpr = gap_both_ways(F4096, [rs_mat(F4096, S23[i], 6) for i in range(2)], cons23)
    assert gp >= 9 - math.comb(4, 2) and gpr == 0
    print(f"ok thm6 b: m = 2, w = 3, GF(2^12): Gabidulin gap {gp} ({dB} vs {dL}) >= 3, RS gap {gpr}")
    F729 = Field(3, find_alt_irred(3, 6, [[1, 0, 2, 0, 0, 0, 1]]))
    S32, _, _, _, _ = build_theorem2_from_scratch(F729, 3, 2, 2, [1, 3], require_rs=True, seed=7)
    dB, dL, gp = gap_both_ways(F729, [gab_mat(F729, S32[i], 3, 4) for i in range(2)], cons2)
    _, _, gpr = gap_both_ways(F729, [rs_mat(F729, S32[i], 4) for i in range(2)], cons2)
    assert gp >= 1 and gpr == 0
    print(f"ok thm6 c: m = 2, w = 2, q = 3, GF(3^6): Gabidulin gap {gp} ({dB} vs {dL}), RS gap {gpr}")
    b2 = next(x for x in range(1, F729.size) if F729.norm_Fq(x, 3) == 2)
    pts1 = [(a, 1) for a in S32[0]] + [(1, b2)]
    pts2 = [(a, 1) for a in S32[1]] + [(1, b2)]
    dB, dL, gp = gap_both_ways(F729, [lrs_mat(F729, pts1, 3, 4), lrs_mat(F729, pts2, 3, 4)], cons2)
    assert gp >= 1
    print(f"ok thm6 d: same sets inside two-block LRS codes over GF(3^6): gap {gp} ({dB} vs {dL})")
    F1024 = Field(2, find_alt_irred(2, 10, [[1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1]]))
    S3b, _, _, _, _ = build_theorem2_from_scratch(F1024, 2, 3, 2, [1, 2], require_rs=True, seed=55)
    cons3 = [((0,), [(0,), (1,)]), ((1,), [(0,), (1,)]), ((2,), [(0,), (1,)]), ((0, 1, 2), [(k, k, k) for k in range(2, 10)])]
    dB, dL, gp = gap_both_ways(F1024, [gab_mat(F1024, S3b[i], 2, 4) for i in range(3)], cons3)
    _, _, gpr = gap_both_ways(F1024, [rs_mat(F1024, S3b[i], 4) for i in range(3)], cons3)
    assert gp >= 8 - math.comb(4, 3) and gpr == 0
    print(f"ok thm6 e: m = 3, w = 2, GF(2^10): Gabidulin gap {gp} ({dB} vs {dL}) >= 4, RS gap {gpr}")
    # Corollary 8 (line family, m = 3), q = 3, for h_3 = 1, 4, 6 = |S_3|
    S3 = [1, 3, 9, 27, 81, 243]
    assert F729.indep_Fq(S3, 3)
    cons_l = [((0, 2), [(0, 0), (1, 0)]), ((1, 2), [(0, 0), (1, 0)]), ((0, 1), [(k, k) for k in range(2, 6)])]
    for h3 in (1, 4, 6):
        dB, dL, gp = gap_both_ways(F729, [gab_mat(F729, S32[0], 3, 4), gab_mat(F729, S32[1], 3, 4), gab_mat(F729, S3, 3, h3)], cons_l)
        _, _, gpr = gap_both_ways(F729, [rs_mat(F729, S32[0], 4), rs_mat(F729, S32[1], 4), rs_mat(F729, S3, h3)], cons_l)
        assert gp >= 4 - math.comb(3, 2) and gpr == 0
    print("ok cor8: line family m = 3, q = 3, GF(3^6), h = (4, 4, h_3) for h_3 = 1, 4, 6: Gabidulin gap >= 1, RS gap 0")
    # boundary: w = 1 gives no obstruction (bound vacuous) and gap 0
    F4 = Field(2, [1, 1, 1])
    S11, _, _, _, _ = build_theorem2_from_scratch(F4, 2, 2, 1, [1], require_rs=True, seed=1)
    _, _, gp_w1 = gap_both_ways(F4, [gab_mat(F4, S11[i], 2, 2) for i in range(2)], [((0,), [(0,)]), ((1,), [(0,)]), ((0, 1), [(1, 1)])])
    assert gp_w1 == 0
    COUNTS["boundary"] += 1
    # boundary: at h = |T_i| = w + w^m Proposition 2 applies, so the gap of the m = 2, w = 2 witness is 0
    _, _, gp_T = gap_both_ways(F64, [gab_mat(F64, S[i], 2, 6) for i in range(2)], cons2)
    assert gp_T == 0
    COUNTS["boundary"] += 1
    print("ok thm6 boundary: w = 1 gives gap 0; h = |T_i| = 6 gives gap 0 (Proposition 2)")


def ore_right_eval(F, q, word, a1, a2):
    """Remainder of the monomial word (tuple of variable indices) on right division by (X_1 - a_1, X_2 - a_2)
    in F<X_1, X_2; sigma>, sigma = Frob_q, X_i c = sigma(c) X_i: the last variable leaves a_i, which is moved
    left past the remaining len(word) - 1 variables."""
    if not word:
        return 1
    a = a1 if word[-1] == 1 else a2
    return F.mul(F.frob(a, q, len(word) - 1), ore_right_eval(F, q, word[:-1], a1, a2))


def section_ore():
    F64 = Field(2, find_alt_irred(2, 6, [[1, 1, 0, 0, 0, 0, 1]]))
    for a1, a2 in [(3, 7), (11, 19), (5, 42)]:
        for e1 in range(4):
            for e2 in range(4):
                r_div = ore_right_eval(F64, 2, (1,) * e1 + (2,) * e2, a1, a2)
                r_form = F64.mul(F64.skew_norm(a1, 2, e1), F64.frob(F64.skew_norm(a2, 2, e2), 2, e1))
                assert r_div == r_form
    S6 = [F64.div(F64.frob(b, 2, 1), b) for b in [1, 2, 4, 8, 16, 32]]
    assert len(set(S6)) == 6
    for h1, h2 in [(1, 3), (2, 2), (2, 3), (3, 2), (3, 3), (2, 4)]:
        mons = list(product(range(h1), range(h2)))
        M1 = [[ore_right_eval(F64, 2, (1,) * e1 + (2,) * e2, S6[0], a2) for e1, e2 in mons] for a2 in S6]
        M2 = [[ore_right_eval(F64, 2, (1,) * e1 + (2,) * e2, a1, S6[0]) for e1, e2 in mons] for a1 in S6]
        rk1, rk2 = rref_F(F64, M1, len(mons))[0], rref_F(F64, M2, len(mons))[0]
        assert rk2 == min(6, h1) and rk1 == min(6, 1 + h1 * (h2 - 1))
        COUNTS["ore"] += 1
    # any finite S_2 (outside the norm-one class): upper bound still holds
    F81 = Field(3, find_alt_irred(3, 4, [[2, 1, 0, 0, 1]]))
    b_neg = next(x for x in range(1, F81.size) if F81.norm_Fq(x, 3) == 2)
    S_neg = [F81.mul(b_neg, F81.div(F81.frob(x, 3, 1), x)) for x in [1, 3, 9, 27]]
    rng = random.Random(5)
    S_rand = rng.sample(range(1, F81.size), 7)
    for S_t in (S_neg, S_rand):
        for h1, h2 in [(2, 2), (2, 3), (3, 2)]:
            mons = list(product(range(h1), range(h2)))
            M1 = [[ore_right_eval(F81, 3, (1,) * e1 + (2,) * e2, S_t[0], a2) for e1, e2 in mons] for a2 in S_t]
            assert rref_F(F81, M1, len(mons))[0] <= min(len(S_t), 1 + h1 * (h2 - 1))
            COUNTS["ore"] += 1
    print("ok prop9: right-division remainders equal the closed formula; bound attained on the norm-one class of GF(2^6) (6 pairs); bound holds for other S_2 over GF(3^4)")


def section_edges():
    F5 = Field(5, [0, 1])
    A0 = [[1, 0, 1], [0, 1, 1]]
    A1 = [[1, 1, 0]]
    _, _, _, _, gp = direct_dual_and_compat(F5, [A0, A1], [((0,), [(0,), (2,)])])
    assert gp == 0  # T_2 empty: no condition on A_2
    _, _, dC, dI, gp0 = direct_dual_and_compat(F5, [[], A0], [((0, 1), [(0, 0)])], sizes=[3, 3])
    assert gp0 == 1 and dC == 1 and dI == 0  # A_1 = 0 cannot meet a point cylinder
    COUNTS["boundary"] += 2
    print("ok edges: empty T_i needs nothing; a zero code fails on a point cylinder (gap 1)")


MUTANTS = [
    ("Gabidulin dual without the Frobenius shift", "sh = frob_inv_shift(F, q, h - 1)", "sh = frob_inv_shift(F, q, h)"),
    ("LRS dual with b instead of b^-1", "F81.inv(lrs_pts[r][1]))", "lrs_pts[r][1])"),
    ("lift of Proposition 2 without the projections pi_i", "FK_cache[(K, tK)] = apply_pi_coords(F, g_slice, Kc, proj_data, Kc)", "FK_cache[(K, tK)] = g_slice"),
    ("Reed-Solomon replaced by Gabidulin in the RS comparison", "dual_gap_direct(F64_w, [rs_G(F64_w, S1_r1, 3), rs_G(F64_w, S2_r1, 3)], cons_r1)", "dual_gap_direct(F64_w, [gab_G(F64_w, S1_r1, 2, 3), gab_G(F64_w, S2_r1, 2, 3)], cons_r1)"),
    ("commutative evaluation in Proposition 9", "M1 = [[F.mul(norm_q(F, S_o[0], q, e1), F.frob(norm_q(F, a2, q, e2), q, e1)) for e1, e2 in mons] for a2 in S_o]", "M1 = [[F.mul(norm_q(F, S_o[0], q, e1), norm_q(F, a2, q, e2)) for e1, e2 in mons] for a2 in S_o]"),
    ("multiset count for c = 0 used at c = 1", "sym_c1 = math.comb(w_v + m_v, m_v)", "sym_c1 = math.comb(w_v + m_v - 1, m_v)"),
    ("all coordinates of a witness point shifted by the same element of V", "pts_k = [x0[k] ^ vs[i] for i in range(m_vars)]", "pts_k = [x0[k] ^ vs[0] for i in range(m_vars)]"),
]


def section_mutations():
    here = os.path.dirname(os.path.abspath(__file__))
    src = open(os.path.join(here, "check.py"), encoding="utf-8").read()
    with tempfile.TemporaryDirectory() as td:
        for name, old, new in MUTANTS:
            assert src.count(old) == 1, name
            path = os.path.join(td, "mutant.py")
            open(path, "w", encoding="utf-8").write(src.replace(old, new))
            r = subprocess.run([sys.executable, "-B", path], capture_output=True, text=True, timeout=300)
            assert r.returncode != 0 and ("AssertionError" in r.stderr or "RuntimeError" in r.stderr), name
            assert "all assertions held" not in r.stdout, name
            COUNTS["mutations"] += 1
    r = subprocess.run([sys.executable, "-B", os.path.join(here, "check.py"), "--mutate"], capture_output=True, text=True, timeout=300)
    assert r.returncode == 0 and "all 4 false statements rejected" in r.stdout
    COUNTS["mutations"] += 4
    # the theorem's bound itself: replacing the multiset count by w^m - 1 would claim gap >= 1 for w = 1
    assert 1 ** 2 - math.comb(1 + 0 + 2 - 1, 2) == 0
    print(f"ok mutations: {len(MUTANTS)} altered copies of check.py stop with an assertion or construction error; the 4 false statements of check.py --mutate are rejected")


if __name__ == "__main__":
    t0 = time.time()
    section_duals()
    section_theorem6()
    section_ore()
    section_edges()
    section_mutations()
    print(f"stress: all assertions held: {COUNTS['dual']} dual-code identities, {COUNTS['gap']} gap computations, "
          f"{COUNTS['ore']} skew slice ranks, {COUNTS['boundary']} boundary cases, {COUNTS['mutations']} mutations rejected")
