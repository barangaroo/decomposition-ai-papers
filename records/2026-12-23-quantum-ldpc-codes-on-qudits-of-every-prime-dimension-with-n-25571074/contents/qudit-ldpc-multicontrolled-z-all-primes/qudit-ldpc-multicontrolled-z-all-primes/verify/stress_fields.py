#!/usr/bin/env python3
"""Independent recomputation for the field case, written separately from check_fields.py (no shared code).

Checks in exact arithmetic over F_p and GF(p^d), on small instances: the signed local-view bicomplex
for all (q, j) with Reed-Solomon local codes and the signs in Dinur-Lin-Vidick (arXiv:2402.07476v3)
Claims 8.3, 8.7, 8.8 (lem:signs); CCZ_p stabilizers, teleportation and the s = 4 cubic term for
p in {3, 5, 7} (cor:distill); trace and Fourier edge cases (lem:trace, lem:fourier); prop:occupancy,
lem:moduli and lem:dlv constants. It does not check the paper's proofs or asymptotic statements.
Run: python3 -B stress_fields.py   Expected last line: stress_fields: all assertions passed
"""
from __future__ import annotations

import itertools
import math
import random
import sys
from fractions import Fraction

import common

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


# ---------------- GF(p^d) ----------------
def p_trim(a, p):
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def p_mod(a, mod, p):
    a = p_trim(a, p)
    dm = len(mod) - 1
    inv = pow(mod[-1] % p, p - 2, p)
    while len(a) - 1 >= dm:
        c = (a[-1] * inv) % p
        sh = len(a) - 1 - dm
        for i in range(dm + 1):
            a[sh + i] = (a[sh + i] - c * mod[i]) % p
        a = p_trim(a, p)
    return a


def p_mul(a, b, p):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] = (r[i + j] + x * y) % p
    return p_trim(r, p)


def find_irred(p, d):
    if d == 1:
        return [0, 1]
    for c in itertools.product(range(p), repeat=d):
        if c[0] == 0:
            continue
        f = list(c) + [1]
        ok = True
        for deg in range(1, d // 2 + 1):
            for g0 in itertools.product(range(p), repeat=deg):
                if not p_mod(f, list(g0) + [1], p):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return f
    raise RuntimeError("no irred")


class Field:
    def __init__(self, p, d):
        self.p, self.d, self.q = p, d, p ** d
        self.mod = find_irred(p, d)
        self.zero = (0,) * d
        self.one = (1,) + (0,) * (d - 1)

    def norm(self, a):
        t = tuple(x % self.p for x in a)
        return (t + (0,) * self.d)[:self.d]

    def add(self, a, b):
        return tuple((x + y) % self.p for x, y in zip(a, b))

    def mul(self, a, b):
        return self.norm(p_mod(p_mul(list(a), list(b), self.p), self.mod, self.p))

    def pow(self, a, e):
        r, b = self.one, a
        while e > 0:
            if e & 1:
                r = self.mul(r, b)
            b = self.mul(b, b)
            e >>= 1
        return r

    def inv(self, a):
        assert a != self.zero
        return self.pow(a, self.q - 2)

    def tr(self, a):
        s, cur = self.zero, a
        for _ in range(self.d):
            s = self.add(s, cur)
            cur = self.pow(cur, self.p)
        assert all(s[i] == 0 for i in range(1, self.d))
        return s[0]

    def scalar(self, c):
        return (c % self.p,) + (0,) * (self.d - 1)

    def els(self):
        return list(itertools.product(range(self.p), repeat=self.d))

    def prim(self):
        M = self.q - 1
        facs = set()
        x, k = M, 2
        while k * k <= x:
            while x % k == 0:
                facs.add(k)
                x //= k
            k += 1
        if x > 1:
            facs.add(x)
        for el in self.els():
            if el != self.zero and all(self.pow(el, M // pr) != self.one for pr in facs):
                return el
        raise RuntimeError("no prim")


def mm(A, B, p):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) % p for j in range(len(B[0]))] for i in range(len(A))]


def mT(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def kron(A, B, p):
    out = [[0] * (len(A[0]) * len(B[0])) for _ in range(len(A) * len(B))]
    for i in range(len(A)):
        for j in range(len(A[0])):
            for u in range(len(B)):
                for v in range(len(B[0])):
                    out[i * len(B) + u][j * len(B[0]) + v] = (A[i][j] * B[u][v]) % p
    return out


def eps_sign(I_f, i_new, end_bit):
    sigma = -1 if end_bit == 0 else 1
    pos = sum(1 for j in I_f if j < i_new)
    return (-1) ** pos * sigma


# ---------------- 1. lem:signs: local-view bicomplex and Claims 8.3, 8.7, 8.8 ----------------
def rs_pair(p, n, k, pts):
    # G (k x n): rows evaluate 1, U, ..., U^{k-1} on pts
    h = [[pow(c, j, p) for c in pts] for j in range(k)]
    # Dual GRS multipliers u(c) = prod_{c'!=c} (c-c')^{-1}
    us = []
    for c in pts:
        pr = 1
        for cp in pts:
            if cp != c:
                pr = (pr * (c - cp)) % p
        us.append(pow(pr, p - 2, p))
    hp = [[(us[idx] * pow(pts[idx], j, p)) % p for idx in range(n)] for j in range(n - k)]
    assert mm(h, mT(hp), p) == [[0] * (n - k) for _ in range(k)]
    return h, hp


def test_dlv_bicomplex_nonscalar(p, s, n, k):
    rng = random.Random(7000 + 101 * p + 13 * s + n)
    # Vertex-dependent diagonal rescalings of RS(pts, k)
    pts = list(range(n))
    h_base, hp_base = rs_pair(p, n, k, pts)
    h_maps, hp_maps = [], []
    for i in range(s):
        pair_h, pair_hp = [], []
        for vb in (0, 1):
            sig = [rng.randrange(1, p) for _ in range(n)]
            sig_inv = [pow(x, p - 2, p) for x in sig]
            pair_h.append([[(sig[c] * h_base[r][c]) % p for c in range(n)] for r in range(k)])
            pair_hp.append([[(sig_inv[c] * hp_base[r][c]) % p for c in range(n)] for r in range(n - k)])
            assert mm(pair_h[-1], mT(pair_hp[-1]), p) == [[0] * (n - k) for _ in range(k)]
        h_maps.append(pair_h)
        hp_maps.append(pair_hp)

    def I_of(f):
        return tuple(i for i, x in enumerate(f) if isinstance(x, tuple))

    def faces(dim):
        out = []
        for I_f in itertools.combinations(range(s), dim):
            slots = [[('e', c) for c in range(n)] if i in I_f else [0, 1] for i in range(s)]
            out.extend(itertools.product(*slots))
        return out

    def upper(f, j):
        I_f = I_of(f)
        rem = [i for i in range(s) if i not in I_f]
        need = j - len(I_f)
        if need < 0:
            return []
        out = []
        for add in itertools.combinations(rem, need):
            slots = [[f[i]] if i in I_f else ([('e', c) for c in range(n)] if i in add else [f[i]]) for i in range(s)]
            out.extend(itertools.product(*slots))
        return out

    def imm_cofaces(f):
        out = []
        for i in range(s):
            if not isinstance(f[i], tuple):
                for c in range(n):
                    nf = list(f); nf[i] = ('e', c)
                    out.append(tuple(nf))
        return out

    def imm_faces(f):
        out = []
        for i in range(s):
            if isinstance(f[i], tuple):
                for vb in (0, 1):
                    nf = list(f); nf[i] = vb
                    out.append(tuple(nf))
        return out

    def res_mat(f, fp, maps):
        diff = [i for i in range(s) if f[i] != fp[i]]
        assert len(diff) == 1
        ia = diff[0]
        vb = f[ia]
        c = fp[ia][1]
        I_f = I_of(f)
        eps = eps_sign(I_f, ia, vb)
        M = [[1]]
        for i in range(s):
            if i in I_f:
                continue
            if i == ia:
                hT = mT(maps[i][vb])
                sub = [hT[c][:]]
            else:
                d = len(maps[i][f[i]])
                sub = [[1 if a == b else 0 for b in range(d)] for a in range(d)]
            M = kron(M, sub, p)
        return eps, M

    def apply_pL(y, q, j):
        out = {}
        if j <= q:
            return out
        for f, view in y.items():
            ov = {}
            for w, vec in view.items():
                for u in imm_faces(w):
                    # Check f <= u
                    if any(u[i] != f[i] for i in range(s) if isinstance(f[i], tuple)):
                        continue
                    if any((not isinstance(f[i], tuple)) and (not isinstance(u[i], tuple)) and f[i] != u[i] for i in range(s)):
                        continue
                    eps, M = res_mat(u, w, h_maps)
                    MT = mT(M)
                    acc = ov.setdefault(u, [0] * len(MT))
                    for r in range(len(MT)):
                        acc[r] = (acc[r] + eps * sum(MT[r][cc] * vec[cc] for cc in range(len(vec)))) % p
            out[f] = ov
        return out

    def apply_Delta(y, q, j):
        out = {}
        if q >= j:
            return out
        for fp in faces(q + 1):
            ov = {}
            for f in imm_faces(fp):
                if f not in y:
                    continue
                ia = [i for i in range(s) if f[i] != fp[i]][0]
                eps = eps_sign(I_of(f), ia, f[ia])
                for u in upper(fp, j):
                    vec = y[f].get(u)
                    if vec is None:
                        continue
                    acc = ov.setdefault(u, [0] * len(vec))
                    for idx in range(len(vec)):
                        acc[idx] = (acc[idx] + eps * vec[idx]) % p
            out[fp] = ov
        return out

    def eq(a, b):
        for f in set(a) | set(b):
            va, vb = a.get(f, {}), b.get(f, {})
            for u in set(va) | set(vb):
                xa = va.get(u, [0] * len(vb.get(u, [])))
                xb = vb.get(u, [0] * len(va.get(u, [])))
                if any((t1 - t2) % p != 0 for t1, t2 in zip(xa, xb)):
                    return False
        return True

    def is_zero(a):
        return all(all(x % p == 0 for x in v) for view in a.values() for v in view.values())

    def add_views(a, b, sgn=1):
        out = {}
        for f in set(a) | set(b):
            va, vb = a.get(f, {}), b.get(f, {})
            ov = {}
            for u in set(va) | set(vb):
                xa = va.get(u, [0] * len(vb.get(u, [])))
                xb = vb.get(u, [0] * len(va.get(u, [])))
                ov[u] = [(t1 + sgn * t2) % p for t1, t2 in zip(xa, xb)]
            out[f] = ov
        return out

    # All pairs (q, j) with 0 <= q <= j <= s
    for q in range(s + 1):
        for j in range(q, s + 1):
            dim_u = k ** (s - j)
            y = {f: {u: [rng.randrange(p) for _ in range(dim_u)] for u in upper(f, j)} for f in faces(q)}
            if j > q:
                assert is_zero(apply_pL(apply_pL(y, q, j), q, j - 1)), f"pL^2!=0 ({p},{s},{q},{j})"
            if q < j:
                assert is_zero(apply_Delta(apply_Delta(y, q, j), q + 1, j)), f"Delta^2!=0 ({p},{s},{q},{j})"
            if q < j:
                assert eq(apply_pL(apply_Delta(y, q, j), q + 1, j), apply_Delta(apply_pL(y, q, j), q, j - 1)), f"commute fail ({p},{s},{q},{j})"

    # Claim 8.7 sign check with r = 1: u in T^{0, s}, z1 = Delta u in T^{1, s}, w = pL u in T^{0, s-1},
    # x1 = pL z1. The commutation gives x1 = Delta w. A second preimage z0 = w + y is built with y a
    # nonzero element of ker Delta: the local views y_f(v) = g(v) of a random global cochain g on the
    # (s-1)-faces. Then z0 - w is a Delta-cocycle and z0 + w is not (its image is 2 x1 != 0, p odd).
    dim_s = 1
    u = {f: {uu: [rng.randrange(p) for _ in range(dim_s)] for uu in upper(f, s)} for f in faces(0)}
    z1 = apply_Delta(u, 0, s)
    w = apply_pL(u, 0, s)
    x1 = apply_pL(z1, 1, s)
    assert not is_zero(x1), "need nonzero x1"
    assert eq(apply_Delta(w, 0, s - 1), x1), "x1 != Delta w"
    g_glob = {v: [rng.randrange(p) for _ in range(k)] for v in faces(s - 1)}
    g_glob[faces(s - 1)[0]][0] = 1
    y = {f: {v: g_glob[v][:] for v in upper(f, s - 1)} for f in faces(0)}
    assert not is_zero(y) and is_zero(apply_Delta(y, 0, s - 1))
    z0 = add_views(w, y, sgn=+1)
    assert eq(apply_Delta(z0, 0, s - 1), x1)
    assert is_zero(apply_Delta(add_views(z0, w, sgn=-1), 0, s - 1))
    assert not is_zero(apply_Delta(add_views(z0, w, sgn=+1), 0, s - 1)), "Claim 8.7 with + must fail for odd p"

    # Claim 8.8 sign check: y_dual in C^{s-2}(Y; F^perp), E(delta^perp y_dual) = Delta_s E(y_dual)
    def build_E(xd, q):
        Ex = {}
        for f, vec in xd.items():
            I_f = I_of(f)
            M = [[1]]
            for i in range(s):
                if i not in I_f:
                    M = kron(M, mT(hp_maps[i][f[i]]), p)
            rem = [i for i in range(s) if i not in I_f]
            ov = {}
            for r_idx, cols in enumerate(itertools.product(range(n), repeat=len(rem))):
                uu = list(f)
                for ii, idx_d in enumerate(rem):
                    uu[idx_d] = ('e', cols[ii])
                ov[tuple(uu)] = [sum(M[r_idx][cc] * vec[cc] for cc in range(len(vec))) % p]
            Ex[f] = ov
        return Ex

    for q in range(s):
        xd = {f: [rng.randrange(p) for _ in range((n - k) ** (s - q))] for f in faces(q)}
        Ex = build_E(xd, q)
        assert is_zero(apply_pL(Ex, q, s))
        dx = {}
        for f, vec in xd.items():
            for fp in imm_cofaces(f):
                eps, M = res_mat(f, fp, hp_maps)
                acc = dx.setdefault(fp, [0] * len(M))
                for r in range(len(M)):
                    acc[r] = (acc[r] + eps * sum(M[r][cc] * vec[cc] for cc in range(len(vec)))) % p
        Edx = build_E(dx, q + 1)
        assert eq(apply_Delta(Ex, q, s), Edx), f"Delta_s E != E delta^perp ({p},{s},{q})"
        # Claim 8.8 sign: Delta_s E(w) - E(delta^perp w) vanishes, Delta_s E(w) + E(delta^perp w) does not (p odd)
        if q == s - 2 and not is_zero(Edx):
            z_good = add_views(apply_Delta(Ex, q, s), Edx, sgn=-1)
            z_bad = add_views(apply_Delta(Ex, q, s), Edx, sgn=+1)
            assert is_zero(z_good) and not is_zero(z_bad), "Claim 8.8 with + must fail for odd p"

    # Claim 8.3 consistency: global 1-chain z' -> local views z -> Delta z = 0 -> partial z' = partial_L z
    z_glob = {u: [rng.randrange(p) for _ in range(k ** (s - 1))] for u in faces(1)}
    z_view = {v: {u: z_glob[u][:] for u in upper(v, 1)} for v in faces(0)}
    assert is_zero(apply_Delta(z_view, 0, 1))
    # Compute global boundary (partial z')(v) and compare with (partial_L z_view)(v)[v]
    pL_z = apply_pL(z_view, 0, 1)
    for v in faces(0):
        b_glob = [0] * (k ** s)
        for u in imm_cofaces(v):
            eps, M = res_mat(v, u, h_maps)
            MT = mT(M)
            for r in range(len(MT)):
                b_glob[r] = (b_glob[r] + eps * sum(MT[r][cc] * z_glob[u][cc] for cc in range(len(z_glob[u])))) % p
        assert b_glob == pL_z[v][v]


# ---------------- 2. cor:distill: CCZ_p twirling, teleportation, s = 4 cubic term ----------------
def test_qudit_ccz_distillation(p):
    pts = list(itertools.product(range(p), repeat=3))
    # Every state S^a Z^z |CCZ_p> is a uniform-amplitude phase state on F_p^3, stored by its
    # phase exponents mod p.
    def apply_S_vec(a, z):
        # S_i = X_i CZ_{j,k}; apply S_3^{a3} S_2^{a2} S_1^{a1} to Z^z |CCZ_p> on computational basis states
        ph = {x: (x[0] * x[1] * x[2] + sum(z[i] * x[i] for i in range(3))) % p for x in pts}
        for i in range(3):
            j, k = [t for t in range(3) if t != i]
            for _ in range(a[i]):
                nxt = {}
                for y in pts:
                    x = tuple((y[t] - (1 if t == i else 0)) % p for t in range(3))
                    nxt[y] = (ph[x] + y[j] * y[k]) % p
                ph = nxt
        return ph

    # S_i^p = I, eigenvalues omega_p^{-z_i}, p^3 distinct eigenvalue triples
    base = {x: (x[0] * x[1] * x[2]) % p for x in pts}
    for i in range(3):
        a = [0, 0, 0]
        a[i] = p
        assert apply_S_vec(a, (0, 0, 0)) == base
    seen = set()
    ev_map = {}
    for z in pts:
        evs = []
        ph_z = {x: (x[0] * x[1] * x[2] + sum(z[i] * x[i] for i in range(3))) % p for x in pts}
        for i in range(3):
            a = [0, 0, 0]
            a[i] = 1
            ph_2 = apply_S_vec(a, z)
            diffs = {(ph_2[x] - ph_z[x]) % p for x in pts}
            assert len(diffs) == 1
            ev = next(iter(diffs))
            assert ev == (-z[i]) % p
            evs.append(ev)
        seen.add(tuple(evs))
        ev_map[z] = tuple(evs)
    assert len(seen) == p ** 3

    # Twirling over a in F_p^3 multiplies the (z, z') coherence by sum_a omega_p^{a . (ev(z) - ev(z'))}.
    # The exponents a . delta are equidistributed mod p when delta != 0 (each residue p^2 times), so
    # the sum is p^3 [z = z'] because 1 + omega_p + ... + omega_p^{p-1} = 0.
    for z in pts[:8]:
        for zp in pts:
            delta = tuple((ev_map[z][i] - ev_map[zp][i]) % p for i in range(3))
            counts = [0] * p
            for a in pts:
                counts[sum(a[i] * delta[i] for i in range(3)) % p] += 1
            if z == zp:
                assert counts == [p ** 3] + [0] * (p - 1)
            else:
                assert counts == [p ** 2] * p

    # CCZ_p teleportation with CX_{x->a}^{-1} (a -> a - x), outcome m = a - x, so a = m + x, and the
    # Clifford correction CZ_{2,3}^{-m1} CZ_{1,3}^{-m2} CZ_{1,2}^{-m3} Z_1^{-m2 m3} Z_2^{-m1 m3} Z_3^{-m1 m2}
    for x in pts:
        for m in pts:
            for z in ((0, 0, 0), (1, 0, 2 % p), (p - 1, 1, p - 1)):
                a = tuple((m[i] + x[i]) % p for i in range(3))
                raw = (a[0] * a[1] * a[2] + sum(z[i] * a[i] for i in range(3))) % p
                corr = (-(m[0] * x[1] * x[2] + m[1] * x[0] * x[2] + m[2] * x[0] * x[1]
                          + m[1] * m[2] * x[0] + m[0] * m[2] * x[1] + m[0] * m[1] * x[2])) % p
                glob = (m[0] * m[1] * m[2] + sum(z[i] * m[i] for i in range(3))) % p
                expected = (x[0] * x[1] * x[2] + sum(z[i] * x[i] for i in range(3)) + glob) % p
                assert (raw + corr) % p == expected, "teleportation phase mismatch"

    # CCZ_p^c: M_c (x_1 -> c x_1) on qudit 1 turns the phase x1 x2 x3 + z.x into c x1 x2 x3 + (c z1, z2, z3).x
    for c in range(1, p):
        for x in pts:
            for z in pts[:5]:
                xp2 = ((c * x[0]) % p, x[1], x[2])
                ph2 = (xp2[0] * xp2[1] * xp2[2] + sum(z[i] * xp2[i] for i in range(3))) % p
                expected = (c * x[0] * x[1] * x[2] + c * z[0] * x[0] + z[1] * x[1] + z[2] * x[2]) % p
                assert ph2 == expected

    # s = 4: with m = (1, 0, 0, 0) the correction f(x) = prod (x_i + m_i) - prod x_i = x2 x3 x4 is
    # cubic. Its mixed third difference in (x2, x3, x4) at 0 is 1, while every polynomial of degree
    # <= 2 (a Clifford phase) has zero mixed third differences.
    m = (1, 0, 0, 0)

    def f4(xv):
        return (math.prod(xv[i] + m[i] for i in range(4)) - math.prod(xv)) % p

    third = sum((-1) ** (3 - sum(bits)) * f4((0,) + bits) for bits in itertools.product((0, 1), repeat=3)) % p
    assert third == 1
    quad = lambda xv: (xv[1] * xv[2] + 2 * xv[2] * xv[3] + xv[1]) % p
    assert sum((-1) ** (3 - sum(bits)) * quad((0,) + bits) for bits in itertools.product((0, 1), repeat=3)) % p == 0


# ---------------- 3. lem:trace and lem:fourier edge cases ----------------
def test_trace_and_fourier_edge_cases():
    for p, d in ((3, 3), (7, 2), (3, 2), (5, 2)):
        F = Field(p, d)
        if (p, d) == (3, 3):
            assert F.tr(F.one) == 0, "Tr_{F_27/F_3}(1) must be 0"
        gamma = next(el for el in F.els() if F.tr(el) == 1)
        for a in range(p):
            assert F.tr(F.mul(gamma, F.scalar(a))) == a
        M = F.q - 1
        assert M % 2 == 0 and math.gcd(p, M) == 1
    # |K| = Q^{s-1} = -1 mod p for t = 1, s = 4, so dropping |K|^{-1} is wrong
    for p in (3, 5, 7):
        F = Field(p, 1)
        M = p - 1
        t = 1
        Q = M ** t
        s = 4
        K_size = Q ** (s - 1)
        assert Q % p == p - 1
        assert K_size % p == p - 1
        assert (K_size * 1) % p != 1, "omitting |K|^{-1} must fail"
        assert (K_size * pow(K_size % p, p - 2, p)) % p == 1
        # Q e_{-alpha} = [chi_alpha], with e_beta(x) = Q^{-1} chi_beta(x)^{-1} computed from the definition
        g = F.prim()
        Q_inv = F.inv(F.scalar(Q % p))
        for a in range(M):
            for x in range(M):
                chi_ax = F.pow(g, (a * x) % M)
                chi_minus_a_x = F.pow(g, ((-a) * x) % M)
                e_minus_a_at_x = F.mul(Q_inv, F.inv(chi_minus_a_x))
                assert F.mul(F.scalar(Q % p), e_minus_a_at_x) == chi_ax


# ---------------- 4. prop:occupancy, lem:moduli, lem:dlv constants ----------------
def least_power_at_least(P, X):
    """Smallest integer ell >= 0 with P^ell >= X (exact)."""
    ell, cur = 0, 1
    while cur < X:
        cur *= P
        ell += 1
    return ell


def occupancy_holds(D, b, delta):
    """(2 D delta - 1) log b > 2 h(delta), decided in integers.

    For delta = a/N: N h(delta) = log(delta^{-a} (1 - delta)^{-(N - a)}). If e = N (2 D delta - 1) is a
    positive integer, the condition is b^e > (delta^{-a} (1 - delta)^{-(N - a)})^2, compared as Fractions.
    """
    a, N = delta.numerator, delta.denominator
    e = N * (2 * D * delta - 1)
    assert e.denominator == 1 and e > 0
    target = (delta ** (-a) * (1 - delta) ** (-(N - a))) ** 2
    return Fraction(b) ** int(e) > target


def test_params_constants_and_primorial():
    # prop:occupancy at delta = 1/10, with the exponent N = 10 (independent of the factor 5 used in
    # check_fields.py): the log 3 form holds at D = 8, the log 2 form fails at D = 8 and D = 9 and
    # holds at D = 10; the log 3 form fails at D = 7.
    delta = Fraction(1, 10)
    assert occupancy_holds(8, 3, delta)
    assert not occupancy_holds(8, 2, delta)
    assert not occupancy_holds(9, 2, delta)
    assert occupancy_holds(10, 2, delta)
    assert not occupancy_holds(7, 3, delta)
    # The same integers written out: 3^6 * 9^18 > 10^20 > 2^6 * 9^18 and 2^10 * 9^18 > 10^20
    assert 3 ** 6 * 9 ** 18 > 10 ** 20 > 2 ** 6 * 9 ** 18 and 2 ** 10 * 9 ** 18 > 10 ** 20

    # lem:moduli up to s = 12
    for s in range(3, 13):
        L_s = 1
        for q in range(2, s):
            if all(q % d != 0 for d in range(2, q)):
                L_s *= q
        for mult in range(1, 5):
            r = 1 + mult * L_s
            ms = [r + (i - 1) * L_s for i in range(1, s + 1)]
            for i in range(s):
                for j in range(i + 1, s):
                    assert math.gcd(ms[i], ms[j]) == 1
        # Degree bound D m P^(r + (s-1) L_s - ell_0) <= P^r / (20 (2s+1) P), where ell_0 is the least
        # integer with P^ell_0 >= 20 (2s+1) D P^(1 + (s-1) L_s) m, for P in {2, 3, 5} and D = 10
        for P in (2, 3, 5):
            D = 10
            r = 1 + 20 * L_s
            ms = [r + (i - 1) * L_s for i in range(1, s + 1)]
            m = math.prod(ms)
            ell_0 = least_power_at_least(P, 20 * (2 * s + 1) * D * (P ** (1 + (s - 1) * L_s)) * m)
            exponent = r + (s - 1) * L_s - ell_0
            assert exponent >= 0
            lhs = D * m * (P ** exponent)
            rhs = Fraction(P ** r, 20 * (2 * s + 1) * P)
            assert lhs <= rhs
            # Parameter inequalities n/2 - u >= n/(2(2s+1)), 1 - u/n - 1/(2(2s+1)) >= 1/2, k >= n/(2s+2)
            for n in range((2 * s + 1) * (2 * s + 2), (2 * s + 1) * (2 * s + 2) + 40):
                k = n // (2 * s + 1)
                u = s * (k - 1) + 1
                assert Fraction(n, 2) - u >= Fraction(n, 2 * (2 * s + 1))
                assert Fraction(1) - Fraction(u, n) - Fraction(1, 2 * (2 * s + 1)) >= Fraction(1, 2)
                assert k >= Fraction(n, 2 * s + 2)

    # lem:dlv constants for s = 3..6
    for s in (3, 4, 5, 6):
        # Denominators 2 s^2 2^{s^2+3s} and 2 s^2 2^{s^2+5s}; at s = 3 they are 18 * 2^18 and 18 * 2^24
        c1_den = 2 * s * s * (2 ** (s * s + 3 * s))
        c2_den = 2 * s * s * (2 ** (s * s + 5 * s))
        if s == 3:
            assert c1_den == 18 * 2 ** 18
            assert c2_den == 18 * 2 ** 24
        # mu_cosyst >= s A t Q / (2 n^{s-1}) and mu_syst >= s A t Q / (2^{2s-1} s^s n^{s+1}), compared with
        # (A / (2^{3s-2} s^s)) (N_0 / (t^{s-1} n^{2s+1})) where N_0 <= s 2^{s-1} t^s n^s Q
        rhs_num = Fraction(s * 2 ** (s - 1), 2 ** (3 * s - 2) * s ** s)
        syst_num = Fraction(s, 2 ** (2 * s - 1) * s ** s)
        cosyst_num = Fraction(s, 2)
        assert rhs_num == syst_num
        assert cosyst_num >= syst_num

    # Ratio (23472 / kappa_3(2))^3 for kappa_3(2) = 20, where 23472 is the constant K_3(2) of the
    # Tan-Zhu product-expansion manuscript; kappa_3(2) recomputed from its recurrence
    kap = {1: 2, 2: 2 * 2 + 3}
    kap[3] = kap[1] * 1 + kap[2] * 2 + 2 * 2
    assert kap[3] == 20
    assert Fraction(23472, kap[3]) ** 3 == Fraction("1616442656.256")
    # Local distance of the classical multiplication code exceeds 1/2 for s = 3..11
    for s in range(3, 12):
        for n in range((2 * s + 1) * 2, (2 * s + 1) * 5):
            k = n // (2 * s + 1)
            u = s * (k - 1) + 1
            assert Fraction(n - u + 1, n) > Fraction(1, 2)
            assert (Fraction(n - u + 1, n) * (Fraction(n - u + 1, n) - Fraction(1, 4))) > Fraction(1, 8)


def main():
    test_dlv_bicomplex_nonscalar(p=3, s=3, n=3, k=2)
    test_dlv_bicomplex_nonscalar(p=5, s=3, n=4, k=2)
    test_dlv_bicomplex_nonscalar(p=7, s=3, n=4, k=2)
    test_dlv_bicomplex_nonscalar(p=3, s=4, n=2, k=1)
    test_dlv_bicomplex_nonscalar(p=7, s=4, n=2, k=1)
    print("stress_fields lem:signs: all (q, j) pairs with Reed-Solomon local codes, Claims 8.3, 8.7, 8.8 signs; "
          "(p, s, n, k) in {(3,3,3,2), (5,3,4,2), (7,3,4,2), (3,4,2,1), (7,4,2,1)}")
    for p in (3, 5, 7):
        test_qudit_ccz_distillation(p)
    print("stress_fields cor:distill: stabilizers, twirling, teleportation, M_c and the s = 4 cubic term for p in {3, 5, 7}")
    test_trace_and_fourier_edge_cases()
    print("stress_fields lem:trace, lem:fourier: GF(27) with Tr(1) = 0, GF(49), GF(9), GF(25); |K| = -1 mod p for t = 1, s = 4")
    test_params_constants_and_primorial()
    print("stress_fields prop:occupancy, lem:moduli (s <= 12), lem:dlv constants (s = 3..6): recomputed in exact arithmetic")
    print("stress_fields: all assertions passed")


if __name__ == "__main__":
    main()
