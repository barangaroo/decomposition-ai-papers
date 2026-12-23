#!/usr/bin/env python3
"""Stress tests that try to break the statements checked by check.py.

This file shares no code with check.py. It has its own finite-field arithmetic (GF(p^k) from an
irreducible polynomial), its own linear algebra and its own curve models, and it tests the
statements by other routes:

  S1  Theorem 3 and Corollary 2 on single curves: the rank of evaluation at T on L(d P) at
      d = |T| + 2g - 2 and d = |T| + 2g - 1, on P^1 (with the map t -> t^2), the elliptic curve
      E13, a genus-2 curve y^2 = f(x) of degree 5 over GF(11), and the Hermitian curves over
      GF(4), GF(9), GF(16) (genus 1, 3, 6).
  S2  Theorem 1, Corollary 2 and Theorem 4 without the recursion: for each configuration the
      rank of the restriction map (global element -> cylinder data) is compared with the
      dimension of the space of compatible data, computed from the compatibility equations.
      Equality is extension of every compatible datum. Includes general linear codes over GF(3)
      and GF(4), and failures where Theorem 1's hypothesis is violated (hyperplane cylinders).
  S3  Theorem 5 in coefficient space (identities of polynomials, not values at points):
      Sym_h and Alt_h, with Alt_h(m) and Alt_h(m-1) computed as solution spaces of the defining
      linear conditions, over GF(2), GF(3), GF(4), GF(5), including h larger than the field.
  S4  Theorem 5(3): no symmetric polynomial of total degree <= 4 restricts to 0 on x = 0 and to
      y^2 z^2 on x = 1; one of total degree 5 does (GF(2), GF(3), GF(7)), by linear algebra on
      coefficients.
  S5  Mutations: altered copies of check.py, each of which must be rejected by its own assertions.

Every verdict comes from an assertion. The script refuses to run under python -O.
"""
import os
import random
import subprocess
import sys
import tempfile
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------- fields
class GF:
    """GF(p^k) as F_p[t]/(mod), elements encoded as integers in base p."""

    def __init__(self, p, mod=None):
        self.p = p
        self.mod = mod or [0, 1]          # coefficients low -> high, monic
        self.k = len(self.mod) - 1
        self.q = p ** self.k
        self.elems = list(range(self.q))
        self._mul = {}
        self._inv = {}
        for a in self.elems:
            for b in self.elems:
                self._mul[a, b] = self._enc(self._pmul(self._dec(a), self._dec(b)))
        for a in self.elems[1:]:
            for b in self.elems[1:]:
                if self._mul[a, b] == 1:
                    self._inv[a] = b
        assert len(self._inv) == self.q - 1, "modulus not irreducible"

    def _dec(self, a):
        return [(a // self.p ** i) % self.p for i in range(self.k)]

    def _enc(self, c):
        return sum(ci * self.p ** i for i, ci in enumerate(c))

    def _pmul(self, a, b):
        r = [0] * (2 * self.k)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % self.p
        for d in range(2 * self.k - 1, self.k - 1, -1):
            c = r[d]
            if c:
                for i, mc in enumerate(self.mod):
                    r[d - self.k + i] = (r[d - self.k + i] - c * mc) % self.p
        return r[: self.k]

    def add(self, a, b):
        return self._enc([(x + y) % self.p for x, y in zip(self._dec(a), self._dec(b))])

    def neg(self, a):
        return self._enc([(-x) % self.p for x in self._dec(a)])

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def mul(self, a, b):
        return self._mul[a, b]

    def inv(self, a):
        return self._inv[a]

    def pw(self, a, e):
        r = 1
        for _ in range(e):
            r = self.mul(r, a)
        return r


def rank(rows, F):
    rows = [list(r) for r in rows if any(r)]
    if not rows:
        return 0
    n = len(rows[0])
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        iv = F.inv(rows[r][c])
        rows[r] = [F.mul(iv, x) for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [F.sub(x, F.mul(f, y)) for x, y in zip(rows[i], rows[r])]
        r += 1
        if r == len(rows):
            break
    return r


def nullspace(rows, n, F):
    """Basis of {x in F^n : rows x = 0}."""
    rows = [list(r) for r in rows if any(r)]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        iv = F.inv(rows[r][c])
        rows[r] = [F.mul(iv, x) for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [F.sub(x, F.mul(f, y)) for x, y in zip(rows[i], rows[r])]
        piv_cols.append(c)
        r += 1
    free = [c for c in range(n) if c not in piv_cols]
    basis = []
    for fc in free:
        v = [0] * n
        v[fc] = 1
        for i, pc in enumerate(piv_cols):
            v[pc] = F.neg(rows[i][fc])
        basis.append(v)
    return basis


F2, F3, F5, F7, F11, F13 = GF(2), GF(3), GF(5), GF(7), GF(11), GF(13)
F4 = GF(2, [1, 1, 1])        # t^2 + t + 1
F9 = GF(3, [2, 2, 1])        # t^2 + 2t + 2 (irreducible over GF(3))
F16 = GF(2, [1, 1, 0, 0, 1])  # t^4 + t + 1


# ---------------------------------------------------------------- curves (plane models y^r = ... with one point at infinity)
class Curve:
    def __init__(self, name, F, pts, g, wx, wy, ydeg):
        self.name, self.F, self.pts, self.g, self.wx, self.wy, self.ydeg = name, F, pts, g, wx, wy, ydeg

    def mons(self, d):
        if d < 0:
            return []
        return [(a, b) for b in range(self.ydeg) for a in range(d // self.wx + 1) if self.wx * a + self.wy * b <= d]

    def ev(self, mon, P):
        x, y = P
        return self.F.mul(self.F.pw(x, mon[0]), self.F.pw(y, mon[1]))

    def basis_matrix(self, d, pts=None):
        pts = self.pts if pts is None else pts
        return [[self.ev(mn, P) for P in pts] for mn in self.mons(d)]


def hermitian(q, F):
    pts = [(x, y) for x in F.elems for y in F.elems if F.add(F.pw(y, q), y) == F.pw(x, q + 1)]
    assert len(pts) == q ** 3
    return Curve(f"H{q*q}", F, pts, q * (q - 1) // 2, q, q + 1, q)


def hyperelliptic_odd(name, F, f, g):
    """y^2 = f(x), deg f = 2g+1, odd characteristic: one point at infinity, ramified (Weierstrass)."""
    def fx(x):
        s = 0
        for e, c in enumerate(f):
            s = F.add(s, F.mul(c % F.p, F.pw(x, e)))
        return s
    pts = [(x, y) for x in F.elems for y in F.elems if F.mul(y, y) == fx(x)]
    return Curve(name, F, pts, g, 2, 2 * g + 1, 2), fx


def squarefree_mod_p(f, p):
    """gcd(f, f') == 1 over GF(p) (f given low -> high)."""
    def trim(a):
        while a and a[-1] % p == 0:
            a = a[:-1]
        return [c % p for c in a]

    def pmod(a, b):
        a = trim(a)
        b = trim(b)
        inv = pow(b[-1], p - 2, p)
        while len(a) >= len(b) and a:
            c = a[-1] * inv % p
            sh = len(a) - len(b)
            for i, bc in enumerate(b):
                a[sh + i] = (a[sh + i] - c * bc) % p
            a = trim(a)
        return a
    a, b = trim(f), trim([i * c for i, c in enumerate(f)][1:])
    while b:
        a, b = b, pmod(a, b)
    return len(a) == 1


def s1_single_curves():
    count = 0
    # P^1 with x = t^2 (degree-2 map, double pole at infinity), GF(13): D = (2k-2)*inf, T = k pairs {s, -s}
    for k in (1, 2, 3, 4):
        T = [s for s in range(1, 7)][:k]
        T = T + [F13.neg(s) for s in T]
        for d, expect in ((2 * k - 2, 2 * k - 1), (2 * k - 1, 2 * k)):
            M = [[F13.pw(t, e) for t in T] for e in range(d + 1)]
            assert rank(M, F13) == expect
            count += 1
    curves = []
    E13, _ = hyperelliptic_odd("E13", F13, [1, 1, 0, 1], 1)          # y^2 = x^3 + x + 1
    curves.append(E13)
    fG = [1, 2, 0, 0, 0, 1]                                          # y^2 = x^5 + 2x + 1 over GF(11)
    assert squarefree_mod_p(fG, 11)
    G11, _ = hyperelliptic_odd("G11", F11, fG, 2)
    curves.append(G11)
    for C in curves:
        # dimension of L(dP) from the monomial model agrees with Riemann-Roch for d > 2g-2
        for d in range(2 * C.g - 1, 2 * C.g + 6):
            assert len(C.mons(d)) == d + 1 - C.g
            assert rank(C.basis_matrix(d), C.F) == len(C.mons(d))   # evaluation injective here (d < #points)
        pairs = {}
        for P in C.pts:
            if P[1] != 0:
                pairs.setdefault(P[0], []).append(P)
        pairs = [v for v in pairs.values() if len(v) == 2]
        for k in range(1, min(4, len(pairs)) + 1):
            T = [P for pr in pairs[:k] for P in pr]
            for d, expect in ((2 * k + 2 * C.g - 2, 2 * k - 1), (2 * k + 2 * C.g - 1, 2 * k)):
                assert rank(C.basis_matrix(d, T), C.F) == expect, (C.name, k, d)
                count += 1
    for q, F in ((2, F4), (3, F9), (4, F16)):
        H = hermitian(q, F)
        for d in range(2 * H.g - 1, 2 * H.g + 4):
            assert len(H.mons(d)) == d + 1 - H.g
        assert len(H.mons(2 * H.g - 2)) == H.g          # l((2g-2)P) = g
        xs = sorted({P[0] for P in H.pts})
        for k in range(1, 4):
            T = [P for P in H.pts if P[0] in xs[:k]]
            assert len(T) == q * k
            for d, expect in ((q * k + 2 * H.g - 2, q * k - 1), (q * k + 2 * H.g - 1, q * k)):
                assert rank(H.basis_matrix(d, T), F) == expect, (H.name, k, d)
                count += 1
    return count


# ---------------------------------------------------------------- S2: extension by rank vs compatible-data dimension
def extension_holds(F, Bs, fams):
    """Bs[i]: basis matrix of V_i (rows independent, columns = points of S_i).
    fams: list of (I, W), W a list of tuples of point indices (one per coordinate of I).
    Returns (rank of restriction map, dimension of compatible data)."""
    m = len(Bs)
    dims = [len(B) for B in Bs]
    blocks = []      # (alpha, p, J, offset, size)
    off = 0
    for a, (I, W) in enumerate(fams):
        J = [j for j in range(m) if j not in I]
        size = 1
        for j in J:
            size *= dims[j]
        for p in W:
            blocks.append((a, p, J, off, size))
            off += size
    N = off

    def restrict_matrix(J, fix):
        """Matrix of restriction from tensor over J to tensor over J minus fix.keys()."""
        Jr = [j for j in J if j not in fix]
        src = list(product(*[range(dims[j]) for j in J]))
        dst = {t: i for i, t in enumerate(product(*[range(dims[j]) for j in Jr]))}
        M = [[0] * len(src) for _ in range(len(dst))]
        for si, t in enumerate(src):
            val = 1
            rest = []
            for j, tj in zip(J, t):
                if j in fix:
                    val = F.mul(val, Bs[j][tj][fix[j]])
                else:
                    rest.append(tj)
            if val:
                M[dst[tuple(rest)]][si] = F.add(M[dst[tuple(rest)]][si], val)
        return M

    eqs = []
    for (a, p, J, o1, s1), (b, q, K, o2, s2) in combinations(blocks, 2):
        Ia, Ib = fams[a][0], fams[b][0]
        pm, qm = dict(zip(Ia, p)), dict(zip(Ib, q))
        if any(pm[j] != qm[j] for j in set(Ia) & set(Ib)):
            continue
        M1 = restrict_matrix(J, {j: qm[j] for j in Ib if j not in Ia})
        M2 = restrict_matrix(K, {j: pm[j] for j in Ia if j not in Ib})
        for r1, r2 in zip(M1, M2):
            row = [0] * N
            for c, v in enumerate(r1):
                row[o1 + c] = v
            for c, v in enumerate(r2):
                row[o2 + c] = F.sub(row[o2 + c], v)
            eqs.append(row)
    dim_compat = N - rank(eqs, F)
    rows = []
    for t in product(*[range(d) for d in dims]):
        row = [0] * N
        for (a, p, J, o, s) in blocks:
            I = fams[a][0]
            val = 1
            for i, pi in zip(I, p):
                val = F.mul(val, Bs[i][t[i]][pi])
            if val:
                idx = 0
                for j in J:
                    idx = idx * dims[j] + t[j]
                row[o + idx] = val
        rows.append(row)
    return rank(rows, F), dim_compat


def proj(fams, i):
    return sorted({dict(zip(I, p))[i] for I, W in fams if i in I for p in W})


def s2_rank_checks(rng):
    n_ok = n_fail = 0
    # (a) general linear codes over GF(3) and GF(4): random V_i, random families; Theorem 1 as stated
    for F, n in ((F3, 5), (F4, 4)):
        for trial in range(14):
            m = rng.choice([2, 3])
            Bs = []
            for i in range(m):
                k = rng.randint(1, n)
                while True:
                    B = [[rng.choice(F.elems) for _ in range(n)] for _ in range(k)]
                    if rank(B, F) == k:
                        break
                Bs.append(B)
            fams = []
            for _ in range(rng.randint(1, 3)):
                I = tuple(sorted(rng.sample(range(m), rng.randint(1, m))))
                W = sorted({tuple(rng.randrange(n) for _ in I) for _ in range(rng.randint(1, 2))})
                fams.append((I, W))
            surj = all(rank([[B[r][x] for x in proj(fams, i)] for r in range(len(B))], F) == len(proj(fams, i))
                       for i, B in enumerate(Bs))
            rk, dc = extension_holds(F, Bs, fams)
            assert rk <= dc
            if surj:
                assert rk == dc, ("Theorem 1", F.q, Bs, fams)
                n_ok += 1
    # (b) Theorem 1 exactness: hyperplane cylinders {X_0 = x}, x in T with res_T not onto V_0 -> failure
    for F, n in ((F3, 5), (F4, 4)):
        for trial in range(6):
            k = rng.randint(1, n - 1)
            while True:
                B0 = [[rng.choice(F.elems) for _ in range(n)] for _ in range(k)]
                if rank(B0, F) == k:
                    break
            T = list(range(k + 1))           # |T| > dim V_0, so res_T is not onto
            B1 = [[1] * n]                   # V_1 = constants, nonzero
            rk, dc = extension_holds(F, [B0, B1], [((0,), [(x,) for x in T])])
            assert rk < dc
            n_fail += 1
    # (c) curve products: Corollary 2 / Theorem 4 / mixed bound, D_i < |S_i| (section form = vector form)
    E13, _ = hyperelliptic_odd("E13", F13, [1, 1, 0, 1], 1)
    H4 = hermitian(2, F4)
    curves = [(E13, 3), (H4, 3)]             # sigma = 3 for both (pole orders 2 and 3 separate all affine points)
    for C, sig in curves:
        # sigma: L(sig P) separates every pair of affine points, L((sig-1) P) does not
        cols = list(zip(*C.basis_matrix(sig)))
        assert len(set(cols)) == len(C.pts)
        cols = list(zip(*C.basis_matrix(sig - 1)))
        assert len(set(cols)) < len(C.pts)
        n = len(C.pts)
        for trial in range(9):
            m = rng.choice([2, 2, 3])
            fams = []
            wpole = []
            for _ in range(rng.randint(1, 3)):
                I = tuple(sorted(rng.sample(range(m), rng.randint(1, m))))
                if rng.random() < 0.5:
                    W, w = [tuple(rng.randrange(n) for _ in I)], 0
                else:
                    p1 = tuple(rng.randrange(n) for _ in I)
                    p2 = tuple(rng.randrange(n) for _ in I)
                    W, w = (sorted({p1, p2}), sig) if p1 != p2 else ([p1], 0)
                fams.append((I, W))
                wpole.append(w)
            D = []
            for i in range(m):
                Ti = proj(fams, i)
                d1 = len(Ti) + 2 * C.g - 1 if Ti else 0
                hits = [w for (I, W), w in zip(fams, wpole) if i in I]
                d2 = max(0, sum(w + sig for w in hits) - sig) if hits else 0
                D.append(min(d1, d2))
            if max(D) >= n:
                continue
            # W with two points and w = sig admits delta interpolants with pole order <= sig in each coordinate
            Bs = [C.basis_matrix(d) for d in D]
            assert all(rank(B, C.F) == len(B) for B in Bs)
            rk, dc = extension_holds(C.F, Bs, fams)
            assert rk == dc, ("Theorem 4 / Corollary 2", C.name, D, fams)
            n_ok += 1
        # (d) Theorem 3 configuration on the product: hyperplane cylinders through two x-fibres, D_0 = |T|+2g-2 fails
        fib = {}
        for i, P in enumerate(C.pts):
            fib.setdefault(P[0], []).append(i)
        fibres = [v for x, v in sorted(fib.items()) if len(v) == 2 and all(C.pts[i][1] != 0 for i in v)]
        T = fibres[0] + fibres[1]
        fam = [((0,), [(t,) for t in T])]
        bad = [C.basis_matrix(len(T) + 2 * C.g - 2), C.basis_matrix(2)]
        good = [C.basis_matrix(len(T) + 2 * C.g - 1), C.basis_matrix(2)]
        rk, dc = extension_holds(C.F, bad, fam)
        assert rk < dc
        rk, dc = extension_holds(C.F, good, fam)
        assert rk == dc
        n_fail += 1
        n_ok += 1
    return n_ok, n_fail


# ---------------------------------------------------------------- S3: Theorem 5 in coefficient space
def all_mons(nv, h):
    return list(product(range(h), repeat=nv))


def subst(poly, var, val, F):
    """poly: dict exps -> coeff in nv variables; set variable `var` to val, drop that variable."""
    out = {}
    for e, c in poly.items():
        v = F.mul(c, F.pw(val, e[var]))
        if v:
            ne = e[:var] + e[var + 1:]
            out[ne] = F.add(out.get(ne, 0), v)
    return {k: v for k, v in out.items() if v}


def vec(poly, mons):
    idx = {mn: i for i, mn in enumerate(mons)}
    v = [0] * len(mons)
    for e, c in poly.items():
        v[idx[e]] = c
    return v


def sym_basis(nv, h):
    seen, out = set(), []
    for e in all_mons(nv, h):
        key = tuple(sorted(e))
        if key in seen:
            continue
        seen.add(key)
        out.append({pe: 1 for pe in set(permutations(key))})
    return out


def alt_basis(nv, h, F):
    """Alt_h(nv) as the solution space of: f(swap_{i,i+1} X) = -f(X), f|_{X_i = X_j} = 0."""
    mons = all_mons(nv, h)
    idx = {mn: i for i, mn in enumerate(mons)}
    rows = []
    for i in range(nv - 1):
        for e in mons:
            row = [0] * len(mons)
            se = list(e)
            se[i], se[i + 1] = se[i + 1], se[i]
            row[idx[tuple(se)]] = F.add(row[idx[tuple(se)]], 1)
            row[idx[e]] = F.add(row[idx[e]], 1)        # f(swap X) + f(X) = 0
            rows.append(row)
    for i, j in combinations(range(nv), 2):
        # coefficient of each monomial after X_j := X_i
        groups = {}
        for e in mons:
            ne = list(e)
            ne[i] += ne[j]
            ne[j] = 0
            groups.setdefault(tuple(ne), []).append(idx[e])
        for cols in groups.values():
            row = [0] * len(mons)
            for c in cols:
                row[c] = 1
            rows.append(row)
    sol = nullspace(rows, len(mons), F)
    return [{mons[c]: v for c, v in enumerate(s) if v} for s in sol], mons


def s3_theorem5():
    n_sym = n_alt = 0
    for F in (F2, F3, F4, F5):
        for m in (2, 3, 4):
            for h in (1, 2, 3, 4):
                for k in (1, 2, 3):
                    if k > F.q or (m == 4 and h > 3):
                        continue
                    A = F.elems[:k]
                    full = sym_basis(m, h)
                    sub = sym_basis(m - 1, h)
                    mons_sub = all_mons(m - 1, h)
                    mons_sub2 = all_mons(m - 2, h)
                    # restriction map Sym_h(m) -> (+)_a F[X_2..X_m], as coefficient vectors
                    rows = []
                    for f in full:
                        r = []
                        for a in A:
                            r += vec(subst(f, 0, a, F), mons_sub)
                        rows.append(r)
                    rk = rank(rows, F)
                    # compatible data in Sym-coordinates: g_a(b, X_3..) = g_b(a, X_3..) as polynomials
                    nb = len(sub)
                    eqs = []
                    for ai, bi in combinations(range(k), 2):
                        a, b = A[ai], A[bi]
                        cols_a = [vec(subst(s, 0, b, F), mons_sub2) for s in sub]
                        cols_b = [vec(subst(s, 0, a, F), mons_sub2) for s in sub]
                        for t in range(len(mons_sub2)):
                            row = [0] * (k * nb)
                            for j in range(nb):
                                row[ai * nb + j] = cols_a[j][t]
                                row[bi * nb + j] = F.neg(cols_b[j][t])
                            eqs.append(row)
                    dc = k * nb - rank(eqs, F)
                    assert rk == dc, ("Sym", F.q, m, h, k, rk, dc)
                    n_sym += 1
                    if h >= m and m <= 3:
                        altm, monsm = alt_basis(m, h, F)
                        alts, _ = alt_basis(m - 1, h, F)
                        rows = []
                        for f in altm:
                            r = []
                            for a in A:
                                r += vec(subst(f, 0, a, F), mons_sub)
                            rows.append(r)
                        rk = rank(rows, F)
                        nb = len(alts)
                        eqs = []
                        for ai in range(k):
                            a = A[ai]
                            # g_a vanishes on X_j = a for each remaining variable j
                            for j in range(m - 1):
                                cols = [vec(subst(s, j, a, F), mons_sub2) for s in alts]
                                for t in range(len(mons_sub2)):
                                    row = [0] * (k * nb)
                                    for c in range(nb):
                                        row[ai * nb + c] = cols[c][t]
                                    eqs.append(row)
                        for ai, bi in combinations(range(k), 2):
                            a, b = A[ai], A[bi]
                            cols_a = [vec(subst(s, 0, b, F), mons_sub2) for s in alts]
                            cols_b = [vec(subst(s, 0, a, F), mons_sub2) for s in alts]
                            for t in range(len(mons_sub2)):
                                row = [0] * (k * nb)
                                for j in range(nb):
                                    row[ai * nb + j] = cols_a[j][t]
                                    row[bi * nb + j] = cols_b[j][t]       # g_a(b,.) + g_b(a,.) = 0
                                eqs.append(row)
                        dc = k * nb - rank(eqs, F)
                        assert rk == dc, ("Alt", F.q, m, h, k, rk, dc)
                        # dim Alt_h(m) = dim Sym_{h-m+1}(m) (Vandermonde factorization)
                        assert len(altm) == len(sym_basis(m, h - m + 1))
                        n_alt += 1
    return n_sym, n_alt


def s4_total_degree():
    for F in (F2, F3, F7):
        res = {}
        for D in (4, 5):
            basis = []
            for lam in product(range(D + 1), repeat=3):
                if sum(lam) <= D and list(lam) == sorted(lam, reverse=True):
                    basis.append({e: 1 for e in set(permutations(lam))})
            mons2 = [e for e in product(range(D + 1), repeat=2) if sum(e) <= D]
            cols = []
            for f in basis:
                cols.append(vec(subst(f, 0, 0, F), mons2) + vec(subst(f, 0, 1, F), mons2))
            rhs = [0] * len(mons2) + vec({(2, 2): 1}, mons2)
            A = [list(r) for r in zip(*cols)]
            r1 = rank(A, F)
            r2 = rank([row + [b] for row, b in zip(A, rhs)], F)
            res[D] = (r1 == r2)
        assert res[4] is False and res[5] is True, (F.q, res)
    return 3


# ---------------------------------------------------------------- S5: mutations of check.py
MUTANTS = [
    ("separator factor dropped in the lift",
     'term = alg.mul(sep_full, alg.mul(e0["L"][p], Hp))', 'term = alg.mul(e0["L"][p], Hp)'),
    ("delta interpolant dropped in the lift",
     'term = alg.mul(sep_full, alg.mul(e0["L"][p], Hp))', 'term = alg.mul(sep_full, Hp)'),
    ("hypothesis of Lemma 7 (recursive lift) without the -sigma_j",
     'need = sum(en["w_pole"] + alg.curves[j].sigma for en in R if j in en["I"]) - alg.curves[j].sigma',
     'need = sum(en["w_pole"] + alg.curves[j].sigma for en in R if j in en["I"])'),
    ("Corollary 2 at |T|+2g-2 instead of |T|+2g-1",
     '_, rk_ok = curve_ev_rank(E13, T, 2 * k + 2 * E13.g - 1)', '_, rk_ok = curve_ev_rank(E13, T, 2 * k + 2 * E13.g - 2)'),
    ("sigma(H9) = 3", 'g=3, wx=3, wy=4, y_max_exp=3, sigma=4)', 'g=3, wx=3, wy=4, y_max_exp=3, sigma=3)'),
    ("Boolean sum with all signs +", 'sgn = 1 if (r % 2 == 1) else F.neg(1)', 'sgn = 1'),
    ("alternating restriction without the sign (-1)^(i-1)", 'sgn_i = 1 if (i % 2 == 0) else F.neg(1)', 'sgn_i = 1'),
    ("total degree 4 claimed for Theorem 5(3)",
     'assert solve_F(A_t5, rhs, F11) is not None', 'assert solve_F(A_t4, rhs, F11) is not None'),
]


def s5_mutations():
    src = open(os.path.join(HERE, "check.py"), encoding="utf-8").read()
    killed = 0
    with tempfile.TemporaryDirectory() as td:
        for name, old, new in MUTANTS:
            assert src.count(old) == 1, name
            path = os.path.join(td, "mutant.py")
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(src.replace(old, new))
            r = subprocess.run([sys.executable, "-B", path], capture_output=True, text=True, timeout=600)
            assert r.returncode != 0 and "AssertionError" in r.stderr, f"mutant survived: {name}"
            killed += 1
    return killed


def main():
    rng = random.Random(20261221)
    c1 = s1_single_curves()
    print(f"S1 sharpness and Riemann-Roch counts on single curves: {c1} rank checks")
    ok, fail = s2_rank_checks(rng)
    print(f"S2 extension by rank vs compatible-data dimension: {ok} configurations extend, {fail} predicted failures fail")
    ns, na = s3_theorem5()
    print(f"S3 Theorem 5 in coefficient space: {ns} Sym_h cases, {na} Alt_h cases")
    s4_total_degree()
    print("S4 total degree: 4 impossible, 5 possible over GF(2), GF(3), GF(7)")
    k = s5_mutations()
    print(f"S5 mutations of check.py rejected: {k}")
    print(f"stress: all assertions held: {c1} single-curve rank checks, {ok} extension recomputations, "
          f"{fail} failure configurations, {ns} Sym_h and {na} Alt_h cases, {k} mutations rejected")


if __name__ == "__main__":
    main()
