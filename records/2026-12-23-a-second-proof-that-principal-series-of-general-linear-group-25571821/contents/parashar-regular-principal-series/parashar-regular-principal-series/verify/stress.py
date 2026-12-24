#!/usr/bin/env python3
"""Stress checks for Theorem 1 and Corollary 2: independent recomputation, known cases and mutation tests.

Python 3.8+ standard library, exact integer arithmetic only. This file shares no code with
verify_exact_groups.py or verify_heisenberg_mackey.cpp. It tries to break the statements by
routes those programs do not use.

Part A (abstract count, the route of the earlier proof by Cinna Davis).  Over F_q for
  q in {2, 3, 4, 5, 7} and small n it counts, by brute force, the regular upper-triangular
  matrices with a prescribed diagonal, counts the units of F_q[beta_bar] by brute force, and
  checks that the regular part of I(chi), computed from these counts, has the dimension in
  Theorem 1(4) for every level l from 2 to 6.
Part B (actual finite groups).  On GL_2(Z/4Z), GL_2(Z/8Z), GL_2(Z/9Z), GL_2(Z/16Z) and
  GL_3(Z/4Z), for every character chi of the torus, it builds C, H and rho~ from their
  definitions and counts Mackey double cosets for <pi, pi>, <pi, I(chi)> and <I(chi), I(chi)>.
  It also computes the dimension of the regular part of I(chi) directly from the restriction of
  I(chi) to K^{l-1} (Mackey's restriction formula) and checks that it equals [G : H].
  Together with <pi, pi> = <pi, I(chi)> = 1 this shows, on each tested group, that the
  regular part of I(chi) is exactly one copy of pi.
Part C (known cases and boundary).  The formula of Theorem 1(4) against the n = 2 dimensions in
  Parashar, arXiv:2611.35876v1, Theorem 1.1(2) (Casselman, chi_1 != chi_2) and the n = 3, l = 2 dimensions in
  Corollary 6.9 of the same paper; reducibility of I(chi) whenever d < n.
Part D (mutations).  Five corrupted statements or constructions, each of which must be rejected.

It checks finite instances only. It does not check the general proof.
"""
import itertools
import subprocess
import sys
from math import comb, gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent
MUTATIONS = []


def must_fail(label, thunk):
    try:
        thunk()
    except AssertionError:
        MUTATIONS.append(label)
        return
    raise AssertionError(f"mutation accepted: {label}")


# ---------------------------------------------------------------------------
# The closed formula of Theorem 1(4) and dim I(chi)
# ---------------------------------------------------------------------------
def qfact(n, q):
    out = 1
    for j in range(1, n + 1):
        out *= (q ** j - 1) // (q - 1)
    return out


def formula(n, l, q, d):
    """q^{(l-1)C(n,2)-(n-d)} (q-1)^{n-d} [n]!_q."""
    return q ** ((l - 1) * comb(n, 2) - (n - d)) * (q - 1) ** (n - d) * qfact(n, q)


def dim_I(n, l, q):
    return q ** ((l - 1) * comb(n, 2)) * qfact(n, q)


# ---------------------------------------------------------------------------
# Part A: finite fields F_q, q in {2, 3, 4, 5, 7}
# ---------------------------------------------------------------------------
class Field:
    def __init__(self, q):
        self.q = q
        self.elems = list(range(q))
        if q in (2, 3, 5, 7):
            self.add = lambda a, b: (a + b) % q
            self.mul = lambda a, b: (a * b) % q
            self.neg = lambda a: (-a) % q
        elif q == 4:  # F_2[x]/(x^2 + x + 1); element b0 + 2*b1 <-> b0 + b1 x
            tab = {}
            for a in range(4):
                for b in range(4):
                    a0, a1, b0, b1 = a & 1, a >> 1, b & 1, b >> 1
                    c0 = (a0 * b0 + a1 * b1) & 1
                    c1 = (a0 * b1 + a1 * b0 + a1 * b1) & 1
                    tab[a, b] = c0 | (c1 << 1)
            self.add = lambda a, b: a ^ b
            self.mul = lambda a, b: tab[a, b]
            self.neg = lambda a: a
        else:
            raise ValueError(q)
        self.inv = {a: next(b for b in range(1, q) if self.mul(a, b) == 1) for a in range(1, q)}
        # field axioms on the finite table, so the q = 4 table is not taken on trust
        for a in self.elems:
            for b in self.elems:
                for c in self.elems:
                    assert self.mul(a, self.add(b, c)) == self.add(self.mul(a, b), self.mul(a, c))
                    assert self.mul(a, self.mul(b, c)) == self.mul(self.mul(a, b), c)
        assert all(self.mul(a, self.inv[a]) == 1 for a in range(1, q))

    def rank(self, rows):
        rows = [list(r) for r in rows]
        rk, ncols = 0, len(rows[0]) if rows else 0
        for c in range(ncols):
            piv = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
            if piv is None:
                continue
            rows[rk], rows[piv] = rows[piv], rows[rk]
            iv = self.inv[rows[rk][c]]
            rows[rk] = [self.mul(iv, x) for x in rows[rk]]
            for i in range(len(rows)):
                if i != rk and rows[i][c]:
                    f = rows[i][c]
                    rows[i] = [self.add(x, self.neg(self.mul(f, y))) for x, y in zip(rows[i], rows[rk])]
            rk += 1
        return rk

    def matmul(self, a, b, n):
        out = []
        for i in range(n):
            for j in range(n):
                s = 0
                for k in range(n):
                    s = self.add(s, self.mul(a[i * n + k], b[k * n + j]))
                out.append(s)
        return tuple(out)

    def powers(self, x, n):
        ident = tuple(1 if i == j else 0 for i in range(n) for j in range(n))
        out, cur = [ident], ident
        for _ in range(n - 1):
            cur = self.matmul(cur, x, n)
            out.append(cur)
        return out

    def is_regular(self, x, n):
        """Minimal polynomial = characteristic polynomial <=> I, x, ..., x^{n-1} are independent."""
        return self.rank(self.powers(x, n)) == n


def part_A(regular_test=None, use_formula=formula):
    """Returns the number of (n, q, diagonal, l) cases checked."""
    checked = 0
    for n, qs in ((2, (2, 3, 4, 5, 7)), (3, (2, 3, 4, 5)), (4, (2, 3))):
        for q in qs:
            F = Field(q)
            reg = regular_test or F.is_regular
            nstrict = comb(n, 2)
            strict_pos = [(i, j) for i in range(n) for j in range(i + 1, n)]
            size_B = q ** nstrict * (q - 1) ** n
            index_B = qfact(n, q) * q ** 0  # [GL_n(F_q) : B(F_q)] = [n]!_q
            for diag in itertools.product(F.elems, repeat=n):
                d = len(set(diag))
                count = 0
                for vals in itertools.product(F.elems, repeat=nstrict):
                    m = [0] * (n * n)
                    for i in range(n):
                        m[i * n + i] = diag[i]
                    for (i, j), v in zip(strict_pos, vals):
                        m[i * n + j] = v
                    if reg(tuple(m), n):
                        count += 1
                # units of F_q[beta_bar], beta_bar = diag + superdiagonal 1, by brute force
                bb = [0] * (n * n)
                for i in range(n):
                    bb[i * n + i] = diag[i]
                    if i + 1 < n:
                        bb[i * n + i + 1] = 1
                pw = F.powers(tuple(bb), n)
                units = 0
                for coeffs in itertools.product(F.elems, repeat=n):
                    el = [0] * (n * n)
                    for c, p in zip(coeffs, pw):
                        el = [F.add(e, F.mul(c, x)) for e, x in zip(el, p)]
                    if F.rank([el[i * n:(i + 1) * n] for i in range(n)]) == n:
                        units += 1
                assert units == q ** (n - d) * (q - 1) ** d, (n, q, diag, units)
                # orbit-stabilizer for B(F_q) acting on the regular matrices with this diagonal
                assert count * units == size_B, (n, q, diag, count, units)
                for l in range(2, 7):
                    # regular part of I(chi) via restriction to K^{l-1}: [G : B K^{l-1}] * count
                    reg_dim = q ** ((l - 2) * nstrict) * index_B * count
                    assert reg_dim == use_formula(n, l, q, d), (n, l, q, diag)
                    checked += 1
    return checked


# ---------------------------------------------------------------------------
# Part B: GL_n(Z/NZ), N = p^l
# ---------------------------------------------------------------------------
UNIT_GENS = {4: ((3, 2),), 8: ((3, 2), (5, 2)), 9: ((2, 6),), 16: ((15, 2), (5, 4))}


def lcm(a, b):
    return a * b // gcd(a, b)


class Ring:
    def __init__(self, p, l):
        self.p, self.l, self.N = p, l, p ** l
        N = self.N
        gens = UNIT_GENS[N]
        units = sorted(u for u in range(N) if u % p)
        dlog = {}
        for exps in itertools.product(*[range(o) for _, o in gens]):
            u = 1
            for (g, _), e in zip(gens, exps):
                u = u * pow(g, e, N) % N
            assert u not in dlog
            dlog[u] = exps
        assert sorted(dlog) == units, "unit generators do not generate"
        self.dlog, self.gens = dlog, gens
        self.M = N
        for _, o in gens:
            self.M = lcm(self.M, o)
        self.unit_chars = list(itertools.product(*[range(o) for _, o in gens]))

    def chi_val(self, ch, u):
        """Exponent (mod M) of the character ch at the unit u."""
        return sum(k * e * (self.M // o) for k, e, (_, o) in zip(ch, self.dlog[u], self.gens)) % self.M

    def psi(self, x):
        """psi(x) = exp(2 pi i x / N): nontrivial on p^{l-1} Z/NZ. Exponent mod M."""
        return (x % self.N) * (self.M // self.N) % self.M


class Group:
    def __init__(self, ring, n):
        self.R, self.n = ring, n
        N, p = ring.N, ring.p
        self.ident = tuple(1 if i == j else 0 for i in range(n) for j in range(n))
        self.elems = [g for g in itertools.product(range(N), repeat=n * n) if self.det(g) % p]
        self.inv = {}
        self.B = [g for g in self.elems if self.is_upper(g)]
        self.Bset = set(self.B)

    def mul(self, a, b):
        n, N = self.n, self.R.N
        if n == 2:
            return ((a[0] * b[0] + a[1] * b[2]) % N, (a[0] * b[1] + a[1] * b[3]) % N,
                    (a[2] * b[0] + a[3] * b[2]) % N, (a[2] * b[1] + a[3] * b[3]) % N)
        return tuple(sum(a[i * n + k] * b[k * n + j] for k in range(n)) % N for i in range(n) for j in range(n))

    def det(self, g):
        n = self.n
        if n == 2:
            return g[0] * g[3] - g[1] * g[2]
        a, b, c, d, e, f, h, i, j = g
        return a * (e * j - f * i) - b * (d * j - f * h) + c * (d * i - e * h)

    def inverse(self, g):
        if g in self.inv:
            return self.inv[g]
        N, n = self.R.N, self.n
        di = pow(self.det(g) % N, -1, N)
        if n == 2:
            a, b, c, d = g
            out = tuple(x * di % N for x in (d, -b, -c, a))
        else:
            a, b, c, d, e, f, h, i, j = g
            adj = (e * j - f * i, -(b * j - c * i), b * f - c * e,
                   -(d * j - f * h), a * j - c * h, -(a * f - c * d),
                   d * i - e * h, -(a * i - b * h), a * e - b * d)
            out = tuple(x * di % N for x in adj)
        assert self.mul(g, out) == self.ident
        self.inv[g] = out
        return out

    def is_upper(self, g):
        n = self.n
        return all(g[i * n + j] == 0 for i in range(n) for j in range(i))

    def red(self, g, k):
        m = self.R.p ** k
        return tuple(x % m for x in g)

    def congruence(self, k):
        """K^k = I + p^k M_n(Z/NZ)."""
        return [g for g in self.elems if all((x - y) % (self.R.p ** k) == 0 for x, y in zip(g, self.ident))]

    def conj(self, g, h):
        """g^{-1} h g."""
        return self.mul(self.mul(self.inverse(g), h), g)

    def right_cosets_labels(self, sub):
        """label[x] = index of the left coset x*sub; reps[i] = a representative."""
        label, reps = {}, []
        for x in self.elems:
            if x in label:
                continue
            idx = len(reps)
            reps.append(x)
            for s in sub:
                label[self.mul(x, s)] = idx
        assert len(reps) * len(sub) == len(self.elems)
        return label, reps


def generating_set(G, Hset):
    """A generating set S of H, built greedily; returns S after checking <S> = H."""
    S, span = [], {G.ident}
    for h in sorted(Hset):
        if h in span:
            continue
        S.append(h)
        frontier, span = list(span), set(span)
        while frontier:
            new = []
            for x in frontier:
                for s in S:
                    y = G.mul(x, s)
                    if y not in span:
                        span.add(y)
                        new.append(y)
            frontier = new
    assert span == Hset
    return S


def double_coset_count(G, Hset, SH, rhoH, Kset, Klabel, Kreps, rhoK):
    """sum over H g K of <rhoH, rhoK^g> on H cap gKg^{-1} (both one-dimensional)."""
    seen, total, ncosets = set(), 0, 0
    M = G.R.M
    for start in range(len(Kreps)):
        if start in seen:
            continue
        ncosets += 1
        orbit, frontier = {start}, [start]
        while frontier:
            new = []
            for c in frontier:
                for s in SH:
                    c2 = Klabel[G.mul(s, Kreps[c])]
                    if c2 not in orbit:
                        orbit.add(c2)
                        new.append(c2)
            frontier = new
        seen |= orbit
        g = Kreps[start]
        ok = True
        for h in Hset:
            x = G.conj(g, h)
            if x in Kset and (rhoH(h) - rhoK(x)) % M:
                ok = False
                break
        total += ok
    return total, ncosets


def chi_data(G, chi):
    """a_i in Z/p^r and d for chi = (chi_1, ..., chi_n)."""
    R, n = G.R, G.n
    p, l = R.p, R.l
    r, m = l // 2, l - l // 2
    a = []
    for ch in chi:
        sols = [ai for ai in range(p ** r)
                if all((R.chi_val(ch, (1 + p ** m * y) % R.N) - R.psi(p ** m * ai * y)) % R.M == 0 for y in range(p ** r))]
        assert len(sols) == 1, (chi, sols)
        a.append(sols[0])
    # d = number of distinct restrictions to 1 + p^{l-1} Z/NZ, computed from the characters directly
    tops = {tuple(R.chi_val(ch, (1 + p ** (l - 1) * z) % R.N) for z in range(p)) for ch in chi}
    return a, len(tops), r, m


def build_pi(G, chi, Km, Kmgens, superdiag=1):
    """C, H = (C cap B) K^m and rho~ from the definitions. Returns (Hset, SH, rho, beta0)."""
    R, n = G.R, G.n
    p, N, M = R.p, R.N, R.M
    a, d, r, m = chi_data(G, chi)
    beta = [0] * (n * n)
    for i in range(n):
        beta[i * n + i] = a[i]
        if i + 1 < n:
            beta[i * n + i + 1] = superdiag

    def psi_beta(k):
        Y = [((x - y) % N) // p ** m for x, y in zip(k, G.ident)]
        tr = sum(beta[i * n + j] * Y[j * n + i] for i in range(n) for j in range(n))
        return R.psi(p ** m * tr)

    def chi_B(b):
        return sum(R.chi_val(ch, b[i * n + i]) for i, ch in enumerate(chi)) % M

    Kmset = set(Km)
    # psi_beta is a character of K^m (checked on all pairs of generators and the identity)
    assert psi_beta(G.ident) == 0
    for k in Kmgens:
        for k2 in Km:
            assert (psi_beta(G.mul(k, k2)) - psi_beta(k) - psi_beta(k2)) % M == 0
    # inertia group: g in C iff psi_beta(g^{-1} k g) = psi_beta(k) on generators of K^m;
    # it depends only on g mod p^m because K^m is abelian
    cache = {}

    def in_C(g):
        key = G.red(g, m)
        if key not in cache:
            cache[key] = all((psi_beta(G.conj(g, k)) - psi_beta(k)) % M == 0 for k in Kmgens)
        return cache[key]

    CB = [b for b in G.B if in_C(b)]
    rep = {}
    for b in CB:
        rep.setdefault(G.red(b, m), b)
    for b in CB:  # well defined: chi = psi_beta on (C cap B) cap K^m
        b0 = rep[G.red(b, m)]
        k = G.mul(G.inverse(b0), b)
        assert k in Kmset
        assert (chi_B(b0) + psi_beta(k) - chi_B(b)) % M == 0
    Hset = {h for h in G.elems if G.red(h, m) in rep}

    def rho(h):
        b0 = rep[G.red(h, m)]
        return (chi_B(b0) + psi_beta(G.mul(G.inverse(b0), h))) % M

    SH = generating_set(G, Hset)
    for h in Hset:  # rho~ is a homomorphism: rho(hs) = rho(h) + rho(s) for every s in a generating set
        for s in SH:
            assert (rho(G.mul(h, s)) - rho(h) - rho(s)) % M == 0
    return Hset, SH, rho, chi_B, beta, a, d


def regular_part_dim(G, chi_B, Blabel, Breps, regular_xs):
    """dim of the regular part of I(chi), from Res_{K^{l-1}} I(chi) by Mackey's formula."""
    R, n = G.R, G.n
    p, l, N, M = R.p, R.l, R.N, R.M
    Fp = Field(p)
    Nsub = G.congruence(l - 1)
    Ngens = [g for g in Nsub if sum(1 for x, y in zip(g, G.ident) if x != y) == 1]
    seen, total = set(), 0
    for start in range(len(Breps)):
        if start in seen:
            continue
        orbit, frontier = {start}, [start]
        while frontier:
            new = []
            for c in frontier:
                for s in Ngens:
                    c2 = Blabel[G.mul(s, Breps[c])]
                    if c2 not in orbit:
                        orbit.add(c2)
                        new.append(c2)
            frontier = new
        seen |= orbit
        g = Breps[start]
        # N cap gBg^{-1} is a subgroup of the elementary abelian group N; two characters agree on it
        # iff they agree on a generating set, so keep elements whose Y are linearly independent mod p
        cond = []
        for k in Nsub:
            x = G.conj(g, k)
            if x in G.Bset:
                Y = [((u - v) % N) // p ** (l - 1) for u, v in zip(k, G.ident)]
                if Fp.rank([c[0] for c in cond] + [Y]) == len(cond) + 1:
                    cond.append((Y, chi_B(x)))
        assert len(cond) == comb(n + 1, 2)
        for xm in regular_xs:
            if all((R.psi(p ** (l - 1) * sum(xm[i * n + j] * Y[j * n + i] for i in range(n) for j in range(n))) - val) % M == 0
                   for Y, val in cond):
                total += 1
    return total


def part_B():
    results = []
    cases = [(2, 2, 2), (2, 3, 2), (3, 2, 2), (2, 4, 2), (2, 2, 3)]  # (p, l, n)
    for p, l, n in cases:
        R = Ring(p, l)
        G = Group(R, n)
        q = p
        assert len(G.elems) == q ** ((l - 1) * n * n) * q ** comb(n, 2) * (q - 1) ** n * qfact(n, q)
        r, m = l // 2, l - l // 2
        Km = G.congruence(m)
        Kmgens = [g for g in Km if sum(1 for x, y in zip(g, G.ident) if x != y) == 1
                  and all(x in (0, 1, p ** m) or i % (n + 1) == 0 for i, x in enumerate(g))]
        Blabel, Breps = G.right_cosets_labels(G.B)
        assert len(Breps) == dim_I(n, l, q)
        SB = generating_set(G, G.Bset)
        Fp = Field(p)
        regular_xs = [x for x in itertools.product(range(p), repeat=n * n) if Fp.is_regular(x, n)]
        nchi, reducible, irreducible = 0, 0, 0
        for chi in itertools.product(R.unit_chars, repeat=n):
            Hset, SH, rho, chi_B, beta, a, d = build_pi(G, chi, Km, Kmgens)
            assert Fp.is_regular(tuple(x % p for x in beta), n)
            dim_pi = len(G.elems) // len(Hset)
            assert dim_pi * len(Hset) == len(G.elems)
            assert dim_pi == formula(n, l, q, d), (p, l, n, chi, dim_pi)
            Hlabel, Hreps = G.right_cosets_labels(sorted(Hset))
            pp, _ = double_coset_count(G, Hset, SH, rho, Hset, Hlabel, Hreps, rho)
            assert pp == 1, ("pi not irreducible", chi)
            pI, _ = double_coset_count(G, Hset, SH, rho, G.Bset, Blabel, Breps, chi_B)
            assert pI == 1, ("multiplicity of pi in I(chi) is not 1", chi)
            II, _ = double_coset_count(G, G.Bset, SB, chi_B, G.Bset, Blabel, Breps, chi_B)
            assert (II == 1) == (d == n), ("Corollary 2", chi, II, d)
            reg = regular_part_dim(G, chi_B, Blabel, Breps, regular_xs)
            assert reg == dim_pi, ("regular part is not one copy of pi", chi, reg, dim_pi)
            nchi += 1
            reducible += d < n
            irreducible += d == n
        assert reducible and (irreducible or q < n)  # 1 + p^{l-1}O has only q characters
        results.append((f"GL_{n}(Z/{R.N}Z)", len(G.elems), nchi))
    return results


# ---------------------------------------------------------------------------
# Part C: known cases
# ---------------------------------------------------------------------------
def part_C():
    prime_powers = [q for q in range(2, 60) if len({f for f in range(2, q + 1) if q % f == 0 and all(f % e for e in range(2, f))}) == 1]
    for q in prime_powers:
        for l in range(2, 9):
            # Parashar arXiv:2611.35876v1, Theorem 1.1(2) (Casselman), n = 2 and chi_1 != chi_2: the regular
            # constituent is sigma_{l-1}, of dim q^{l-1}(q+1) when chi_1, chi_2 differ on 1 + p^{l-1}O (then
            # I(chi) = sigma_{l-1}), and of dim q^{l-2}(q^2-1) when they agree there (k < l-1). Theorem 1.1 gives
            # no dimensions for chi_1 = chi_2; that d = 1 case is covered by Part B.
            assert formula(2, l, q, 2) == q ** (l - 1) * (q + 1) == dim_I(2, l, q)
            assert formula(2, l, q, 1) == q ** (l - 2) * (q * q - 1)
        # Parashar arXiv:2611.35876v1, Corollary 6.9, n = 3, l = 2
        assert formula(3, 2, q, 3) == q ** 3 * (q + 1) * (q * q + q + 1)
        assert formula(3, 2, q, 2) == q ** 2 * (q + 1) * (q ** 3 - 1)
        assert formula(3, 2, q, 1) == q * (q * q - 1) * (q ** 3 - 1)
        for n in range(2, 7):
            for l in range(2, 7):
                assert formula(n, l, q, n) == dim_I(n, l, q)            # d = n: irreducible
                for d in range(1, n):
                    assert formula(n, l, q, d) < dim_I(n, l, q)         # d < n: reducible
    return len(prime_powers)


# ---------------------------------------------------------------------------
# Part D: mutations
# ---------------------------------------------------------------------------
def mutation_formula_exponent():
    bad = lambda n, l, q, d: q ** ((l - 1) * comb(n, 2) - (n - d) + (1 if d < n else 0)) * (q - 1) ** (n - d) * qfact(n, q)
    part_A(use_formula=bad)


def mutation_semisimple_regular():
    """Count only matrices with n distinct eigenvalues instead of regular ones."""
    def distinct_diag(x, n):
        return len({x[i * n + i] for i in range(n)}) == n
    part_A(regular_test=distinct_diag)


def mutation_diagonal_beta():
    """beta_0 without its superdiagonal: for some chi the induced representation must fail."""
    R = Ring(2, 2)
    G = Group(R, 2)
    Km = G.congruence(1)
    Kmgens = [g for g in Km if sum(1 for x, y in zip(g, G.ident) if x != y) == 1]
    Blabel, Breps = G.right_cosets_labels(G.B)
    for chi in itertools.product(R.unit_chars, repeat=2):
        Hset, SH, rho, chi_B, beta, a, d = build_pi(G, chi, Km, Kmgens, superdiag=0)
        Hlabel, Hreps = G.right_cosets_labels(sorted(Hset))
        pp, _ = double_coset_count(G, Hset, SH, rho, Hset, Hlabel, Hreps, rho)
        pI, _ = double_coset_count(G, Hset, SH, rho, G.Bset, Blabel, Breps, chi_B)
        assert pp == 1 and pI == 1 and len(G.elems) // len(Hset) == formula(2, 2, 2, d)


def mutation_wrong_extension():
    """rho~ built from chi' with the same a but chi' != chi on C cap B: multiplicity in I(chi) must be 0."""
    R = Ring(3, 2)
    G = Group(R, 2)
    Km = G.congruence(1)
    Kmgens = [g for g in Km if sum(1 for x, y in zip(g, G.ident) if x != y) == 1
              and all(x in (0, 1, 3) or i % 3 == 0 for i, x in enumerate(g))]
    Blabel, Breps = G.right_cosets_labels(G.B)
    tried = 0
    for chi in itertools.product(R.unit_chars, repeat=2):
        for chi2 in itertools.product(R.unit_chars, repeat=2):
            if chi2 == chi or chi_data(G, chi2)[0] != chi_data(G, chi)[0]:
                continue
            Hset, SH, rho2, _, _, _, _ = build_pi(G, chi2, Km, Kmgens)
            chi_B = lambda b: sum(R.chi_val(ch, b[i * 2 + i]) for i, ch in enumerate(chi)) % R.M
            pI, _ = double_coset_count(G, Hset, SH, rho2, G.Bset, Blabel, Breps, chi_B)
            tried += 1
            assert pI == 1


def mutation_d_modulo_p_r():
    """d counted modulo p^r instead of modulo p: must disagree with [G : H] on GL_2(Z/16Z)."""
    R = Ring(2, 4)
    G = Group(R, 2)
    Km = G.congruence(2)
    Kmgens = [g for g in Km if sum(1 for x, y in zip(g, G.ident) if x != y) == 1
              and all(x in (0, 1, 4) or i % 3 == 0 for i, x in enumerate(g))]
    for chi in itertools.product(R.unit_chars, repeat=2):
        Hset, SH, rho, chi_B, beta, a, d = build_pi(G, chi, Km, Kmgens)
        d_bad = len(set(a))
        assert len(G.elems) // len(Hset) == formula(2, 4, 2, d_bad)


def optimized_python_refused():
    for f in ("stress.py", "verify_exact_groups.py"):
        res = subprocess.run([sys.executable, "-O", str(HERE / f)], capture_output=True, text=True)
        assert res.returncode != 0 and "Verification requires assertions" in res.stderr, f


if __name__ == "__main__":
    nA = part_A()
    print(f"Part A: regular upper-triangular counts and units of F_q[beta] match Theorem 1(4) in {nA} cases "
          f"(n = 2, 3, 4; q = 2, 3, 4, 5, 7; l = 2 to 6).")
    resB = part_B()
    for name, order, nchi in resB:
        print(f"Part B: {name} (order {order}), all {nchi} torus characters: [G:H] = Theorem 1(4), <pi,pi> = <pi,I> = 1, "
              f"regular part of I(chi) = [G:H], I(chi) irreducible iff d = n.")
    nC = part_C()
    print(f"Part C: Theorem 1(4) agrees with the n = 2 (Casselman, chi_1 != chi_2) and n = 3, l = 2 dimensions for {nC} prime powers q < 60; "
          f"d < n gives a proper constituent.")
    must_fail("exponent n-d replaced by n-d+1", mutation_formula_exponent)
    must_fail("regular replaced by n distinct eigenvalues", mutation_semisimple_regular)
    must_fail("beta_0 without superdiagonal", mutation_diagonal_beta)
    must_fail("rho~ from a different character with the same a", mutation_wrong_extension)
    must_fail("d counted modulo p^r instead of modulo p", mutation_d_modulo_p_r)
    optimized_python_refused()
    assert len(MUTATIONS) == 5
    print(f"Part D: {len(MUTATIONS)} mutations rejected; python -O refused by both Python programs.")
    print("All stress assertions held.")
