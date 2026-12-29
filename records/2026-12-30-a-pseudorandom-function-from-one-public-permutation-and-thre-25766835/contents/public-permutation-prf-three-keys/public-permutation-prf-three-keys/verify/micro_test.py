#!/usr/bin/env python3
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

"""
Method A verifier for the paper on a pseudorandom function from one public permutation of a
finite group with three group-element keys.  Exact integer / Fraction arithmetic only.

  A1  Proposition 4 (baseline construction with secret injections): exact distinguishing
      advantage for two queries by enumeration, against the closed formula, the bound
      3/(N(N-3)) and its equality cases.
  A2  Theorem 1(1)-(2): exact optimal adaptive advantages of the three-key construction for small
      groups (dynamic programming over transcripts, every interleaving of forward, inverse and
      construction queries): Adv(q_pi, 1) = 0 and Adv(1, q_c) = Adv(0, q_c) = the value in A1.
  A3  Lemma 5 (pairs of points with a forbidden set of linear size): exact counts against the lower bound for
      N in {192, 384} (k = 1, 2) over cyclic and dihedral groups.
  A4  Theorem 1(3), first part: the exact probability that the key-consistency test accepts in the ideal world
      (q_pi = N, q_c = 4) is at most alpha/N.
  A5  Proposition 3: separated domains (cyclic groups, cosets of a subgroup of prime index).
  A6  Rational checks of the numerical constants in the proofs.

Usage: python3 micro_test.py [--base | --mutate]
"""

import sys
from fractions import Fraction
from itertools import permutations, product


class Cyclic:
    def __init__(self, n):
        self.name, self.N = "Z%d" % n, n

    def mul(self, a, b):
        return (a + b) % self.N

    def inv(self, a):
        return (-a) % self.N


class Xor:
    def __init__(self, k):
        self.name, self.N = "F2^%d" % k, 1 << k

    def mul(self, a, b):
        return a ^ b

    def inv(self, a):
        return a


class Dihedral:
    """Order 2m; element r + m*s is the map z -> (-1)^s z + r on Z/m."""

    def __init__(self, m):
        self.name, self.m, self.N = "D%d" % (2 * m), m, 2 * m

    def mul(self, a, b):
        m = self.m
        r1, s1, r2, s2 = a % m, a // m, b % m, b // m
        return (r1 + (r2 if s1 == 0 else -r2)) % m + m * ((s1 + s2) % 2)

    def inv(self, a):
        m = self.m
        r, s = a % m, a // m
        return ((-r) % m) if s == 0 else a


class Table:
    """Group from a multiplication table on 0..N-1 built from generating permutations."""

    def __init__(self, name, gens):
        deg = len(gens[0])
        ident = tuple(range(deg))
        els, idx = [ident], {ident: 0}
        i = 0
        while i < len(els):
            for g in gens:
                h = tuple(els[i][g[x]] for x in range(deg))
                if h not in idx:
                    idx[h] = len(els)
                    els.append(h)
            i += 1
        self.name, self.N = name, len(els)
        self.t = [[idx[tuple(a[b[x]] for x in range(deg))] for b in els] for a in els]
        self.it = [row.index(0) for row in self.t]

    def mul(self, a, b):
        return self.t[a][b]

    def inv(self, a):
        return self.it[a]


S3 = Table("S3", [(1, 0, 2), (1, 2, 0)])
class Quaternion:
    """Q8: element 4*s + u means (-1)^s times unit u in (1, i, j, k)."""
    # unit products: (u, v) -> (sign, unit) for 1, i, j, k
    _T = {(0, 0): (0, 0), (0, 1): (0, 1), (0, 2): (0, 2), (0, 3): (0, 3),
          (1, 0): (0, 1), (1, 1): (1, 0), (1, 2): (0, 3), (1, 3): (1, 2),
          (2, 0): (0, 2), (2, 1): (1, 3), (2, 2): (1, 0), (2, 3): (0, 1),
          (3, 0): (0, 3), (3, 1): (0, 2), (3, 2): (1, 1), (3, 3): (1, 0)}

    def __init__(self):
        self.name, self.N = "Q8", 8

    def mul(self, a, b):
        s1, u1, s2, u2 = a // 4, a % 4, b // 4, b % 4
        s, u = self._T[(u1, u2)]
        return 4 * ((s1 + s2 + s) % 2) + u

    def inv(self, a):
        s, u = a // 4, a % 4
        return a if u == 0 else 4 * ((s + 1) % 2) + u


Q8 = Quaternion()
for _a in range(8):
    for _b in range(8):
        for _c in range(8):
            assert Q8.mul(Q8.mul(_a, _b), _c) == Q8.mul(_a, Q8.mul(_b, _c))


def check_groups():
    for G in (S3, Q8, Dihedral(4), Cyclic(6)):
        e = [x for x in range(G.N) if all(G.mul(x, y) == y for y in range(G.N))]
        assert len(e) == 1 and e[0] == 0
        for a in range(G.N):
            assert G.mul(a, G.inv(a)) == 0
    assert S3.N == 6 and Q8.N == 8
    # Q8 is non-abelian with a unique involution
    assert any(Q8.mul(a, b) != Q8.mul(b, a) for a in range(8) for b in range(8))
    assert sum(1 for a in range(8) if a != 0 and Q8.mul(a, a) == 0) == 1


# ---------------------------------------------------------------------------
# A1: baseline construction, two queries
# ---------------------------------------------------------------------------


def baseline_two_query_adv(G):
    """Exact TV of (K a1^-1 b1, K a2^-1 b2), (a1, a2, b1, b2) distinct uniform, K uniform, from uniform."""
    N = G.N
    cnt = {}
    for a1, a2, b1, b2 in permutations(range(N), 4):
        t1 = G.mul(G.inv(a1), b1)
        t2 = G.mul(G.inv(a2), b2)
        cnt[(t1, t2)] = cnt.get((t1, t2), 0) + 1
    total = N * (N * (N - 1) * (N - 2) * (N - 3))
    out = {}
    for (t1, t2), c in cnt.items():
        for k in range(N):
            y = (G.mul(k, t1), G.mul(k, t2))
            out[y] = out.get(y, 0) + c
    return sum(max(Fraction(0), Fraction(1, N * N) - Fraction(out.get((y1, y2), 0), total))
               for y1 in range(N) for y2 in range(N))


def baseline_formula(G):
    N = G.N
    s = 0
    for y1 in range(N):
        for y2 in range(N):
            if y1 == y2:
                continue
            r = sum(1 for k in range(N) if k not in (y1, y2)
                    and G.mul(G.mul(G.inv(k), y1), G.mul(G.inv(k), y2)) == 0)
            s += max(0, 3 * (N - 2) - N * r)
    return Fraction(s, N * N * (N - 1) * (N - 2) * (N - 3))


def check_baseline():
    vals = {}
    for G in (Cyclic(4), Xor(2), Cyclic(5), S3, Cyclic(6), Cyclic(7), Xor(3), Cyclic(8), Dihedral(4), Q8):
        N = G.N
        adv = baseline_two_query_adv(G)
        assert adv == baseline_formula(G), G.name
        assert adv <= Fraction(3, N * (N - 3))
        if isinstance(G, Xor):
            assert adv == Fraction(3, N * (N - 3))
        if N % 2 == 1:
            assert adv == Fraction(2, N * (N - 2))
        vals[G.name] = adv
    return vals


# ---------------------------------------------------------------------------
# A2: exact optimal adaptive advantage of the three-key construction
# ---------------------------------------------------------------------------


class ThreeKey:
    def __init__(self, G, H):
        """D0 = D1 = H (a subgroup listed in a fixed order)."""
        self.G, self.H = G, list(H)
        N = G.N
        self.M = len(H)
        Hs = set(H)
        cross = {G.mul(d1, G.inv(d0)) for d0 in H for d1 in H}  # D1 D0^{-1}
        self.alpha = Fraction(N - len(cross), N)
        self.keys = [(k0, k1, k2) for k0 in range(N) for k1 in range(N) for k2 in range(N)
                     if G.mul(G.inv(k1), k0) not in cross]
        assert len(self.keys) == self.alpha * N ** 3
        for k0, k1, _ in self.keys:  # separated input sets
            assert not ({G.mul(k0, d) for d in H} & {G.mul(k1, d) for d in H})
        self.worlds = []
        for pi in permutations(range(N)):
            pinv = [0] * N
            for u, v in enumerate(pi):
                pinv[v] = u
            for k0, k1, k2 in self.keys:
                outs = tuple(G.mul(G.mul(k2, G.inv(pi[G.mul(k0, self.H[x])])), pi[G.mul(k1, self.H[x])])
                             for x in range(self.M))
                self.worlds.append((pi, tuple(pinv), outs))

    def adv(self, qp, qc):
        G, N, M = self.G, self.G.N, self.M
        W = len(self.worlds)
        memo = {}

        def value(prim, cons, ws, bp, bc):
            key = (prim, cons, bp, bc)
            if key in memo:
                return memo[key]
            f = len(prim)
            pid = Fraction(1, falling(N, f) * N ** len(cons))
            if bp == 0 and bc == 0:
                res = max(Fraction(len(ws), W), pid)
                memo[key] = res
                return res
            best = None
            known_in = {u for u, _ in prim}
            known_out = {v for _, v in prim}
            opts = []
            if bp > 0:
                for u in range(N):
                    if u not in known_in:
                        opts.append(("F", u))
                for v in range(N):
                    if v not in known_out:
                        opts.append(("I", v))
            if bc > 0:
                qx = {x for x, _ in cons}
                for x in range(M):
                    if x not in qx:
                        opts.append(("C", x))
            for kind, a in opts:
                tot = Fraction(0)
                if kind == "F":
                    groups = {}
                    for w in ws:
                        groups.setdefault(w[0][a], []).append(w)
                    for v in range(N):
                        if v in known_out:
                            continue
                        tot += value(prim | {(a, v)}, cons, groups.get(v, []), bp - 1, bc)
                elif kind == "I":
                    groups = {}
                    for w in ws:
                        groups.setdefault(w[1][a], []).append(w)
                    for u in range(N):
                        if u in known_in:
                            continue
                        tot += value(prim | {(u, a)}, cons, groups.get(u, []), bp - 1, bc)
                else:
                    groups = {}
                    for w in ws:
                        groups.setdefault(w[2][a], []).append(w)
                    for y in range(N):
                        tot += value(prim, cons | {(a, y)}, groups.get(y, []), bp, bc - 1)
                if best is None or tot > best:
                    best = tot
            memo[key] = best
            return best

        return value(frozenset(), frozenset(), self.worlds, qp, qc) - 1


def falling(n, k):
    r = 1
    for j in range(k):
        r *= n - j
    return r


def check_three_key(base_vals):
    res = {}
    cases = [(Cyclic(4), [0, 2]), (Xor(2), [0, 1])]
    for G, H in cases:
        tk = ThreeKey(G, H)
        assert tk.alpha == Fraction(1, 2)
        for qp in (0, 1, 2):
            assert tk.adv(qp, 1) == 0
        a02, a12 = tk.adv(0, 2), tk.adv(1, 2)
        assert a02 == a12 == base_vals[G.name], (G.name, a02, a12)
        res[G.name] = (a02, a12, tk.adv(2, 2))
    return res


# ---------------------------------------------------------------------------
# A3: Lemma 5 (pairs of points with a large forbidden set)
# ---------------------------------------------------------------------------


def exp_neg_upper(x):
    """Upper bound for exp(-x), x >= 0: the Taylor partial sum ending with an even power (alternating
    series, so it lies above the limit)."""
    assert x >= 0
    s, term = Fraction(0), Fraction(1)
    for j in range(0, 41):
        s += term
        term = term * (-x) / (j + 1)
    return s  # last added term has index 40 (even)


def rod_count(G, F, lams):
    """Number of (P1, Q1, ..., Pk, Qk), 2k distinct entries outside F, P_j^-1 Q_j = lam_j (k <= 2)."""
    N = G.N
    Fs = set(F)
    lam1 = lams[0]
    total = 0
    for P1 in range(N):
        Q1 = G.mul(P1, lam1)
        if P1 in Fs or Q1 in Fs or Q1 == P1:
            continue
        if len(lams) == 1:
            total += 1
            continue
        lam2 = lams[1]
        used = Fs | {P1, Q1}
        for P2 in range(N):
            Q2 = G.mul(P2, lam2)
            if P2 not in used and Q2 not in used and Q2 != P2:
                total += 1
    return total


def lemma3_rhs_upper(N, f, lams, G):
    k = len(lams)
    prod = Fraction(1)
    for i in range(1, k + 1):
        prod *= (1 - Fraction(f + 2 * (i - 1), N)) ** 2
    g = Fraction(0)
    for i in range(k):
        for j in range(i):
            g += (lams[i] == lams[j]) + (lams[i] == G.inv(lams[j]))
    g /= N
    L = (Fraction(1965, 100) * f * f * k / (N * N) + Fraction(1704, 10) * k * k / (N * N)
         + (Fraction(1409, 100) * f * f / N + Fraction(902, 10) * k / N) * g)
    return N ** k * prod * exp_neg_upper(L)


def check_lemma3():
    n = 0
    worst = None
    for G in (Cyclic(192), Dihedral(96), Cyclic(384)):
        N = G.N
        kmax = N // 192
        fmax = 33 * N // 192
        Fs = [list(range(fmax)), list(range(0, 2 * fmax, 2)), list(range(fmax // 2)), [],
              [(7 * i * i + 3 * i) % N for i in range(fmax)]]
        lam_sets = [[1], [N // 2], [5]]
        if kmax >= 2:
            lam_sets += [[1, 1], [1, G.inv(1)], [N // 2, N // 2], [3, 7]]
        for F in Fs:
            F = sorted(set(F))
            f = len(F)
            assert f <= fmax
            for lams in lam_sets:
                if any(l == 0 for l in lams):
                    continue
                c = rod_count(G, F, lams)
                rhs = lemma3_rhs_upper(N, f, lams, G)
                assert c >= rhs, (G.name, f, lams, c, rhs)
                r = Fraction(c) / rhs
                if worst is None or r < worst:
                    worst = r
                n += 1
    return n, worst


# ---------------------------------------------------------------------------
# A4: key-consistency test in the ideal world
# ---------------------------------------------------------------------------


def check_consistency_test():
    out = []
    for G, H in ((Cyclic(8), [0, 2, 4, 6]), (Xor(3), [0, 1, 2, 3]), (Dihedral(4), [0, 1, 2, 3])):
        tk_keys = None
        N = G.N
        cross = {G.mul(d1, G.inv(d0)) for d0 in H for d1 in H}
        keys = [(a, b, c) for a in range(N) for b in range(N) for c in range(N) if G.mul(G.inv(b), a) not in cross]
        alpha = Fraction(N - len(cross), N)
        for seed in (0, 1, 2):
            pi = list(range(N))
            s = seed * 7919 + 1
            for i in range(N - 1, 0, -1):  # deterministic shuffle
                s = (s * 1103515245 + 12345) % (1 << 31)
                j = s % (i + 1)
                pi[i], pi[j] = pi[j], pi[i]
            outsets = set()
            for k0, k1, k2 in keys:
                outsets.add(tuple(G.mul(G.mul(k2, G.inv(pi[G.mul(k0, H[x])])), pi[G.mul(k1, H[x])]) for x in range(4)))
            acc = Fraction(len(outsets), N ** 4)  # Pr over uniform outputs that some key is consistent
            assert acc <= alpha / N
            out.append((G.name, acc))
        del tk_keys
    return out


# ---------------------------------------------------------------------------
# A5: separated domains
# ---------------------------------------------------------------------------


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, n + 1):
        if i * i > n:
            break
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def check_domains():
    # cyclic: D = {0..floor(N/4)-1}: |D - D| = 2 floor(N/4) - 1 < N/2, alpha > 1/2
    for N in range(8, 400):
        m = N // 4
        D = range(m)
        diff = {(a - b) % N for a in D for b in D}
        assert len(diff) == 2 * m - 1 and 2 * len(diff) < N
    # prime index r >= 5: m = floor((r+2)/4) cosets of H: M/N = m/r >= 1/5, 2m - 1 < r/2
    cnt = 0
    for r in primes_upto(20000):
        if r < 5:
            continue
        m = (r + 2) // 4
        assert m >= 1 and 5 * m >= r and 2 * (2 * m - 1) < r
        cnt += 1
    # concrete check of the coset construction in Z/r x Z/2 style groups: G = Z/(r*h), H = rZ/(r*h)
    for r in (5, 7, 11, 13):
        for h in (1, 2, 3):
            N = r * h
            m = (r + 2) // 4
            D = [t + r * j for t in range(m) for j in range(h)]  # union of m cosets of H = <r>
            diff = {(a - b) % N for a in D for b in D}
            assert len(diff) == (2 * m - 1) * h and 2 * len(diff) < N and 5 * len(D) >= N
    return cnt


# ---------------------------------------------------------------------------
# A7: identity (3.2) of the proof of Theorem 1(2) against direct enumeration
# ---------------------------------------------------------------------------


def rho_direct(G, H, prim, cons, key):
    """p_re(tau | K) / p_id(tau) by enumerating the values of pi at the 2 q_c construction endpoints."""
    N = G.N
    k0, k1, k2 = key
    pmap = dict(prim)
    used_out = set(pmap.values())
    f = len(prim)
    ends = []
    for x, _ in cons:
        ends += [G.mul(k0, H[x]), G.mul(k1, H[x])]
    assert len(set(ends)) == len(ends)
    free = [u for u in ends if u not in pmap]
    count = 0
    for vals in product(range(N), repeat=len(free)):
        if len(set(vals)) < len(vals) or any(v in used_out for v in vals):
            continue
        val = dict(pmap)
        val.update(zip(free, vals))
        if all(G.mul(G.mul(k2, G.inv(val[G.mul(k0, H[x])])), val[G.mul(k1, H[x])]) == y for x, y in cons):
            count += 1
    # Pr_pi[consistent] = count / ((N - f)_{|free|}) * 1/(N)_f ; p_id = 1/((N)_f N^{q_c})
    return Fraction(count * N ** len(cons), falling(N - f, len(free)))


def rho_formula(G, H, prim, cons, key):
    """Identity (3.2): None if K is in a bad event or K2 in Y00."""
    N = G.N
    k0, k1, k2 = key
    pmap = dict(prim)
    f = len(prim)
    Fout = set(pmap.values())
    I10, I01, I00 = [], [], []
    for x, y in cons:
        u, w = G.mul(k0, H[x]), G.mul(k1, H[x])
        if u in pmap and w in pmap:
            return None  # B11
        if u in pmap:
            I10.append((x, y, u))
        elif w in pmap:
            I01.append((x, y, w))
        else:
            I00.append((x, y))
    pins = [G.mul(G.mul(pmap[u], G.inv(k2)), y) for _, y, u in I10]   # value forced at w
    pins += [G.mul(G.mul(pmap[w], G.inv(y)), k2) for _, y, w in I01]  # value forced at u
    if any(z in Fout for z in pins) or len(set(pins)) < len(pins):
        return None  # B12
    Y00 = {y for _, y in I00}
    if k2 in Y00:
        return None
    h, k = len(pins), len(I00)
    Ft = sorted(Fout | set(pins))
    lams = [G.mul(G.inv(k2), y) for _, y in I00]
    cnt = rod_count_general(G, Ft, lams)
    return Fraction(N ** h, falling(N - f, h)) * Fraction(N ** k, falling(N - len(Ft), 2 * k)) * cnt


def rod_count_general(G, F, lams):
    Fs = set(F)

    def rec(j, used):
        if j == len(lams):
            return 1
        t = 0
        for P in range(G.N):
            Q = G.mul(P, lams[j])
            if P in used or Q in used or P == Q:
                continue
            t += rec(j + 1, used | {P, Q})
        return t

    return rec(0, frozenset(Fs))


def check_identity2():
    n = 0
    for G, H in ((Cyclic(8), [0, 2, 4, 6]), (Dihedral(4), [0, 1, 2, 3]), (Xor(3), [0, 1, 2, 3])):
        N = G.N
        cross = {G.mul(d1, G.inv(d0)) for d0 in H for d1 in H}
        keys = [(a, b, c) for a in range(N) for b in range(N) for c in range(N) if G.mul(G.inv(b), a) not in cross]
        trans = [([(0, 3), (5, 1)], [(0, 2), (1, 6)]), ([(2, 2), (7, 0)], [(1, 4), (2, 4)]),
                 ([(1, 5), (4, 7)], [(0, 1), (3, 1)]), ([(6, 6), (3, 2)], [(2, 0), (3, 5)])]
        for prim, cons in trans:
            for key in keys:
                rf = rho_formula(G, H, prim, cons, key)
                if rf is None:
                    continue
                assert rf == rho_direct(G, H, prim, cons, key), (G.name, prim, cons, key)
                n += 1
    return n


# ---------------------------------------------------------------------------
# A6: constants
# ---------------------------------------------------------------------------


def check_constants():
    th0 = Fraction(8, 5)
    # a_i(U) >= 1 - 2|U|/N with |U| < (33/192 + 2/192) N: 1 - 70/192 = 61/96 > 5/8
    assert 1 - Fraction(2 * 35, 192) == Fraction(61, 96) and Fraction(61, 96) > 1 / th0
    # rows of L_{>0}: (theta0 * 2 + theta0^2 * 4) k / N = 336/25 k/N <= 336/(25*192) <= 7/100
    assert th0 * 2 + th0 * th0 * 4 == Fraction(336, 25)
    assert Fraction(336, 25 * 192) <= Fraction(7, 100)
    assert Fraction(7, 100) / (1 - Fraction(7, 100)) == Fraction(7, 93) and Fraction(7, 93) < Fraction(76, 1000)
    # martingale: theta0^2/2 * 1.076^2 * 8 < 11.86
    assert th0 * th0 / 2 * Fraction(1076, 1000) ** 2 * 8 < Fraction(1186, 100)
    # Lemma 5: norms and the four trace terms
    g0 = Fraction(1076, 1000)
    assert (th0 + Fraction(1444, 10000) * th0 * th0) < Fraction(197, 100)          # ||L||_F factor
    assert 2 * Fraction(1, 96) <= Fraction(1, 48) and Fraction(10000, 1444) ** 2 < 48   # 2m <= sqrt(2m)/sqrt(48), 1/sqrt(48) < 0.1444
    assert g0 * Fraction(197, 100) < Fraction(212, 100)                             # ||Gamma_0||_F factor
    assert Fraction(1038, 1000) * Fraction(212, 100) * 4 < Fraction(8803, 1000)     # T0
    assert Fraction(3, 2) * 2 * g0 * g0 < Fraction(3474, 1000)                      # T0'
    assert g0 * Fraction(1038, 1000) * Fraction(197, 100) * 16 < Fraction(3521, 100)  # T1
    assert (th0 + th0 * th0 / 2) * 2 * g0 * g0 * 4 < Fraction(2668, 100)            # T1'
    assert th0 * (Fraction(8803, 1000) + Fraction(3474, 1000)) < Fraction(1965, 100)
    assert th0 * Fraction(8803, 1000) < Fraction(1409, 100)
    assert th0 * th0 * (Fraction(3521, 100) + Fraction(2668, 100)) + Fraction(1186, 100) < Fraction(1704, 10)
    assert th0 * th0 * Fraction(3521, 100) < Fraction(902, 10)
    assert (1 - Fraction(35, 192)) ** 2 > 1 / th0                                   # b_i > 1/theta0
    # step 1 sum: 1 + 2 + 193/160 + 48/5 = 2209/160 < 13.81
    assert 1 + 2 + Fraction(193, 160) + Fraction(48, 5) == Fraction(2209, 160) < Fraction(1381, 100)
    assert Fraction(6, 5) * (1 + Fraction(1, 192)) == Fraction(193, 160)
    # 4 * (6/5) * 2 = 9.6 (inverse rounds, N - f >= 5N/6)
    assert 4 * Fraction(6, 5) * 2 == Fraction(48, 5)
    # final: 1.006 (13.81 + 19.65 * 1.037 + 14.09 * 1.037 / 192) < 34.48 < 36
    c1 = Fraction(1006, 1000) * (Fraction(1381, 100) + Fraction(1965, 100) * Fraction(1037, 1000)
                                 + Fraction(1409, 100) * Fraction(1037, 1000) / 192)
    assert c1 < Fraction(3448, 100) < 36
    c2 = 1 + Fraction(1006, 1000) * (Fraction(1704, 10) + Fraction(902, 10) / 192)
    assert c2 < Fraction(17290, 100) < 175
    # 1 + k/N <= 1 + 1/192 < 1.006
    assert 1 + Fraction(1, 192) < Fraction(1006, 1000)
    # E[f~^2] = f^2 + 2 f E[h] + E[h^2] with E[h] <= 2 f q/N and (3); f >= 2, q <= N/192, alpha <= 1:
    # <= f^2 (1 + 4/192 + 1/192 + 2/192 + 2/192^2) / alpha < 1.037 f^2 / alpha
    assert 1 + Fraction(4, 192) + Fraction(1, 192) + Fraction(2, 192) + Fraction(2, 192 ** 2) < Fraction(1037, 1000)
    # lower bound: 10^4/24 < 417 ; Chebyshev mu/(mu-4)^2 <= 1/2 for mu >= 8
    assert Fraction(10 ** 4, 24) < 417
    for mu in range(8, 100):
        assert Fraction(mu, (mu - 4) ** 2) <= Fraction(1, 2)
    assert Fraction(1, 2) - Fraction(417, 1024) > Fraction(1, 12)
    # baseline: 64 q^2/N^2 from 4 s m with s = 8q/N, m = 2q/N; (1 - q^2/N^2) e^{-64 q^2/N^2} >= 1 - 65 q^2/N^2
    assert 4 * 8 * 2 == 64
    return True


def base_cases():
    # 1. one query: baseline advantage 0 (formula with one output is exactly uniform) -- via TV at q=1
    G = Cyclic(5)
    cnt = {}
    for a, b in permutations(range(5), 2):
        for k in range(5):
            y = G.mul(k, G.mul(G.inv(a), b))
            cnt[y] = cnt.get(y, 0) + 1
    assert all(c == 4 * 5 for c in cnt.values())
    # 2. F2^2: the baseline two-query advantage equals 3/(N(N-3)) = 3/4
    assert baseline_two_query_adv(Xor(2)) == Fraction(3, 4)
    # 3. odd N = 5: advantage 2/(N(N-2)) = 2/15
    assert baseline_two_query_adv(Cyclic(5)) == Fraction(2, 15)
    # 4. three-key construction over Z4: Adv(0, 1) = 0
    assert ThreeKey(Cyclic(4), [0, 2]).adv(0, 1) == 0
    # 5. Lemma 5 with k = 1, F empty, N = 192: count N exactly
    assert rod_count(Cyclic(192), [], [1]) == 192
    print("BASE_CASE_OK: 5/5 base-case controls verified in exact integer/rational arithmetic.")


def mutate():
    """Lethal mutant: claims that primitive queries do not help at all even with q_pi = 2, i.e.
    Adv(2, 2) = Adv(0, 2) for the three-key construction over Z4 (false: two primitive queries can hit
    both endpoints of a construction query)."""
    tk = ThreeKey(Cyclic(4), [0, 2])
    assert tk.adv(2, 2) == tk.adv(0, 2), "mutant (Adv(2,2) = Adv(0,2)) refuted"


def fmt(x):
    ip = x.numerator // x.denominator
    fp = (x - ip) * 10 ** 8
    return "%d.%08d" % (ip, fp.numerator // fp.denominator)


def main():
    if "--base" in sys.argv:
        base_cases()
        return
    if "--mutate" in sys.argv:
        mutate()
        print("MUTANT SURVIVED")
        return
    check_groups()
    bv = check_baseline()
    tk = check_three_key(bv)
    n3, worst = check_lemma3()
    ct = check_consistency_test()
    nd = check_domains()
    check_constants()
    i2 = check_identity2()
    for g, v in bv.items():
        print("  A1 %-5s baseline two-query advantage = %s" % (g, v))
    for g, (a, b, c) in tk.items():
        print("  A2 %-5s three-key Adv(0,2) = %s, Adv(1,2) = %s, Adv(2,2) = %s" % (g, a, b, c))
    print("  A3 Lemma 5: %d instances, smallest count / bound = %s" % (n3, fmt(worst)))
    for g, a in ct:
        print("  A4 %-5s ideal acceptance of the key-consistency test = %s" % (g, a))
    print("MICRO_TEST_OK: baseline=%d threekey=%d lemma5=%d consistency=%d primes=%d identity2=%d constants=ok"
          % (len(bv), len(tk), n3, len(ct), nd, i2))


if __name__ == "__main__":
    main()
