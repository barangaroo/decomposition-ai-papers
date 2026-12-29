#!/usr/bin/env python3
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

"""
Method B verifier, written separately from micro_test.py (no shared code).

  B1  Baseline construction, two queries: advantage from rod counts #S(lam1, lam2) (pairs of
      ordered pairs with prescribed quotients), summed over the output key.
  B2  Three-key construction: optimal adaptive advantage, recomputing the real-world probability of
      every transcript from scratch (no world lists passed down), with memoisation on transcripts.
  B3  Lemma 5: rod counts by inclusion-exclusion over the forbidden set and its translates.
  B4  Key-consistency test: size of the image of the key map by normalising tuples (the left action
      of the output key is free).
  B5  Separated domains: closed forms for prime index r = 4a+1 and r = 4a+3.

Prints decimals truncated to 8 digits for reading; stress.py compares exact values with
micro_test.py.
"""

from fractions import Fraction
from itertools import permutations


class Zn:
    def __init__(self, n):
        self.name, self.N = "Z%d" % n, n

    def op(self, a, b):
        return (a + b) % self.N

    def neg(self, a):
        return (self.N - a) % self.N


class F2:
    def __init__(self, k):
        self.name, self.N = "F2^%d" % k, 2 ** k

    def op(self, a, b):
        return a ^ b

    def neg(self, a):
        return a


class Dih:
    """Pairs (r, s) acting on Z/m by z -> (-1)^s z + r, encoded r + m s."""

    def __init__(self, m):
        self.m, self.N, self.name = m, 2 * m, "D%d" % (2 * m)

    def op(self, a, b):
        m = self.m
        ra, sa = a % m, a // m
        rb, sb = b % m, b // m
        r = (ra + rb) % m if sa == 0 else (ra - rb) % m
        return r + m * (sa ^ sb)

    def neg(self, a):
        m = self.m
        return a if a >= m else (m - a) % m


class PermGroup:
    """Permutation group given as a list of all its elements; identity must be first after sorting."""

    def __init__(self, name, gens):
        n = len(gens[0])
        ident = tuple(range(n))
        seen, todo = {ident}, [ident]
        while todo:
            x = todo.pop()
            for g in gens:
                y = tuple(x[g[i]] for i in range(n))
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        self.els = sorted(seen)
        self.idx = {p: i for i, p in enumerate(self.els)}
        self.name, self.N = name, len(self.els)
        assert self.els[0] == ident

    def op(self, a, b):
        p, q = self.els[a], self.els[b]
        return self.idx[tuple(p[q[i]] for i in range(len(p)))]

    def neg(self, a):
        p = self.els[a]
        r = [0] * len(p)
        for i, v in enumerate(p):
            r[v] = i
        return self.idx[tuple(r)]


Sym3 = PermGroup("S3", [(1, 0, 2), (1, 2, 0)])


def quat_mul(a, b):
    # quaternion units as 4-vectors of integers: (w, x, y, z)
    w1, x1, y1, z1 = a
    w2, x2, y2, z2 = b
    return (w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2, w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
            w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2, w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2)


class Quat:
    def __init__(self):
        units = []
        for i in range(4):
            for s in (1, -1):
                v = [0, 0, 0, 0]
                v[i] = s
                units.append(tuple(v))
        self.els = sorted(units, key=lambda v: (v != (1, 0, 0, 0), v))
        self.idx = {v: i for i, v in enumerate(self.els)}
        self.name, self.N = "Q8", 8
        assert self.els[0] == (1, 0, 0, 0)

    def op(self, a, b):
        return self.idx[quat_mul(self.els[a], self.els[b])]

    def neg(self, a):
        w, x, y, z = self.els[a]
        return self.idx[(w, -x, -y, -z)]


def ff(n, k):
    r = 1
    for j in range(k):
        r *= n - j
    return r


# ---------------------------------------------------------------------------
# B1
# ---------------------------------------------------------------------------


def rods(G, lams, forbidden=()):
    """#(P1, Q1, ..., Pk, Qk) pairwise distinct, outside forbidden, P_j^-1 Q_j = lam_j, by recursion."""
    Fb = set(forbidden)

    def rec(j, used):
        if j == len(lams):
            return 1
        tot = 0
        for P in range(G.N):
            Q = G.op(P, lams[j])
            if P in used or Q in used or P == Q:
                continue
            tot += rec(j + 1, used | {P, Q})
        return tot

    return rec(0, frozenset(Fb))


def b1_baseline(G):
    N = G.N
    total = N * ff(N, 4)
    tv = Fraction(0)
    for y1 in range(N):
        for y2 in range(N):
            c = 0
            for k in range(N):
                ki = G.neg(k)
                l1, l2 = G.op(ki, y1), G.op(ki, y2)
                if l1 == 0 or l2 == 0:
                    continue
                c += rods(G, [l1, l2])
            d = Fraction(1, N * N) - Fraction(c, total)
            if d > 0:
                tv += d
    return tv


# ---------------------------------------------------------------------------
# B2
# ---------------------------------------------------------------------------


def b2_three_key(G, H, qp, qc):
    N = G.N
    M = len(H)
    cross = {G.op(b, G.neg(a)) for a in H for b in H}
    keys = [(a, b, c) for a in range(N) for b in range(N) for c in range(N)
            if G.op(G.neg(b), a) not in cross]
    perms = list(permutations(range(N)))
    worlds = len(perms) * len(keys)

    def out(pi, key, x):
        a, b, c = key
        return G.op(G.op(c, G.neg(pi[G.op(a, H[x])])), pi[G.op(b, H[x])])

    memo = {}

    def p_real(prim, cons):
        cnt = 0
        for pi in perms:
            if any(pi[u] != v for u, v in prim):
                continue
            for key in keys:
                if all(out(pi, key, x) == y for x, y in cons):
                    cnt += 1
        return Fraction(cnt, worlds)

    def W(prim, cons, bp, bc):
        k = (prim, cons, bp, bc)
        if k in memo:
            return memo[k]
        if bp == 0 and bc == 0:
            v = max(p_real(prim, cons), Fraction(1, ff(N, len(prim)) * N ** len(cons)))
            memo[k] = v
            return v
        ins = {u for u, _ in prim}
        outs = {v for _, v in prim}
        best = Fraction(-1)
        if bp:
            for u in range(N):
                if u in ins:
                    continue
                s = sum(W(prim | frozenset([(u, v)]), cons, bp - 1, bc) for v in range(N) if v not in outs)
                best = max(best, s)
            for v in range(N):
                if v in outs:
                    continue
                s = sum(W(prim | frozenset([(u, v)]), cons, bp - 1, bc) for u in range(N) if u not in ins)
                best = max(best, s)
        if bc:
            done = {x for x, _ in cons}
            for x in range(M):
                if x in done:
                    continue
                s = sum(W(prim, cons | frozenset([(x, y)]), bp, bc - 1) for y in range(N))
                best = max(best, s)
        memo[k] = best
        return best

    return W(frozenset(), frozenset(), qp, qc) - 1


# ---------------------------------------------------------------------------
# B3
# ---------------------------------------------------------------------------


def b3_rod_count(G, F, lams):
    N = G.N
    Fs = set(F)

    def valid_starts(lam):
        return [P for P in range(N) if P not in Fs and G.op(P, lam) not in Fs]

    V1 = valid_starts(lams[0])
    if len(lams) == 1:
        # P1 != Q1 automatically for lam != identity
        return len(V1)
    V2 = set(valid_starts(lams[1]))
    l2i = G.neg(lams[1])
    tot = 0
    for P1 in V1:
        Q1 = G.op(P1, lams[0])
        bad = {P1, Q1, G.op(P1, l2i), G.op(Q1, l2i)} & V2  # P2 in {P1,Q1} or Q2 = P2 lam2 in {P1,Q1}
        tot += len(V2) - len(bad)
    return tot


def b3_lemma3():
    vals = {}
    for G in (Zn(192), Dih(96), Zn(384)):
        N = G.N
        fmax = 33 * N // 192
        Fs = [list(range(fmax)), list(range(0, 2 * fmax, 2)), list(range(fmax // 2)), [],
              [(7 * i * i + 3 * i) % N for i in range(fmax)]]
        lam_sets = [[1], [N // 2], [5]]
        if N // 192 >= 2:
            lam_sets += [[1, 1], [1, G.neg(1)], [N // 2, N // 2], [3, 7]]
        for fi, F in enumerate(Fs):
            F = sorted(set(F))
            for lams in lam_sets:
                if 0 in lams:
                    continue
                vals[(G.name, fi, tuple(lams))] = b3_rod_count(G, F, lams)
    return vals


# ---------------------------------------------------------------------------
# B4
# ---------------------------------------------------------------------------


def b4_consistency():
    res = []
    for G, H in ((Zn(8), [0, 2, 4, 6]), (F2(3), [0, 1, 2, 3]), (Dih(4), [0, 1, 2, 3])):
        N = G.N
        cross = {G.op(b, G.neg(a)) for a in H for b in H}
        alpha = Fraction(N - len(cross), N)
        for seed in (0, 1, 2):
            pi = list(range(N))
            s = seed * 7919 + 1
            for i in range(N - 1, 0, -1):
                s = (s * 1103515245 + 12345) % (1 << 31)
                j = s % (i + 1)
                pi[i], pi[j] = pi[j], pi[i]
            normal = set()
            for a in range(N):
                for b in range(N):
                    if G.op(G.neg(b), a) in cross:
                        continue
                    t = [G.op(G.neg(pi[G.op(a, H[x])]), pi[G.op(b, H[x])]) for x in range(4)]
                    t0i = G.neg(t[0])
                    normal.add(tuple(G.op(t0i, tx) for tx in t))
            acc = Fraction(N * len(normal), N ** 4)
            assert acc <= alpha / N
            res.append((G.name, acc))
    return res


# ---------------------------------------------------------------------------
# B5
# ---------------------------------------------------------------------------


def b5_domains():
    n = 0
    for a in range(1, 5000):
        for r, m in ((4 * a + 1, a), (4 * a + 3, a + 1)):
            assert m == (r + 2) // 4
            assert Fraction(m, r) >= Fraction(1, 5) and Fraction(2 * m - 1, r) < Fraction(1, 2)
            n += 1
    return n


def fmt(x):
    ip = x.numerator // x.denominator
    fp = (x - ip) * 10 ** 8
    return "%d.%08d" % (ip, fp.numerator // fp.denominator)


BASE_GROUPS = [Zn(4), F2(2), Zn(5), Sym3, Zn(6), Zn(7), F2(3), Zn(8), Dih(4), Quat()]


def main():
    base = {G.name: b1_baseline(G) for G in BASE_GROUPS}
    for G in BASE_GROUPS:
        N = G.N
        assert base[G.name] <= Fraction(3, N * (N - 3))
    tk = {}
    for G, H in ((Zn(4), [0, 2]), (F2(2), [0, 1])):
        a01 = b2_three_key(G, H, 1, 1)
        a02, a12 = b2_three_key(G, H, 0, 2), b2_three_key(G, H, 1, 2)
        assert a01 == 0 and a02 == a12 == base[G.name]
        tk[G.name] = (a02, a12, b2_three_key(G, H, 2, 2))
    l3 = b3_lemma3()
    cons = b4_consistency()
    nd = b5_domains()
    for g, v in base.items():
        print("  B1 %-5s baseline two-query advantage = %s" % (g, v))
    for g, (a, b, c) in tk.items():
        print("  B2 %-5s three-key Adv(0,2) = %s, Adv(1,2) = %s, Adv(2,2) = %s" % (g, a, b, c))
    for g, a in cons:
        print("  B4 %-5s ideal acceptance of the key-consistency test = %s" % (g, a))
    print("VERIFY_INDEPENDENT_OK: baseline=%d threekey=%d lemma5_counts=%d consistency=%d prime_cases=%d"
          % (len(base), len(tk), len(l3), len(cons), nd))
    return base, tk, l3, cons


if __name__ == "__main__":
    main()
