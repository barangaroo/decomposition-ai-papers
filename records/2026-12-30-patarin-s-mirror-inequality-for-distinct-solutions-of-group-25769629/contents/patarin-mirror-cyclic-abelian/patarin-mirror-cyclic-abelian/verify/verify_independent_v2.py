#!/usr/bin/env python3
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

"""
Method B checks for the statements added in version 2 (Corollary 2.4, Proposition 2.5, Theorem 5).

Written separately from micro_test.py and micro_test_v2.py and imports neither. Groups are represented by
their own elements (residues, bit masks, pairs, permutation tuples) with an explicit multiplication; there
are no Cayley tables. Exact integer and rational arithmetic; exp is enclosed by its own Taylor interval.

  * Proposition 2.5: the coefficients of ((Q+1)(1+y)^Q - Q)^h by the power recurrence for P^h (not by
    repeated squaring), the closed form against enumeration in four groups, and the five violations.
  * Corollary 2.4: the inequality max(20N/Q^2, 4 sqrt N) + Q <= (20 ell^2 + 1) max(N/xi^2, sqrt N) of its proof.
  * Theorem 5: counts by direct set arithmetic over roots; the bound of Theorem 5(1) with the product of
    the b_i^#(F) evaluated exactly from the greedy chain (at most two components with two or more points).
"""

import argparse
from fractions import Fraction
import itertools
import math


# ---------------------------------------------------------------------------
# exp enclosure
# ---------------------------------------------------------------------------

def exp_bounds(x: Fraction) -> tuple[Fraction, Fraction]:
    """[lo, hi] with lo <= exp(x) <= hi, for x <= 0 or small x; Taylor with Lagrange-type remainder."""
    x = Fraction(x)
    n = 2 * (abs(x.numerator) // x.denominator) + 40
    s, t = Fraction(1), Fraction(1)
    for i in range(1, n + 1):
        t = t * x / i
        s += t
    r = abs(t * x / (n + 1)) * 2
    if x > 0:
        r *= 3 ** (math.ceil(x) + 1)
    return s - r, s + r


def ge_exp(lhs: Fraction, x: Fraction) -> bool:
    lo, hi = exp_bounds(x)
    assert lhs >= hi or lhs < lo, "undecided"
    return lhs >= hi


# ---------------------------------------------------------------------------
# Groups (own representation)
# ---------------------------------------------------------------------------

class Grp:
    def __init__(self, name, elems, op, e):
        self.name, self.elems, self.op, self.e = name, list(elems), op, e
        self.N = len(self.elems)
        self.inv = {}
        for a in self.elems:
            for b in self.elems:
                if op(a, b) == e:
                    self.inv[a] = b
                    break
        assert len(self.inv) == self.N


def cyclic(n):
    return Grp(f"Z/{n}", range(n), lambda a, b: (a + b) % n, 0)


def xor_group(n):
    return Grp(f"F_2^{n}", range(1 << n), lambda a, b: a ^ b, 0)


def abelian(dims):
    return Grp("x".join(f"Z/{d}" for d in dims), itertools.product(*[range(d) for d in dims]),
               lambda a, b: tuple((x + y) % d for x, y, d in zip(a, b, dims)), tuple(0 for _ in dims))


def dihedral(m):
    def op(a, b):
        return ((a[0] + (b[0] if a[1] == 0 else -b[0])) % m, a[1] ^ b[1])
    return Grp(f"D_{2 * m}", [(r, s) for s in (0, 1) for r in range(m)], op, (0, 0))


def symmetric(m):
    return Grp(f"S_{m}", itertools.permutations(range(m)), lambda a, b: tuple(a[b[i]] for i in range(m)),
               tuple(range(m)))


def alt4():
    def even(p):
        return sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0
    return Grp("A_4", [p for p in itertools.permutations(range(4)) if even(p)],
               lambda a, b: tuple(a[b[i]] for i in range(4)), (0, 1, 2, 3))


# ---------------------------------------------------------------------------
# Counting by direct set arithmetic
# ---------------------------------------------------------------------------

def count_roots(G: Grp, comps, roots, noneq, excl_bad):
    """
    comps[j]: positions (first = identity); roots[j]: allowed roots (set); noneq: (j, a, l, b, lam) with l < j,
    meaning P_{j,a} != P_{l,b} lam; excl_bad[j]: roots removed by exclusions. Counts tuples (g_j) with
    pairwise disjoint translates g_j A_j and all non-equations.
    """
    op, inv = G.op, G.inv
    K = len(comps)
    allowed = [roots[j] - excl_bad[j] for j in range(K)]
    # forb[(l, j)]: values of g_l^{-1} g_j that are excluded
    forb = {}
    for j in range(K):
        for l in range(j):
            forb[(l, j)] = {op(x, inv[y]) for x in comps[l] for y in comps[j]}
    for (j, a, l, b, lam) in noneq:
        forb[(l, j)].add(op(op(comps[l][b], lam), inv[comps[j][a]]))

    def rec(j, chosen):
        if j == K - 1:
            bad = set()
            for l, gl in enumerate(chosen):
                bad |= {op(gl, d) for d in forb[(l, j)]}
            return len(allowed[j] - bad)
        tot = 0
        for g in allowed[j]:
            ok = True
            for l, gl in enumerate(chosen):
                if op(inv[gl], g) in forb[(l, j)]:
                    ok = False
                    break
            if ok:
                tot += rec(j + 1, chosen + [g])
        return tot

    return rec(0, [])


# ---------------------------------------------------------------------------
# Proposition 2.5
# ---------------------------------------------------------------------------

def series_recurrence(N: int, Q: int, K: int) -> list[int]:
    """c_n of P^h, P = (Q+1)(1+y)^Q - Q, via n c_n = sum_m ((h+1) m - n) p_m c_{n-m} (p_0 = 1)."""
    h = N // (Q * Q)
    assert h * Q * Q == N
    p = [1] + [(Q + 1) * math.comb(Q, m) for m in range(1, Q + 1)]
    c = [1]
    for n in range(1, K + 1):
        s = 0
        for m in range(1, min(n, Q) + 1):
            s += ((h + 1) * m - n) * p[m] * c[n - m]
        assert s % n == 0
        c.append(s // n)
    return c


def z_value(N, Q, k, c):
    h = N // (Q * Q)
    return Fraction(math.factorial(k) * c[k], (h * (Q + 1) * Q) ** k)


def prop25_enum() -> int:
    cases = []
    G = abelian((4, 4))
    cases.append((G, 2, [((0, 0), (2, 0)), ((0, 0), (0, 2)), ((0, 0), (2, 2))]))
    D = dihedral(4)
    cases.append((D, 2, [((0, 0), (2, 0)), ((0, 0), (0, 1)), ((0, 0), (2, 1))]))
    A = alt4()
    invs = [x for x in A.elems if x != A.e and A.op(x, x) == A.e]
    cases.append((A, 2, [(A.e, x) for x in invs]))
    G9 = abelian((9, 9))
    cases.append((G9, 3, [tuple(((3 * t * x) % 9, (3 * t * y) % 9) for t in range(3)) for (x, y) in ((1, 0), (0, 1), (1, 1), (1, 2))]))
    n = 0
    for G, Q, lines in cases:
        for l in lines:  # lines are subgroups meeting trivially
            for a in l:
                for b in l:
                    assert G.op(a, b) in l
        kmax = 3
        c = series_recurrence(G.N, Q, kmax)
        allr = set(G.elems)
        for k in range(1, kmax + 1):
            tot = 0
            for dirs in itertools.product(range(Q + 1), repeat=k):
                comps = [lines[t] for t in dirs]
                tot += count_roots(G, comps, [allr] * k, [], [set()] * k)
            assert Fraction(tot, (Q + 1) ** k * G.N ** k) == z_value(G.N, Q, k, c), (G.name, k)
            n += 1
    return n


VIOL = [("(Z/4Z)^6", 4 ** 6, 8), ("(Z/4Z)^8", 4 ** 8, 16), ("(Z/9Z)^4", 9 ** 4, 9),
        ("(Z/9Z)^6", 9 ** 6, 27), ("(Z/25Z)^4", 25 ** 4, 25)]
TABLE4_KMIN = {"(Z/4Z)^6": 33, "(Z/4Z)^8": 63, "(Z/9Z)^4": 37, "(Z/9Z)^6": 105, "(Z/25Z)^4": 97}


def violations(span: int = 2) -> dict:
    """Least k with Z_k < (N)_{kQ}/N^{kQ}, and the inequality for all k from there to span * kmin."""
    out = {}
    for lab, N, Q in VIOL:
        h = N // (Q * Q)
        K = 1
        c = series_recurrence(N, Q, 1)
        kmin = None
        # incremental integers: L_k = k! c_k N^{kQ}, R_k = (N)_{kQ} (h(Q+1)Q)^k
        fact, NkQ, ffk, base = 1, 1, 1, 1
        k = 0
        while True:
            k += 1
            if k >= len(c):
                c = series_recurrence(N, Q, 2 * k + 8)
            fact *= k
            NkQ *= N ** Q
            for t in range((k - 1) * Q, k * Q):
                ffk *= N - t
            base *= h * (Q + 1) * Q
            viol = fact * c[k] * NkQ < ffk * base
            if kmin is None and viol:
                kmin = k
            if kmin is not None:
                assert viol, (lab, k)
                if k >= span * kmin:
                    break
            assert k <= N // Q
        out[lab] = kmin
    return out


# ---------------------------------------------------------------------------
# Corollary 2.4
# ---------------------------------------------------------------------------

def cor24_ineq(ell, N, s, xi) -> bool:
    a = 0
    while ell ** (a + 1) <= xi and ell ** (4 * (a + 1)) <= N:
        a += 1
    Q = ell ** a
    assert 2 * a <= s and Q >= 64 and 81 * Q * Q <= N
    c = 20 * ell * ell + 1
    # want: max(20N/Q^2, 4 sqrt N) + Q <= c * max(N/xi^2, sqrt N).
    # Sufficient (each checked exactly): 20N/Q^2 + Q <= c*max(...) and 4 sqrt N + Q <= c*max(...)
    ok1 = Fraction(20 * N, Q * Q) + Q <= c * Fraction(N, xi * xi) or (Fraction(20 * N, Q * Q) + Q) ** 2 <= c * c * N
    # 4 sqrt N + Q <= (4 + 1) sqrt N <= c sqrt N since Q <= sqrt N / 9
    ok2 = 81 * Q * Q <= N and 5 <= c
    return ok1 and ok2


def cor24_grid_b() -> int:
    n = 0
    for ell in (2, 3, 5, 7, 11, 13):
        m = 1
        while ell ** m < (64 * ell) ** 4:
            m += 1
        for e in range(m, m + 7):
            N = ell ** e
            for s in {(e + 1) // 2, e}:
                xs = {64 * ell, 64 * ell + 1, math.isqrt(math.isqrt(N)), math.isqrt(math.isqrt(N)) + 1, math.isqrt(N), N}
                xs |= {ell ** t + d for t in range(1, e + 1) for d in (-1, 0, 1)}
                for xi in xs:
                    if 64 * ell <= xi <= N:
                        assert cor24_ineq(ell, N, s, xi), (ell, N, s, xi)
                        n += 1
    assert n >= 300
    return n


# ---------------------------------------------------------------------------
# Theorem 5 with exact greedy-chain factor
# ---------------------------------------------------------------------------

def thm5_check(G: Grp, comps, F, noneq, excl):
    op, e = G.op, G.e
    sizes = [len(c) for c in comps]
    k = sum(1 for s in sizes if s >= 2)
    assert k <= 2 and sizes == sorted(sizes, reverse=True)
    K = len(comps)
    Np = G.N - len(F)
    roots, M, trans = [], [], []
    for c in comps:
        r = {g for g in G.elems if all(op(g, a) not in F for a in c)}
        roots.append(r)
        M.append(len(r))
        trans.append([frozenset(op(g, a) for a in c) for g in r])
    if min(M) == 0 or sum(sizes) > Np:
        return None
    u = []
    for j in range(K):
        cnt = {}
        for t in trans[j]:
            for x in t:
                cnt[x] = cnt.get(x, 0) + 1
        u.append({x: Fraction(v, M[j]) for x, v in cnt.items()})
    uh = [max(u[j].values()) for j in range(K)]
    s_F = sum(sizes[j] ** 2 * uh[j] for j in range(k))
    m_F = sum((sizes[j] - 1) * uh[j] for j in range(k))
    if s_F > Fraction(1, 8):
        return None
    sg = 0
    for i in range(k):
        if sg * uh[i] > Fraction(1, 16):
            return None
        sg += sizes[i]
    for i in range(k, K):
        if 4 * sg > Np:
            return None
        sg += 1
    v = [0] * K
    for t in noneq:
        v[t[0]] += 1
    bad = [set() for _ in range(K)]
    for (j, a, E) in excl:
        v[j] += len(E)
        bad[j] |= {op(x, G.inv[comps[j][a]]) for x in E}
    d = [Fraction(v[j], M[j]) for j in range(K)]
    if max(d) > Fraction(1, 2):
        return None
    H = sum(uh[:k], Fraction(0))
    pen = sum(d[j] * (Fraction(11, 5) + Fraction(66, 25) * sizes[j] * H) for j in range(k)) + \
        sum(Fraction(11, 5) * d[j] for j in range(k, K))
    gam = Fraction(0)
    if k == 2:
        ov = sum(max(0, len(x & y) - 1) for x in trans[1] for y in trans[0])
        gam = Fraction(ov, M[0] * M[1])
    # exact product of b_i^#(F): b_1 = 1; b_2 = E_{S ~ mu_2} prod_{x in S} (1 - u_1(x))
    prodb = Fraction(1)
    if k == 2:
        prodb = sum((math.prod((1 - u[0].get(x, 0) for x in t), start=Fraction(1)) for t in trans[1]), Fraction(0)) / M[1]
    cnt = count_roots(G, comps, roots, noneq, bad)
    pm = math.prod(M[:k])
    sing, sg = 1, sum(sizes[:k])
    for i in range(k, K):
        sing *= Np - sg
        sg += 1
    lhs = Fraction(cnt, pm * sing) / prodb
    assert ge_exp(lhs, gam / 3 - 4 * s_F * m_F - pen), (G.name, cnt)
    return cnt, max(d)


def lcg(x):
    return (1103515245 * x + 12345) & 0x7FFFFFFF


def thm5_suite_b() -> tuple[int, int]:
    groups = [cyclic(128), cyclic(131), xor_group(7), dihedral(64), symmetric(5), cyclic(256), abelian((16, 16))]
    st = 2718281
    n = nhalf = 0
    for G in groups:
        el = G.elems
        Nn = G.N
        for Fsize in (0, Nn // 8, Nn // 4):
            st = lcg(st)
            F = {el[(st + 5 * t) % Nn] for t in range(Fsize)}
            free = [x for x in el if x not in F]
            one = el[1]
            three = el[3]
            shapes = [[(G.e, one), (G.e,), (G.e,)], [(G.e, three), (G.e,), (G.e,)]]
            if Nn >= 256 and Fsize <= Nn // 8:
                shapes.append([(G.e, one), (G.e, el[2]), (G.e,)])
            for sh in shapes:
                for lev in range(4):
                    noneq, excl = [], []
                    for _ in range([0, 2, Nn // 8, Nn // 6][lev]):
                        st = lcg(st)
                        j = 1 + st % (len(sh) - 1)
                        st = lcg(st)
                        l = st % j
                        st = lcg(st)
                        noneq.append((j, st % len(sh[j]), l, (st >> 3) % len(sh[l]), el[(st >> 5) % Nn]))
                    if lev == 3:
                        vl = sum(1 for t in noneq if t[0] == len(sh) - 1)
                        st = lcg(st)
                        excl.append((len(sh) - 1, 0, {free[(st + t) % len(free)] for t in range(len(free) // 2 - vl)}))
                    r = thm5_check(G, sh, F, noneq, excl)
                    if r is not None:
                        n += 1
                        nhalf += r[1] == Fraction(1, 2)
    assert n >= 100 and nhalf >= 10, (n, nhalf)
    return n, nhalf


def special_b() -> int:
    n = 0
    st = 99
    for G in (cyclic(128), xor_group(7), dihedral(64)):
        el, Nn = G.elems, G.N
        for sh in ([(G.e, el[1]), (G.e, el[5])], [(G.e, el[1]), (G.e,), (G.e,)]):
            p = sum(map(len, sh))
            e = p - len(sh)
            for v in (0, 4, Nn // 8, Nn // 2):
                noneq = []
                for _ in range(v):
                    st = lcg(st)
                    j = 1 + st % (len(sh) - 1)
                    st = lcg(st)
                    noneq.append((j, st % len(sh[j]), st % j, (st >> 4) % len(sh[st % j]), el[(st >> 6) % Nn]))
                allr = set(el)
                c = count_roots(G, sh, [allr] * len(sh), noneq, [set()] * len(sh))
                ff = math.prod(range(Nn - p + 1, Nn + 1))
                assert ge_exp(Fraction(c * Nn ** e, ff), Fraction(-12 * v, 5 * Nn))
                n += 1
    return n


def main():
    ap = argparse.ArgumentParser(description="Method B checks for the statements added in version 2")
    ap.parse_args()
    e = prop25_enum()
    km = violations()
    assert km == TABLE4_KMIN, km
    g = cor24_grid_b()
    t5, th = thm5_suite_b()
    sp = special_b()
    print("V2B kmin " + " ".join(f"{lab}:{km[lab]}" for lab, *_ in VIOL))
    print(f"VERIFY_INDEPENDENT_V2_OK: prop25_enum={e} violations={len(km)} cor24_grid={g} "
          f"thm5_exact_chain={t5} d_half={th} special_case={sp}")


if __name__ == "__main__":
    main()
