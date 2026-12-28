#!/usr/bin/env python3
"""Stress file: tries to break the finite and numerical claims of the paper by other routes.

S1  Theorem 1 by counting factorizations sigma1*sigma2 = tau of one representative tau of every
    cycle type (a route not used by the three verifiers), N = 6..12, both products C_2^2 and C_3^2.
S2  Identity (3) on central characters for every partition of N = 6..30 (Murnaghan-Nakayama on
    beta-sets), Corollary 1.1 for N = 9..30, sharpness at N = 8 (only (4,2,1,1)), N = 3..7.
S3  Lee's relation (3.4.2) of arXiv:2601.01379v2, rewritten with omega = |C| chi / chi(1), equals
    identity (3) restricted to chi(5) = chi(3,3) = 0 (exact Fractions, many N and values).
S4  Lemma 2.1 by brute-force enumeration of permutations / matchings / Hamiltonian cycles with
    entries kept as symbols (a fourth implementation), small sizes.
S5  Constants: H_max in (216/100, 217/100) by rational interval bisection on [0,1] (no Sturm),
    (100/217)^8 > 1/512, c_tr > 0.285416, B_Imm(N) formula for N = 9..3000, and the sizes
    (about 3.0e6, 4.7e7, 3.6e9, 8.0e7 times sqrt(M)) above which Theorem 2a exceeds the trivial bound.
S6  Inequalities of Lemma 3.1 and Theorems 3a/3b: gate-count identity, binomial bounds.
S7  False variants (each must be rejected) and the python -O refusal of every script.
Every check asserts. Exact integer/Fraction arithmetic only.
"""
import itertools
import math
import os
import subprocess
import sys
from fractions import Fraction
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

CHECKS = 0


def ok(cond, msg="check failed"):
    global CHECKS
    assert cond, msg
    CHECKS += 1


# ---------------------------------------------------------------- permutations
def compose(a, b):  # (a*b)(i) = a(b(i)), right-to-left
    return tuple(a[b[i]] for i in range(len(a)))


def inverse(a):
    r = [0] * len(a)
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)


def cycle_type(p):
    n, seen, ct = len(p), [False] * len(p), []
    for i in range(n):
        if not seen[i]:
            L, j = 0, i
            while not seen[j]:
                seen[j] = True
                j = p[j]
                L += 1
            ct.append(L)
    return tuple(sorted(ct, reverse=True))


def from_cycles(n, cycles):
    p = list(range(n))
    for c in cycles:
        for k in range(len(c)):
            p[c[k]] = c[(k + 1) % len(c)]
    return tuple(p)


def all_k_cycles(n, k):
    out = []
    for sub in itertools.combinations(range(n), k):
        first = sub[0]
        for rest in itertools.permutations(sub[1:]):
            out.append(from_cycles(n, [(first,) + rest]))
    return out


def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def rep_of_type(n, ct):
    cycles, s = [], 0
    for L in ct:
        cycles.append(tuple(range(s, s + L)))
        s += L
    return from_cycles(n, cycles)


def class_size(n, ct):
    z = 1
    for L in set(ct):
        m = ct.count(L)
        z *= L ** m * math.factorial(m)
    return math.factorial(n) // z


def pad(n, head):
    return tuple(head) + (1,) * (n - sum(head))


def product_coeffs(n, k):
    """coefficients of C_k^2 (k = 2 or 3) on each class, by counting factorizations of one rep."""
    cyc = all_k_cycles(n, k)
    cset = set(cyc)
    res = {}
    for ct in partitions(n):
        tau = rep_of_type(n, ct)
        cnt = sum(1 for s1 in cyc if compose(inverse(s1), tau) in cset)
        if cnt:
            res[ct] = cnt
    return res


def s1_class_algebra():
    for n in range(6, 13):
        c2 = product_coeffs(n, 2)
        e, t3, t22 = pad(n, ()), pad(n, (3,)), pad(n, (2, 2))
        ok(c2 == {e: math.comb(n, 2), t3: 3, t22: 2}, f"C_2^2 at N={n}: {c2}")
        c3 = product_coeffs(n, 3)
        want = {e: 2 * math.comb(n, 3), t3: 3 * n - 8, t22: 8, pad(n, (5,)): 5, pad(n, (3, 3)): 2}
        ok(c3 == want, f"C_3^2 at N={n}: {c3}")
        # identity (3) as an identity of class-coefficient vectors
        lhs = dict(c3)
        lhs[t3] = lhs.get(t3, 0) - (3 * n - 20)
        lhs[pad(n, (5,))] -= 5
        lhs[pad(n, (3, 3))] -= 2
        rhs = {k: 4 * v for k, v in c2.items()}
        rhs[e] += Fraction(2, 3) * math.comb(n, 2) * (n - 8)
        keys = set(lhs) | set(rhs)
        ok(all(lhs.get(k, 0) == rhs.get(k, 0) for k in keys), f"identity (3) at N={n}")
        ok(class_size(n, pad(n, (3, 3))) == 40 * math.comb(n, 6))
    return "N=6..12"


# ---------------------------------------------------------------- characters (beta-sets)
def beta_set(lam, n_beads):
    lam = list(lam) + [0] * (n_beads - len(lam))
    return tuple(sorted((lam[i] + n_beads - 1 - i for i in range(n_beads)), reverse=True))


@lru_cache(maxsize=None)
def chi_beta(beta, mu):
    if not mu:
        return 1
    r, rest = mu[0], mu[1:]
    bs = set(beta)
    total = 0
    for b in beta:
        if b - r >= 0 and (b - r) not in bs:
            between = sum(1 for c in beta if b - r < c < b)
            nb = tuple(sorted((bs - {b}) | {b - r}, reverse=True))
            total += (-1) ** between * chi_beta(nb, rest)
    return total


def chi(lam, mu):
    n = sum(lam)
    mu = tuple(sorted((x for x in mu if x > 1), reverse=True)) + (1,) * sum(1 for x in mu if x == 1)
    return chi_beta(beta_set(lam, n), mu)


def omega(lam, head):
    n = sum(lam)
    ct = pad(n, head)
    return Fraction(class_size(n, ct) * chi(lam, ct), chi(lam, pad(n, ())))


def s2_characters():
    count = 0
    for n in range(6, 31):
        rhs0 = Fraction(2, 3) * math.comb(n, 2) * (n - 8)
        for lam in partitions(n):
            w2, w3, w5, w33 = (omega(lam, h) for h in ((2,), (3,), (5,), (3, 3)))
            for w in (w2, w3, w5, w33):
                ok(w.denominator == 1)
            ok(w3 ** 2 - (3 * n - 20) * w3 - 5 * w5 - 2 * w33 == rhs0 + 4 * w2 ** 2, f"(3) at {lam}")
            triple = (chi(lam, pad(n, (3,))), chi(lam, pad(n, (5,))), chi(lam, pad(n, (3, 3))))
            if n >= 9:
                ok(any(triple), f"triple zero at {lam}")
            count += 1
    zeros8 = [lam for lam in partitions(8)
              if chi(lam, pad(8, (3,))) == chi(lam, pad(8, (5,))) == chi(lam, pad(8, (3, 3))) == 0]
    ok(zeros8 == [(4, 2, 1, 1)], zeros8)
    ok(chi((4, 2, 1, 1), (7, 1)) == -1)
    for n in range(3, 8):
        for lam in partitions(n):
            ok(any(chi(lam, pad(n, (r,))) for r in (3, 4, 5) if r <= n), f"N={n} {lam}")
    # the characteristic hypothesis of Theorem 2a(3) is needed: a gcd > 1 occurs at N = 9
    g = math.gcd(*(chi((6, 3), pad(9, h)) for h in ((3,), (5,), (3, 3))))
    ok(g == 2, g)
    return count


def s3_lee():
    for n in range(9, 60):
        for w2 in (Fraction(0), Fraction(1), Fraction(-7, 3), Fraction(11, 2)):
            for w3 in (Fraction(0), Fraction(5), Fraction(-13, 4)):
                t2 = 2 * w2 / (n * (n - 1))
                t3 = 3 * w3 / (n * (n - 1) * (n - 2))
                lee = (t3 ** 2 + Fraction(-9 * n + 60, n * (n - 1) * (n - 2)) * t3
                       - Fraction(9, (n - 2) ** 2) * t2 ** 2 - Fraction(3 * (n - 8), n * (n - 1) * (n - 2) ** 2))
                ours = w3 ** 2 - (3 * n - 20) * w3 - 4 * w2 ** 2 - Fraction(2, 3) * math.comb(n, 2) * (n - 8)
                ok(lee * Fraction(n * (n - 1) * (n - 2), 3) ** 2 == ours)
                # Lee's integer curve (3.4.3) at omega(2) = 0
                if w2 == 0:
                    ok(w3 ** 2 + (-3 * n + 20) * w3 - Fraction(n * (n - 1) * (n - 8), 3) == ours)


# ---------------------------------------------------------------- pullbacks by enumeration
def blocks(n1, n2, n3):
    return list(range(n1)), list(range(n1, n1 + n2)), list(range(n1 + n2, n1 + n2 + n3))


def tr_terms(n1, n2, n3):
    return {(("A", i, j), ("B", j, k), ("C", k, i)): 1
            for i in range(n1) for j in range(n2) for k in range(n3)}


def part111(weighted_terms):
    """weighted_terms: iterable of (coef, list of entries); entries are 1 or ('A'|'B'|'C', r, c).
    Returns the multidegree-(1,1,1) part as {sorted symbol tuple: coef}."""
    out = {}
    for coef, ents in weighted_terms:
        syms = [e for e in ents if e != 1]
        if any(e == 0 for e in ents):
            continue
        kinds = sorted(s[0] for s in syms)
        if kinds != ["A", "B", "C"]:
            continue
        key = tuple(sorted(syms))
        out[key] = out.get(key, 0) + coef
    return {k: v for k, v in out.items() if v}


def norm(d):
    return {tuple(sorted(k)): v for k, v in d.items() if v}


def x3(n1, n2, n3):
    N = n1 + n2 + n3
    M = [[0] * N for _ in range(N)]
    for r in range(N):
        M[r][r] = 1
    for i in range(n1):
        for j in range(n2):
            M[i][n1 + j] = ("A", i, j)
    for j in range(n2):
        for k in range(n3):
            M[n1 + j][n1 + n2 + k] = ("B", j, k)
    for k in range(n3):
        for i in range(n1):
            M[n1 + n2 + k][i] = ("C", k, i)
    return M


def x5(n1, n2, n3):
    sizes = [n1, n2, n3, n1, n1]
    off = [sum(sizes[:t]) for t in range(5)]
    N = sum(sizes)
    M = [[0] * N for _ in range(N)]
    for r in range(N):
        M[r][r] = 1
    for i in range(n1):
        for j in range(n2):
            M[off[0] + i][off[1] + j] = ("A", i, j)
    for j in range(n2):
        for k in range(n3):
            M[off[1] + j][off[2] + k] = ("B", j, k)
    for k in range(n3):
        for i in range(n1):
            M[off[2] + k][off[3] + i] = ("C", k, i)
    for i in range(n1):
        M[off[3] + i][off[4] + i] = 1
        M[off[4] + i][off[0] + i] = 1
    return M


def x33(n1, n2, n3):
    inner = x3(n1, n2, n3)
    N = 3 + len(inner)
    M = [[0] * N for _ in range(N)]
    M[0][1] = M[1][2] = M[2][0] = 1
    for r in range(len(inner)):
        for c in range(len(inner)):
            M[3 + r][3 + c] = inner[r][c]
    return M


def imm_terms(M, weight):
    N = len(M)
    for p in itertools.permutations(range(N)):
        ents = [M[i][p[i]] for i in range(N)]
        if any(e == 0 for e in ents):
            continue
        yield weight(p), ents


def hc_matrix(n1, n2, n3):
    N = n1 + n2 + n3
    M = [[0] * N for _ in range(N)]
    for r in range(N):
        M[r][(r + 1) % N] = 1
    for i in range(n1):
        for j in range(n2):
            M[i][(n1 + j + 1) % N] = ("A", i, j)
    for j in range(n2):
        for k in range(n3):
            M[n1 + j][(n1 + n2 + k + 1) % N] = ("B", j, k)
    for k in range(n3):
        for i in range(n1):
            M[n1 + n2 + k][(i + 1) % N] = ("C", k, i)
    return M


def haf_terms(S, V):
    def rec(rem):
        if not rem:
            yield []
            return
        u = rem[0]
        for v in rem[1:]:
            e = S.get(frozenset((u, v)), 0)
            if e == 0:
                continue
            nr = [x for x in rem if x not in (u, v)]
            for rest in rec(nr):
                yield [e] + rest
    for ents in rec(list(range(V))):
        yield 1, ents


def haf_matrix(n1, n2, n3):
    N = n1 + n2 + n3
    S = {}
    u = lambda r: 2 * r
    v = lambda r: 2 * r + 1
    for r in range(N):
        S[frozenset((u(r), v(r)))] = 1
    for i in range(n1):
        for j in range(n2):
            S[frozenset((v(i), u(n1 + j)))] = ("A", i, j)
    for j in range(n2):
        for k in range(n3):
            S[frozenset((v(n1 + j), u(n1 + n2 + k)))] = ("B", j, k)
    for k in range(n3):
        for i in range(n1):
            S[frozenset((v(n1 + n2 + k), u(i)))] = ("C", k, i)
    return S, 2 * N


def uhc_terms(N, n1, n2, n3, step=3):
    S = {}
    for r in range(N):
        S[frozenset((r, (r + 1) % N))] = 1
    a = lambda i: step * i
    b = lambda j: step * (n1 + j)
    c = lambda k: step * (n1 + n2 + k)
    for i in range(n1):
        for j in range(n2):
            S[frozenset((a(i), b(j) + 1))] = ("A", i, j)
    for j in range(n2):
        for k in range(n3):
            S[frozenset((b(j), c(k) + 1))] = ("B", j, k)
    for k in range(n3):
        for i in range(n1):
            S[frozenset((c(k), a(i) + 1))] = ("C", k, i)
    for rest in itertools.permutations(range(1, N)):
        if rest[0] > rest[-1]:
            continue  # each undirected cycle once
        cyc = (0,) + rest
        ents = [S.get(frozenset((cyc[t], cyc[(t + 1) % N])), 0) for t in range(N)]
        if 0 in ents:
            continue
        yield 1, ents


def s4_pullbacks():
    sizes = [(1, 1, 1), (1, 1, 2), (2, 1, 1), (1, 2, 1), (2, 2, 1)]
    for n1, n2, n3 in sizes:
        tr = norm(tr_terms(n1, n2, n3))
        N = n1 + n2 + n3
        ok(part111(imm_terms(x3(n1, n2, n3), lambda p: 1)) == tr, "Per")
        sgn = lambda p: (-1) ** (len(p) - len(cycle_type(p)))
        ok(part111(imm_terms(x3(n1, n2, n3), sgn)) == tr, "det sign +")
        for lam in [(N,), (N - 1, 1), (N - 2, 1, 1)] if N >= 3 else []:
            c = chi(lam, pad(N, (3,)))
            got = part111(imm_terms(x3(n1, n2, n3), lambda p: chi(lam, cycle_type(p))))
            ok(got == {k: c * v for k, v in tr.items() if c * v}, f"Imm {lam}")
        ok(part111(imm_terms(hc_matrix(n1, n2, n3), lambda p: 1 if len(cycle_type(p)) == 1 else 0)) == tr, "HC")
        S, V = haf_matrix(n1, n2, n3)
        ok(part111(haf_terms(S, V)) == tr, "Haf")
        if N + 3 <= 8:
            M = x33(n1, n2, n3)
            lam = (N + 3 - 2, 2)
            c = chi(lam, pad(N + 3, (3, 3)))
            got = part111(imm_terms(M, lambda p: chi(lam, cycle_type(p))))
            ok(got == {k: c * v for k, v in tr.items() if c * v}, "X33")
            ok(all(cycle_type(p) == pad(N + 3, (3, 3)) for _, p in
                   ((None, p) for p in itertools.permutations(range(N + 3))
                    if all(M[i][p[i]] != 0 for i in range(N + 3))
                    and sorted(e[0] for e in (M[i][p[i]] for i in range(N + 3)) if e != 1) == ["A", "B", "C"])))
    for n1, n2, n3 in [(1, 1, 1), (1, 1, 2), (1, 2, 1)]:
        M = x5(n1, n2, n3)
        N = len(M)
        tr = norm(tr_terms(n1, n2, n3))
        for lam in [(N,), (N - 1, 1), (N - 3, 3)]:
            c = chi(lam, pad(N, (5,)))
            got = part111(imm_terms(M, lambda p: chi(lam, cycle_type(p))))
            ok(got == {k: c * v for k, v in tr.items() if c * v}, f"X5 {lam}")
    for N in (9, 10):
        m = N // 3
        tr = norm(tr_terms(1, 1, m - 2))
        ok(part111(uhc_terms(N, 1, 1, m - 2)) == tr, f"UHC N={N}")
    # step 2 is not enough: N = 6 with (1,1,1) chords at spacing 2 gives spurious terms
    bad = part111(uhc_terms(6, 1, 1, 1, step=2))
    ok(bad != norm(tr_terms(1, 1, 1)), "UHC step 2 unexpectedly exact")


# ---------------------------------------------------------------- constants
def iroot_floor(n, k):
    lo, hi = 0, 1
    while hi ** k <= n:
        hi *= 2
    while lo < hi - 1:
        mid = (lo + hi) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid
    return lo


S = 10 ** 15


def pow_up(x, p, q):
    """rational upper bound for x^(p/q), x >= 0 rational"""
    v = x ** p * S ** q
    r = iroot_floor(v.numerator // v.denominator + 1, q) + 1
    return Fraction(r, S)


def pow_down(x, p, q):
    v = x ** p * S ** q
    r = iroot_floor(v.numerator // v.denominator, q)
    return Fraction(r, S)


def s5_constants():
    # H_max < 217/100: on [a,b], h(x) <= b^(9/8) + 3 b^(3/4) (1-a)^(3/8)
    C = Fraction(217, 100)
    stack = [(Fraction(0), Fraction(1))]
    pieces = 0
    while stack:
        a, b = stack.pop()
        ub = pow_up(b, 9, 8) + 3 * pow_up(b, 3, 4) * pow_up(1 - a, 3, 8)
        if ub < C:
            pieces += 1
            continue
        ok(b - a > Fraction(1, 10 ** 7), "bisection did not certify H_max < 217/100")
        m = (a + b) / 2
        stack += [(a, m), (m, b)]
    x = Fraction(78355, 100000)
    lb = pow_down(x, 9, 8) + 3 * pow_down(x, 3, 4) * pow_down(1 - x, 3, 8)
    ok(lb > Fraction(216, 100), "H_max > 2.16")
    ok(Fraction(100, 217) ** 8 > Fraction(1, 512))
    ok((Fraction(502255, 10 ** 6)) ** 9 < Fraction(100, 217) ** 8 < Fraction(502256, 10 ** 6) ** 9)
    # 1600/(217*18^(9/8)) in (0.285416, 0.285417):  18^9 vs (1600/(217 t))^8
    for t, sense in ((Fraction(285416, 10 ** 6), 1), (Fraction(285417, 10 ** 6), -1)):
        lhs = Fraction(1600, 217) ** 8 / t ** 8
        ok((lhs > 18 ** 9) if sense == 1 else (lhs < 18 ** 9))
    # B_Imm(N): min(a^(9/4), b^(3/4) c^(3/2)) with a=(N-3)//3, b=N//9, c=N//3; for N>=12 second term
    for N in range(9, 3001):
        a, b, c = (N - 3) // 3, N // 9, N // 3
        if N >= 12:
            ok(b ** 3 * c ** 6 < a ** 9, f"B_Imm at {N}")
        else:
            ok(a == 2 and 2 ** 9 < b ** 3 * c ** 6, f"B_Imm small {N}")
    ok(Fraction(4, 3) ** 9 < 27)
    # thresholds where Theorem 2a beats the trivial bound (paper: 3.0e6, 4.7e7 hafnian, 3.6e9 UHC, 8.0e7 immanants, times sqrt(M))
    c_lo, c_hi = Fraction(285416, 10 ** 6), Fraction(285417, 10 ** 6)
    ok(Fraction(295, 100) * 10 ** 6 < 3 ** 9 / c_hi ** 4 and 3 ** 9 / c_lo ** 4 < Fraction(305, 100) * 10 ** 6)
    ok(Fraction(795, 100) * 10 ** 7 < 27 ** 4 / c_hi ** 4 and 27 ** 4 / c_lo ** 4 < Fraction(805, 100) * 10 ** 7)
    ok(Fraction(465, 100) * 10 ** 7 < 16 * 3 ** 9 / c_hi ** 4 and 16 * 3 ** 9 / c_lo ** 4 < Fraction(475, 100) * 10 ** 7)  # hafnian
    ok(Fraction(355, 100) * 10 ** 9 < Fraction(3 ** 18, 16) / c_hi ** 4 and Fraction(3 ** 18, 16) / c_lo ** 4 < Fraction(365, 100) * 10 ** 9)  # UHC
    return pieces


def s6_inequalities():
    for M in range(1, 40):
        for P in range(1, 6):
            for Ql in range(0, 30, 3):
                for Qs in range(0, 30, 4):
                    W = Ql + Qs
                    diff = (2 * M + 1) * (W + P) - ((2 * M - 1) * Ql + 2 * Qs + P + 2)
                    ok(diff == 2 * Ql + (2 * M - 1) * Qs + 2 * M * P - 2 and diff >= 0)
    e_lo = Fraction(2718, 1000)
    for M in range(1, 70):
        for d in range(1, 70):
            ok(math.comb(M + d, d) <= (2 * e_lo * M) ** d)
            ok(math.comb(M + d, d) - M - 1 >= 0)
    for N in range(1, 80):
        for M in range(1, N + 1):
            ok(math.comb(M + N, M) <= (2 * e_lo * N) ** M)
    # monomial count of step 2 in Lemma 3.1: m -> binom(m+d,d) - m - 1 nondecreasing
    for d in range(1, 30):
        vals = [math.comb(m + d, d) - m - 1 for m in range(0, 40)]
        ok(all(x <= y for x, y in zip(vals, vals[1:])))


# ---------------------------------------------------------------- false variants
def expect_fail(fn):
    try:
        fn()
    except AssertionError:
        return True
    return False


def s7_mutations():
    muts = []

    def m1():  # wrong coefficient of C_3 in (3)
        n = 9
        for lam in partitions(n):
            w2, w3, w5, w33 = (omega(lam, h) for h in ((2,), (3,), (5,), (3, 3)))
            assert w3 ** 2 - (3 * n - 19) * w3 - 5 * w5 - 2 * w33 == Fraction(2, 3) * math.comb(n, 2) * (n - 8) + 4 * w2 ** 2
    muts.append(m1)

    def m2():  # class size 20 binom(N,6)
        assert class_size(9, pad(9, (3, 3))) == 20 * math.comb(9, 6)
    muts.append(m2)

    def m3():  # claim N = 8 has no triple zero
        assert all(chi(l, pad(8, (3,))) or chi(l, pad(8, (5,))) or chi(l, pad(8, (3, 3))) for l in partitions(8))
    muts.append(m3)

    def m4():  # coefficient 3N-7 of C_3 in C_3^2
        assert product_coeffs(7, 3)[pad(7, (3,))] == 3 * 7 - 7
    muts.append(m4)

    def m5():  # HC shortcut shifted by 0 instead of +1
        n1 = n2 = n3 = 1
        M = hc_matrix(n1, n2, n3)
        M2 = [row[:] for row in M]
        for r in range(3):
            for c in range(3):
                if M[r][c] not in (0, 1):
                    M2[r][c] = 0
        M2[0][1] = ("A", 0, 0)
        assert part111(imm_terms(M2, lambda p: 1 if len(cycle_type(p)) == 1 else 0)) == norm(tr_terms(1, 1, 1))
    muts.append(m5)

    def m6():  # H_max < 216/100
        assert pow_down(Fraction(78355, 100000), 9, 8) + 3 * pow_down(Fraction(78355, 100000), 3, 4) * pow_down(Fraction(21645, 100000), 3, 8) < Fraction(216, 100)
    muts.append(m6)

    def m7():  # (100/217)^(8/9) = 0.502985...
        assert Fraction(502985, 10 ** 6) ** 9 < Fraction(100, 217) ** 8
    muts.append(m7)

    def m8():  # B_Imm uses the first term at N = 12
        a, b, c = 3, 1, 4
        assert a ** 9 <= b ** 3 * c ** 6
    muts.append(m8)

    def m9():  # Lee's relation with factor 1/2 instead of 1/3
        n, w3 = 12, Fraction(5)
        t3 = 3 * w3 / (n * (n - 1) * (n - 2))
        lee = t3 ** 2 + Fraction(-9 * n + 60, n * (n - 1) * (n - 2)) * t3 - Fraction(3 * (n - 8), n * (n - 1) * (n - 2) ** 2)
        assert lee * Fraction(n * (n - 1) * (n - 2), 2) ** 2 == w3 ** 2 - (3 * n - 20) * w3 - Fraction(n * (n - 1) * (n - 8), 3)
    muts.append(m9)

    def m10():  # binom(M+N,M) <= N^M (factor 2e dropped)
        assert all(math.comb(M + N, M) <= N ** M for N in range(1, 10) for M in range(1, N + 1))
    muts.append(m10)

    rejected = sum(1 for m in muts if expect_fail(m))
    ok(rejected == len(muts), f"only {rejected}/{len(muts)} false variants rejected")
    return rejected, len(muts)


def s7_optimized_refusal():
    here = os.path.dirname(os.path.abspath(__file__))
    scripts = ["micro_test.py", "verifier_exact.py", "verify_cleanroom.py", "upstream_audit.py", "stress.py"]
    for s in scripts:
        r = subprocess.run([sys.executable, "-O", os.path.join(here, s)], capture_output=True, text=True)
        ok(r.returncode != 0 and "Verification requires assertions" in r.stderr, f"-O not refused by {s}")
    return len(scripts)


def main():
    s1 = s1_class_algebra()
    n_chars = s2_characters()
    s3_lee()
    s4_pullbacks()
    pieces = s5_constants()
    s6_inequalities()
    rej, tot = s7_mutations()
    nref = s7_optimized_refusal()
    print(f"class sums by factorization counts: {s1}; characters: identity (3) on {n_chars} partitions (N=6..30); "
          f"H_max < 217/100 certified on {pieces} subintervals")
    print(f"stress checks done: {CHECKS} checks passed, {rej}/{tot} false variants rejected, {nref}/{nref} -O refusals verified")
    return 0


if __name__ == "__main__":
    sys.exit(main())
