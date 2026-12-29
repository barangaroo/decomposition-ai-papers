#!/usr/bin/env python3
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

"""
Method A checks for the statements added in version 2: Corollary 2.4, Proposition 2.5 and Theorem 5.

Exact integer and rational arithmetic throughout; exp is enclosed by outward-rounded rational intervals
(helpers imported from micro_test.py, which is Method A for version 1).

  * Proposition 2.5: the closed form for Z_k(N, Q) against exact enumeration of all direction tuples in
    eight groups with a subgroup V of order Q^2 split into Q + 1 lines (Q = 2, 3, 4); and the five explicit
    violations 0 < Z_k < (N)_{kQ}/N^{kQ}, with the least violating k for each.
  * Corollary 2.4: the case analysis of its proof (the integer Q, the hypotheses of Theorem 2(1) and the
    final inequality) on a grid of (ell, N, s, xi).
  * Theorem 5: exact counts (bitset recursion over roots) against the bound of Theorem 5(1)-(2), with the
    product of the b_i^#(F) bounded below by either closed form of Theorem 3(3); and the special case
    exp(-2.4 v / N) (N)_p / N^e.
"""

import argparse
from fractions import Fraction
import itertools
import math
import sys

from micro_test import (
    CayleyGroup,
    assert_frac_ge_exp,
    ff_int,
    make_abelian_product,
    make_alternating_group,
    make_cyclic_group,
    make_dihedral_group,
    make_direct_product,
    make_elem_abelian_2,
    make_symmetric_group,
    neg_ln_one_minus_interval,
)


# ---------------------------------------------------------------------------
# Proposition 2.5: closed form by truncated polynomial powers (repeated squaring)
# ---------------------------------------------------------------------------

def _mul_trunc(a: list[int], b: list[int], K: int) -> list[int]:
    out = [0] * (K + 1)
    for i, ai in enumerate(a):
        if ai:
            for j in range(K + 1 - i):
                if b[j]:
                    out[i + j] += ai * b[j]
    return out


def line_series(N: int, Q: int, K: int) -> list[int]:
    """Coefficients c_0..c_K of ((Q+1)(1+y)^Q - Q)^h, h = N/Q^2."""
    assert N % (Q * Q) == 0
    h = N // (Q * Q)
    base = [0] * (K + 1)
    base[0] = 1
    for m in range(1, min(Q, K) + 1):
        base[m] = (Q + 1) * math.comb(Q, m)
    acc = [1] + [0] * K
    cur = base
    e = h
    while e:
        if e & 1:
            acc = _mul_trunc(acc, cur, K)
        e >>= 1
        if e:
            cur = _mul_trunc(cur, cur, K)
    return acc


def z_closed(N: int, Q: int, k: int, series: list[int] | None = None) -> Fraction:
    h = N // (Q * Q)
    c = series if series is not None else line_series(N, Q, k)
    return Fraction(math.factorial(k) * c[k], (h * (Q + 1) * Q) ** k)


# Spreads: (group, list of lines as tuples of element indices, each containing the identity 0)

def gf4_mul(a: int, b: int) -> int:
    t = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    return t[a][b]


def spread_gf4(nbits: int) -> tuple[CayleyGroup, list[tuple[int, ...]]]:
    """F_2^nbits (nbits >= 4); V = low 4 bits = F_4^2 with (a, b) -> a + 4b; the 5 F_4-lines."""
    G = make_elem_abelian_2(nbits)
    lines = []
    for s in range(4):
        lines.append(tuple(sorted(t + 4 * gf4_mul(t, s) for t in range(4))))
    lines.append(tuple(sorted(4 * t for t in range(4))))
    return G, lines


def spread_from_involutions(G: CayleyGroup, V: list[int]) -> list[tuple[int, ...]]:
    """Q = 2: V is a Klein four-group containing 0; its three lines are {0, v}."""
    assert len(V) == 4 and 0 in V
    for a in V:
        for b in V:
            assert G.mul[a][b] in V
    return [(0, v) for v in V if v != 0]


def spreads_for_check() -> list[tuple[str, CayleyGroup, int, list[tuple[int, ...]]]]:
    out = []
    G = make_abelian_product((4, 4))  # index of (a, b) is 4a + b
    V = [4 * a + b for a in (0, 2) for b in (0, 2)]
    out.append(("(Z/4)^2", G, 2, spread_from_involutions(G, V)))
    D8 = make_dihedral_group(4)  # (r, s) has index r + 4s
    out.append(("D_8", D8, 2, spread_from_involutions(D8, [0, 2, 4, 6])))
    A4 = make_alternating_group(4)
    invs = [i for i in range(1, A4.N) if A4.mul[i][i] == 0]
    assert len(invs) == 3
    out.append(("A_4", A4, 2, spread_from_involutions(A4, [0] + invs)))
    F23 = make_elem_abelian_2(3)
    out.append(("F_2^3", F23, 2, spread_from_involutions(F23, [0, 1, 2, 3])))
    G = make_abelian_product((3, 3, 2))  # index of (a, b, c) is 6a + 2b + c
    idx = lambda a, b: 6 * (a % 3) + 2 * (b % 3)
    lines3 = [tuple(sorted(idx(t * x, t * y) for t in range(3))) for (x, y) in ((1, 0), (0, 1), (1, 1), (1, 2))]
    out.append(("Z/3xZ/3xZ/2", G, 3, lines3))
    G = make_abelian_product((9, 9))  # index of (a, b) is 9a + b
    idx9 = lambda a, b: 9 * (a % 9) + (b % 9)
    lines9 = [tuple(sorted(idx9(3 * t * x, 3 * t * y) for t in range(3))) for (x, y) in ((1, 0), (0, 1), (1, 1), (1, 2))]
    out.append(("(Z/9)^2", G, 3, lines9))
    for nb in (4, 5):
        Gq, lq = spread_gf4(nb)
        out.append((f"F_2^{nb} (F_4-lines)", Gq, 4, lq))
    return out


def check_spread(G: CayleyGroup, Q: int, lines: list[tuple[int, ...]]) -> None:
    assert len(lines) == Q + 1 and all(len(l) == Q and 0 in l for l in lines)
    sets = [set(l) for l in lines]
    for l in sets:  # subgroup
        for a in l:
            for b in l:
                assert G.mul[a][b] in l
    for i in range(Q + 1):
        for j in range(i):
            assert sets[i] & sets[j] == {0}
    V = set().union(*sets)
    assert len(V) == Q * Q
    for a in V:
        for b in V:
            assert G.mul[a][b] in V
    assert G.N % (Q * Q) == 0


# ---------------------------------------------------------------------------
# Exact counting with pairwise constraints g_l^{-1} g_j notin D_{lj} (bitsets)
# ---------------------------------------------------------------------------

def left_mask_table(G: CayleyGroup, D: set[int]) -> list[int]:
    """masks[g] = bitset of g*D."""
    out = []
    for g in range(G.N):
        row = G.mul[g]
        m = 0
        for d in D:
            m |= 1 << row[d]
        out.append(m)
    return out


def count_constrained(G: CayleyGroup, roots: list[int], D: dict[tuple[int, int], set[int]]) -> int:
    """
    Number of (g_1..g_K) with g_j in roots[j] (bitset) and g_j notin g_l * D[(l, j)] for l < j.
    """
    K = len(roots)
    tables = {key: left_mask_table(G, val) for key, val in D.items()}

    def rec(j: int, allowed: list[int]) -> int:
        if j == K - 1:
            return bin(allowed[j]).count("1")
        total = 0
        m = allowed[j]
        while m:
            low = m & -m
            g = low.bit_length() - 1
            m ^= low
            nxt = allowed[:]
            for t in range(j + 1, K):
                tab = tables.get((j, t))
                if tab is not None:
                    nxt[t] &= ~tab[g]
            total += rec(j + 1, nxt)
        return total

    return rec(0, list(roots))


def system_constraints(G: CayleyGroup, comps: list[tuple[int, ...]], noneq: list[tuple[int, int, int, int, int]]):
    """
    comps[j] = positions alpha (alpha[0] = 0 = identity); noneq entries (j, a, l, b, lam) with l < j mean
    P_{j,a} != P_{l,b} * lam. Returns D with D[(l, j)] = A_l A_j^{-1} u {alpha_b lam alpha_a^{-1}}.
    """
    K = len(comps)
    D: dict[tuple[int, int], set[int]] = {}
    for j in range(K):
        for l in range(j):
            D[(l, j)] = {G.mul[x][G.inv[y]] for x in comps[l] for y in comps[j]}
    for (j, a, l, b, lam) in noneq:
        assert l < j
        al, bl = comps[j][a], comps[l][b]
        D[(l, j)].add(G.mul[G.mul[bl][lam]][G.inv[al]])
    return D


# ---------------------------------------------------------------------------
# Theorem 5 bound on one instance
# ---------------------------------------------------------------------------

def theorem5_instance(G: CayleyGroup, comps: list[tuple[int, ...]], F: set[int],
                      noneq: list[tuple[int, int, int, int, int]],
                      excl: list[tuple[int, int, set[int]]]) -> dict | None:
    """
    comps ordered: sizes non-increasing, singletons last. excl entries (j, a, E) mean P_{j,a} notin E
    (E subset of G minus F). Returns None if a hypothesis of Theorem 5(1) fails; otherwise checks the count
    against both closed-form versions of the bound and returns the data.
    """
    N = G.N
    sizes = [len(c) for c in comps]
    assert sizes == sorted(sizes, reverse=True)
    k = sum(1 for s in sizes if s >= 2)
    Kp = len(comps)
    Np = N - len(F)
    if sum(sizes) > Np:
        return None
    # valid roots and marginals
    M, u, valid = [], [], []
    for c in comps:
        vr = [g for g in range(N) if all(G.mul[g][a] not in F for a in c)]
        if not vr:
            return None
        M.append(len(vr))
        valid.append(vr)
        cnt = [0] * N
        for g in vr:
            for a in c:
                cnt[G.mul[g][a]] += 1
        u.append([Fraction(x, len(vr)) for x in cnt])
    uh = [max(u[j]) for j in range(Kp)]
    s_F = sum(sizes[j] * sizes[j] * uh[j] for j in range(k))
    m_F = sum((sizes[j] - 1) * uh[j] for j in range(k))
    if s_F > Fraction(1, 8):
        return None
    sig = 0
    for i in range(k):
        if sig * uh[i] > Fraction(1, 16):
            return None
        sig += sizes[i]
    for i in range(k, Kp):
        if 4 * sig > Np:
            return None
        sig += 1
    # v_j and d_j
    v = [0] * Kp
    for (j, a, l, b, lam) in noneq:
        v[j] += 1
    for (j, a, E) in excl:
        assert not (E & F)
        v[j] += len(E)
    d = [Fraction(v[j], M[j]) for j in range(Kp)]
    if any(dj > Fraction(1, 2) for dj in d):
        return None
    H_k = sum(uh[:k], Fraction(0))
    penalty = sum(d[j] * (Fraction(22, 10) + Fraction(264, 100) * sizes[j] * H_k) for j in range(k)) \
        + sum(Fraction(22, 10) * d[j] for j in range(k, Kp))
    # gamma_F over valid translates (with multiplicity)
    gamma = Fraction(0)
    for i in range(k):
        for j in range(i):
            si = [frozenset(G.mul[g][a] for a in comps[i]) for g in valid[i]]
            sj = [frozenset(G.mul[g][a] for a in comps[j]) for g in valid[j]]
            ov = sum(max(0, len(x & y) - 1) for x in si for y in sj)
            gamma += Fraction(ov, M[i] * M[j])
    # exact count
    Fmask_ok = []
    for j in range(Kp):
        m = 0
        bad = set()
        for (jj, a, E) in excl:
            if jj == j:
                bad |= {G.mul[e][G.inv[comps[j][a]]] for e in E}
        for g in valid[j]:
            if g not in bad:
                m |= 1 << g
        Fmask_ok.append(m)
    D = system_constraints(G, comps, noneq)
    count = count_constrained(G, Fmask_ok, D)
    prodM = math.prod(M[:k])
    sing = 1
    sigma = sum(sizes[:k])
    for i in range(k, Kp):
        sing *= Np - sigma
        sigma += 1
    assert prodM * sing > 0
    ratio = Fraction(count, prodM * sing)
    # Theorem 3(3), first form
    theta = Fraction(16, 15)
    barq = Fraction(0)
    barqs = [Fraction(0)]
    acc = Fraction(0)
    for i in range(1, k):
        acc += uh[i - 1]
        barqs.append(theta * acc)
    barq = barqs[-1] if k else Fraction(0)
    ip = {}
    for i in range(k):
        for j in range(i):
            ip[(i, j)] = sum(u[i][x] * u[j][x] for x in range(N))
    g1 = sum(ip.values(), Fraction(0))
    g2 = sum((ip[(i, j)] * ip[(j, l)] for i in range(k) for j in range(i) for l in range(j)), Fraction(0))
    g3 = Fraction(0)
    U = [Fraction(0)] * N
    for i in range(k):
        if i:
            g3 += sum(u[i][x] * U[x] * U[x] for x in range(N))
        for x in range(N):
            U[x] += u[i][x]
    base = gamma / 3 - 4 * s_F * m_F - penalty
    exp1 = base - g1 - theta * theta * g2 - theta * theta / (2 * (1 - barq)) * g3
    assert_frac_ge_exp(ratio, exp1, f"Thm5 Gram {G.name}")
    # Theorem 3(3), second form (secant)
    loss = Fraction(0)
    sc = sizes[0] if k else 0
    for i in range(1, k):
        if barqs[i] > 0:
            lo, _ = neg_ln_one_minus_interval(barqs[i])
            loss += uh[i] * sc * (lo / barqs[i])
        sc += sizes[i]
    assert_frac_ge_exp(ratio, base - loss, f"Thm5 secant {G.name}")
    return {"count": count, "M": M, "d": d, "penalty": penalty, "k": k, "v": v,
            "exp_gram": exp1, "exp_secant": base - loss, "ratio": ratio}


def lcg(state: int) -> int:
    return (1103515245 * state + 12345) & 0x7FFFFFFF


def theorem5_suite() -> dict:
    groups = [
        make_cyclic_group(128),
        make_cyclic_group(131),
        make_elem_abelian_2(7),
        make_dihedral_group(64),
        make_symmetric_group(5),
        make_direct_product(make_alternating_group(5), make_cyclic_group(2)),
        make_cyclic_group(256),
        make_abelian_product((16, 16)),
    ]
    st = 987654321
    checked = 0
    maxd = Fraction(0)
    for G in groups:
        N = G.N
        fams = [set(), set(range(N // 8)), set(range(N // 4)), {x for x in range(0, N, 3) if x}]
        for F in fams:
            if 0 in F:
                F = set(F)  # forbidden sets may contain the identity; roots are re-checked anyway
            free = [x for x in range(N) if x not in F]
            shapes = [[(0, 1), (0,), (0,)], [(0, 3), (0,), (0,)]]
            if N >= 256 and len(F) <= N // 8:
                shapes.append([(0, 1), (0, 2), (0,)])
            for sh in shapes:
                for vlevel in (0, 1, 2, 3):
                    noneq, excl = [], []
                    Kp = len(sh)
                    nn = [0, 3, N // 8, N // 4][vlevel]
                    for _ in range(nn):
                        st = lcg(st)
                        j = 1 + st % (Kp - 1)
                        st = lcg(st)
                        l = st % j
                        st = lcg(st)
                        a = st % len(sh[j])
                        st = lcg(st)
                        b = st % len(sh[l])
                        st = lcg(st)
                        noneq.append((j, a, l, b, st % N))
                    if vlevel == 2:
                        st = lcg(st)
                        E = {free[(st + 7 * t) % len(free)] for t in range(N // 16)}
                        excl.append((Kp - 1, 0, E))
                    if vlevel == 3:
                        # fill the last singleton up to d = 1/2 exactly (its M is N - |F|)
                        v_last = sum(1 for t in noneq if t[0] == Kp - 1)
                        size = len(free) // 2 - v_last
                        st = lcg(st)
                        E = {free[(st + t) % len(free)] for t in range(max(size, 0))}
                        excl.append((Kp - 1, 0, E))
                    r = theorem5_instance(G, sh, F, noneq, excl)
                    if r is not None:
                        checked += 1
                        maxd = max(maxd, max(r["d"]))
    assert checked >= 100, checked
    assert maxd == Fraction(1, 2)
    return {"thm5": checked, "maxd": maxd}


def special_case_suite() -> int:
    """Theorem 5(2), last sentence: r = 1, F = E = empty, xi^2 p <= N/8, v <= N/2."""
    done = 0
    st = 4242
    for G in (make_cyclic_group(128), make_elem_abelian_2(7), make_dihedral_group(64), make_cyclic_group(160)):
        N = G.N
        shapes = [[(0, 1), (0, 5)], [(0, 1), (0,), (0,)]]
        if N >= 160:
            shapes.append([(0, 1), (0, 3), (0,)])
        for sh in shapes:
            xi = max(len(c) for c in sh)
            p = sum(len(c) for c in sh)
            e = p - len(sh)
            assert xi * xi * p * 8 <= N
            for v in (0, 4, N // 8, N // 4, N // 2):
                noneq = []
                for _ in range(v):
                    st = lcg(st)
                    j = 1 + st % (len(sh) - 1)
                    st = lcg(st)
                    l = st % j
                    st = lcg(st)
                    a = st % len(sh[j])
                    st = lcg(st)
                    b = st % len(sh[l])
                    st = lcg(st)
                    noneq.append((j, a, l, b, st % N))
                roots = [(1 << N) - 1] * len(sh)
                cnt = count_constrained(G, roots, system_constraints(G, sh, noneq))
                assert_frac_ge_exp(Fraction(cnt * N ** e, ff_int(N, p)), Fraction(-24 * v, 10 * N), f"Cor special {G.name}")
                done += 1
    return done


# ---------------------------------------------------------------------------
# Corollary 2.4: case analysis on a grid
# ---------------------------------------------------------------------------

def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def cor24_point(ell: int, N: int, s: int, xi: int, const_num: int) -> bool:
    """
    Hypotheses: G of order N has E = (Z/ell)^s with ell^s >= sqrt N; N >= (64 ell)^4; 64 ell <= xi <= N.
    Returns True if p0 <= const * max(N/xi^2, sqrt N), where const = const_num and p0 is the value used
    in the proof of Theorem 2(1) for the Q of the proof of Corollary 2.4.
    """
    assert ell ** (2 * s) >= N and N >= (64 * ell) ** 4 and 64 * ell <= xi <= N
    # Q = largest power ell^a with ell^a <= xi and ell^(4a) <= N
    a = 0
    while ell ** (a + 1) <= xi and ell ** (4 * (a + 1)) <= N:
        a += 1
    Q = ell ** a
    # Q > min(xi, N^(1/4)) / ell, Q >= 64, 2a <= s, Q <= sqrt(N)/9
    assert Q * ell > xi or (Q * ell) ** 4 > N
    assert Q >= 64 and 2 * a <= s and 81 * Q * Q <= N
    # p0 = Q * ceil(max(20N/Q^2, 4 sqrt N) / Q)
    t1 = ceil_div(20 * N, Q ** 3)
    t2 = math.isqrt(16 * N)  # ceil(4 sqrt(N) / Q): least t with (tQ)^2 >= 16N
    t2 = ceil_div(t2, Q)
    while (t2 * Q) ** 2 < 16 * N:
        t2 += 1
    while t2 > 0 and ((t2 - 1) * Q) ** 2 >= 16 * N:
        t2 -= 1
    p0 = Q * max(t1, t2)
    # Lemma 2.2(3) range: max(20N/Q^2, 4 sqrt N) <= p0 <= N/(2Q)
    assert 2 * Q * p0 <= N
    # p0 <= const * max(N/xi^2, sqrt N): true if either comparison holds
    return p0 * xi * xi <= const_num * N or p0 * p0 <= const_num * const_num * N


def cor24_grid() -> int:
    pts = 0
    for ell in (2, 3, 5, 7, 11, 13):
        n0 = 1
        while ell ** n0 < (64 * ell) ** 4:
            n0 += 1
        for n in range(n0, n0 + 7):
            N_list = []
            # N = ell^n with s = ceil(n/2) .. n; and N = ell^s * c with c <= ell^s
            for s in sorted({(n + 1) // 2, n // 2 + 1, n}):
                if ell ** (2 * s) >= ell ** n:
                    N_list.append((ell ** n, s))
            for c in (2, 6, 35):
                s = (n + 1) // 2 + 1
                if c <= ell ** s and ell ** s * c >= (64 * ell) ** 4:
                    N_list.append((ell ** s * c, s))
            for (N, s) in N_list:
                r4 = math.isqrt(math.isqrt(N))
                xis = {64 * ell, 64 * ell + 1, 64 * ell * ell - 1, r4 - 1, r4, r4 + 1, math.isqrt(N), N}
                for a in range(1, 40):
                    if ell ** a > N:
                        break
                    xis |= {ell ** a - 1, ell ** a, ell ** a + 1}
                for xi in sorted(x for x in xis if 64 * ell <= x <= N):
                    assert cor24_point(ell, N, s, xi, 20 * ell * ell + 1), (ell, N, s, xi)
                    pts += 1
    assert pts >= 400, pts
    return pts


# ---------------------------------------------------------------------------
# Suites
# ---------------------------------------------------------------------------

VIOLATIONS = [  # (label, N, Q, least violating k as stated in the paper)
    ("(Z/4Z)^6", 4 ** 6, 8, 33),
    ("(Z/4Z)^8", 4 ** 8, 16, 63),
    ("(Z/9Z)^4", 9 ** 4, 9, 37),
    ("(Z/9Z)^6", 9 ** 6, 27, 105),
    ("(Z/25Z)^4", 25 ** 4, 25, 97),
]


def violation_data(N: int, Q: int, K: int) -> list[bool]:
    """flags[k] = (Z_k < (N)_{kQ} / N^{kQ}) for 1 <= k <= K, decided in integers."""
    h = N // (Q * Q)
    c = line_series(N, Q, K)
    flags = [False] * (K + 1)
    for k in range(1, K + 1):
        assert c[k] > 0
        lhs = math.factorial(k) * c[k] * N ** (k * Q)
        rhs = ff_int(N, k * Q) * (h * (Q + 1) * Q) ** k
        flags[k] = lhs < rhs
    return flags


def proposition25_suite() -> dict:
    # closed form against enumeration over all direction tuples
    enum_checks = 0
    for name, G, Q, lines in spreads_for_check():
        check_spread(G, Q, lines)
        N = G.N
        kmax = 4 if N <= 18 else (3 if N <= 32 else 2)
        if N == 81:
            kmax = 3
        series = line_series(N, Q, kmax)
        for k in range(1, kmax + 1):
            total = 0
            for dirs in itertools.product(range(Q + 1), repeat=k):
                comps = [lines[t] for t in dirs]
                roots = [(1 << N) - 1] * k
                total += count_constrained(G, roots, system_constraints(G, comps, []))
            assert Fraction(total, (Q + 1) ** k * N ** k) == z_closed(N, Q, k, series), (name, k)
            enum_checks += 1
    assert z_closed(16, 2, 2) == Fraction(19, 24)
    assert z_closed(64, 8, 1) == 1
    # violations
    kmin = {}
    for label, N, Q, k_paper in VIOLATIONS:
        flags = violation_data(N, Q, k_paper + 8)
        km = min(k for k in range(1, k_paper + 9) if flags[k])
        assert km == k_paper, (label, km)
        assert all(flags[k] for k in range(km, k_paper + 9)), label
        kmin[label] = km
    return {"enum": enum_checks, "kmin": kmin}


def main() -> None:
    ap = argparse.ArgumentParser(description="Method A checks for the statements added in version 2")
    ap.add_argument("--mutate", action="store_true", help="run a mutated statement that must be refuted")
    args = ap.parse_args()
    if args.mutate:
        # Mutation: drop the correction "- Q" for empty cosets in Proposition 2.5; enumeration on (Z/4)^2 refutes it.
        name, G, Q, lines = spreads_for_check()[0]
        N, k = G.N, 2
        h = N // (Q * Q)
        base = [1] + [(Q + 1) * math.comb(Q, m) for m in range(1, Q + 1)]
        base[0] = Q + 1
        acc = [1]
        for _ in range(h):
            acc = _mul_trunc(acc + [0] * (k + 1 - len(acc)), base + [0] * (k + 1 - len(base)), k)
        wrong = Fraction(math.factorial(k) * acc[k], (h * (Q + 1) * Q) ** k)
        total = sum(count_constrained(G, [(1 << N) - 1] * k, system_constraints(G, [lines[a], lines[b]], []))
                    for a in range(Q + 1) for b in range(Q + 1))
        assert Fraction(total, (Q + 1) ** k * N ** k) == wrong, "mutated closed form refuted by enumeration"
        return
    p25 = proposition25_suite()
    g = cor24_grid()
    t5 = theorem5_suite()
    sc = special_case_suite()
    km = " ".join(f"{lab}:{p25['kmin'][lab]}" for lab, *_ in VIOLATIONS)
    print(f"V2 kmin {km}")
    print(f"MICRO_TEST_V2_OK: prop25_enum={p25['enum']} violations={len(VIOLATIONS)} cor24_grid={g} "
          f"thm5_instances={t5['thm5']} special_case={sc}")


if __name__ == "__main__":
    main()
