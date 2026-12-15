#!/usr/bin/env python3
"""Exact integer/rational verifier for Universal Tensor Squares for
Projective Weyl Groups (B_n, PB_n, B_n^+, PB_n^+, D_n, PD_n)
and Projective Wreath Products ((C_r wr S_n)/Z).

All mathematical computations use exact arbitrary-precision integers (int)
and exact rationals (fractions.Fraction). Zero floating-point operations
appear in any mathematical check.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import math
import time
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product


# ---------------------------------------------------------------------------
# 1. Core exact symmetric-group combinatorics & Murnaghan-Nakayama
# ---------------------------------------------------------------------------

def partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def conj_part(p):
    if not p:
        return ()
    return tuple(sum(1 for x in p if x >= i) for i in range(1, p[0] + 1))


def rim_hooks(shape, k):
    if not shape:
        return
    m = len(shape)
    betas = [shape[i] + (m - 1 - i) for i in range(m)]
    bset = set(betas)
    for idx, b in enumerate(betas):
        nb = b - k
        if nb >= 0 and nb not in bset:
            leg = sum(1 for x in betas if nb < x < b)
            new_betas = sorted([nb if j == idx else betas[j] for j in range(m)], reverse=True)
            new_shape = tuple(x for x in (new_betas[j] - (m - 1 - j) for j in range(m)) if x > 0)
            yield new_shape, leg


@lru_cache(maxsize=None)
def chi_sn(lam, mu):
    if not lam and not mu:
        return 1
    if not lam or not mu:
        return 0
    k, rest = mu[0], mu[1:]
    tot = 0
    for ns, leg in rim_hooks(lam, k):
        v = chi_sn(ns, rest)
        if v:
            tot += (-v if (leg & 1) else v)
    return tot


def z_part(mu):
    res = 1
    for k, m in Counter(mu).items():
        res *= (k ** m) * math.factorial(m)
    return res


@lru_cache(maxsize=None)
def sn_table(n):
    parts = list(partitions(n))
    fact = math.factorial(n)
    csizes = []
    for mu in parts:
        z = z_part(mu)
        assert fact % z == 0
        csizes.append(fact // z)
    assert sum(csizes) == fact
    tbl = [[chi_sn(lam, mu) for mu in parts] for lam in parts]
    return parts, csizes, fact, tbl


def verify_sn_table_orthogonality(n):
    parts, csizes, fact, tbl = sn_table(n)
    k = len(parts)
    for i in range(k):
        ri = tbl[i]
        for j in range(i, k):
            rj = tbl[j]
            ip = sum(csizes[c] * ri[c] * rj[c] for c in range(k))
            assert ip == (fact if i == j else 0), f"S_{n} orth fail {i},{j}"


# ---------------------------------------------------------------------------
# 2. Explicit Symmetric LR Splitting Lemma verifier (all partitions of 2j <= 20)
# ---------------------------------------------------------------------------

def construct_symmetric_lr_tableau(delta):
    """Given delta |- 2j, construct lambda |- j and an explicit LR tableau T
    of shape delta / lambda and content lambda (proving c^delta_{lambda,lambda} >= 1)."""
    assert sum(delta) % 2 == 0
    vals = []
    for x in delta:
        if not vals or vals[-1][0] != x:
            vals.append([x, 1])
        else:
            vals[-1][1] += 1
    lam = []
    tags = []  # 0=even, 1=high_odd, -1=low_odd
    odd_toggle = 0
    for x, m in vals:
        if x % 2 == 0:
            lam.extend([x // 2] * m)
            tags.extend([0] * m)
        else:
            a, q = x // 2, m // 2
            if m % 2 == 0:
                lam.extend([a + 1] * q + [a] * q)
                tags.extend([1] * q + [-1] * q)
            else:
                if odd_toggle == 0:
                    lam.extend([a + 1] * (q + 1) + [a] * q)
                    tags.extend([1] * (q + 1) + [-1] * q)
                else:
                    lam.extend([a + 1] * q + [a] * (q + 1))
                    tags.extend([1] * q + [-1] * (q + 1))
                odd_toggle ^= 1
    assert odd_toggle == 0
    high_rows = [r for r, t in enumerate(tags) if t == 1]
    low_rows = [r for r, t in enumerate(tags) if t == -1]
    assert len(high_rows) == len(low_rows)
    assert all(hr < lr for hr, lr in zip(high_rows, low_rows))
    low_to_high = dict(zip(low_rows, high_rows))
    grid = {}
    for r in range(len(delta)):
        for c in range(lam[r], delta[r]):
            grid[(r, c)] = low_to_high[r] if (tags[r] == -1 and c == lam[r]) else r
    return lam, grid


def assert_valid_lr_tableau(delta, lam, grid):
    # Partition validity
    assert sum(lam) * 2 == sum(delta), "LR size mismatch"
    assert all(lam[i] >= lam[i + 1] for i in range(len(lam) - 1)), "LR partition invalid"
    assert all(0 <= lam[r] <= delta[r] for r in range(len(delta))), "LR containment invalid"
    # Check exact cell domain
    expected_cells = {(r, c) for r in range(len(delta)) for c in range(lam[r], delta[r])}
    assert set(grid.keys()) == expected_cells, "LR shape mismatch"
    # Weakly increasing along rows
    for r in range(len(delta)):
        for c in range(lam[r], delta[r] - 1):
            assert grid[(r, c)] <= grid[(r, c + 1)], "LR row not weakly increasing"
    # Strictly increasing down columns
    for (r, c), v in grid.items():
        if (r - 1, c) in grid:
            assert grid[(r - 1, c)] < v, "LR col not strictly increasing"
    # Yamanouchi condition in reverse row reading order + exact content == lam
    counts = [0] * len(delta)
    for r in range(len(delta)):
        for c in range(delta[r] - 1, lam[r] - 1, -1):
            v = grid[(r, c)]
            assert 0 <= v < len(delta), "LR letter out of range"
            counts[v] += 1
            if v > 0:
                assert counts[v] <= counts[v - 1], "LR Yamanouchi violation"
    assert counts == lam, "LR content mismatch"


def verify_symmetric_lr_lemma(max_2j=20):
    total = 0
    for two_j in range(0, max_2j + 1, 2):
        for d in partitions(two_j):
            lam, grid = construct_symmetric_lr_tableau(d)
            assert_valid_lr_tableau(d, lam, grid)
            total += 1
    return total


# ---------------------------------------------------------------------------
# 3. Full exact character tables: B_n, D_n, and C_3 wr S_n
# ---------------------------------------------------------------------------

def bipartitions(n):
    res = []
    for a in range(n + 1):
        for p1 in partitions(a):
            for p2 in partitions(n - a):
                res.append((p1, p2))
    return res


def z_bn(rho_p, rho_m):
    res = 1
    for k, m in Counter(rho_p).items():
        res *= ((2 * k) ** m) * math.factorial(m)
    for k, m in Counter(rho_m).items():
        res *= ((2 * k) ** m) * math.factorial(m)
    return res


def submultisets(counts):
    items = list(counts.items())
    for choices in product(*[range(m + 1) for _, m in items]):
        sub_list, comp_list = [], []
        bprod, ssum, clen = 1, 0, 0
        for (k, m), c in zip(items, choices):
            bprod *= math.comb(m, c)
            if c:
                sub_list.extend([k] * c)
                ssum += k * c
            if m - c:
                comp_list.extend([k] * (m - c))
                clen += (m - c)
        yield sub_list, comp_list, bprod, ssum, clen


def bn_char_table(n, check_full_orth=True):
    bps = bipartitions(n)
    order = (2 ** n) * math.factorial(n)
    id_idx = bps.index(((1,) * n, ()))
    class_sizes = []
    for rp, rm in bps:
        z = z_bn(rp, rm)
        assert order % z == 0
        class_sizes.append(order // z)
    assert sum(class_sizes) == order

    class_splits = []
    for rp, rm in bps:
        sp_p = list(submultisets(Counter(rp)))
        sp_m = list(submultisets(Counter(rm)))
        by_a = {}
        for sub_p, comp_p, bp_p, sum_p, _ in sp_p:
            for sub_m, comp_m, bp_m, sum_m, len_cm in sp_m:
                a = sum_p + sum_m
                s_part = tuple(sorted(sub_p + sub_m, reverse=True))
                t_part = tuple(sorted(comp_p + comp_m, reverse=True))
                coef = bp_p * bp_m * (-1 if (len_cm & 1) else 1)
                d = by_a.setdefault(a, {})
                d[(s_part, t_part)] = d.get((s_part, t_part), 0) + coef
        class_splits.append(by_a)

    table = []
    for alpha, beta in bps:
        a = sum(alpha)
        row = []
        for c_idx in range(len(bps)):
            tot = 0
            for (sp, tp), coef in class_splits[c_idx].get(a, {}).items():
                val = chi_sn(alpha, sp) * chi_sn(beta, tp)
                if val:
                    tot += coef * val
            row.append(tot)
        table.append(row)

    nc = len(bps)
    assert sum(table[i][id_idx] ** 2 for i in range(nc)) == order
    if check_full_orth:
        for i in range(nc):
            ri = table[i]
            for j in range(i, nc):
                rj = table[j]
                ip = sum(class_sizes[c] * ri[c] * rj[c] for c in range(nc))
                assert ip == (order if i == j else 0), f"B_{n} orth fail {i},{j}"
    return bps, class_sizes, order, table, id_idx


def dn_char_table(n, bps, bn_csizes, bn_order, bn_table, check_full_orth=True):
    assert bn_order % 2 == 0
    dn_order = bn_order // 2
    dn_classes = []  # (rp, rm, tag, size, bn_cidx)
    for c_idx, (rp, rm) in enumerate(bps):
        if len(rm) % 2 != 0:
            continue
        if len(rm) == 0 and all(x % 2 == 0 for x in rp):
            assert bn_csizes[c_idx] % 2 == 0
            sz = bn_csizes[c_idx] // 2
            dn_classes.append((rp, rm, +1, sz, c_idx))
            dn_classes.append((rp, rm, -1, sz, c_idx))
        else:
            dn_classes.append((rp, rm, 0, bn_csizes[c_idx], c_idx))
    assert sum(c[3] for c in dn_classes) == dn_order

    dn_irreps = []  # (label, is_ct, row)
    seen = set()
    for i, (a, b) in enumerate(bps):
        if a != b:
            key = (a, b) if a < b else (b, a)
            if key in seen:
                continue
            seen.add(key)
            is_ct = True if (n % 2 == 1) else (sum(b) % 2 == 0)
            row = [bn_table[i][c[4]] for c in dn_classes]
            dn_irreps.append(((a, b), is_ct, row))
        else:
            is_ct = (sum(a) % 2 == 0)
            row_p, row_m = [], []
            for rp, rm, tag, sz, c_idx in dn_classes:
                base = bn_table[i][c_idx]
                if tag == 0:
                    assert base % 2 == 0
                    row_p.append(base // 2)
                    row_m.append(base // 2)
                else:
                    assert all(x % 2 == 0 for x in rp)
                    mu = tuple(x // 2 for x in rp)
                    diff = (2 ** len(mu)) * chi_sn(a, mu)
                    assert (base + tag * diff) % 2 == 0 and (base - tag * diff) % 2 == 0
                    row_p.append((base + tag * diff) // 2)
                    row_m.append((base - tag * diff) // 2)
            dn_irreps.append(((a, a, '+'), is_ct, row_p))
            dn_irreps.append(((a, a, '-'), is_ct, row_m))

    nd = len(dn_irreps)
    assert nd == len(dn_classes)
    id_c = next(idx for idx, (rp, rm, tag, sz, _) in enumerate(dn_classes) if rp == (1,) * n and rm == ())
    assert sum(r[2][id_c] ** 2 for r in dn_irreps) == dn_order, f"D_{n} deg-sq fail"
    if check_full_orth:
        for i in range(nd):
            ri = dn_irreps[i][2]
            for j in range(i, nd):
                rj = dn_irreps[j][2]
                ip = sum(dn_classes[c][3] * ri[c] * rj[c] for c in range(nd))
                assert ip == (dn_order if i == j else 0), f"D_{n} orth fail {i},{j}"
    return dn_classes, dn_irreps, dn_order


def check_c3_full_table(n):
    """Exact Z[zeta_3] character table of C_3 wr S_n with full Hermitian orthogonality."""
    def z3_add(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def z3_mul(x, y):
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])

    def z3_conj(x):
        return (x[0] - x[1], -x[1])

    def z3_scale(c, x):
        return (c * x[0], c * x[1])

    W_POW = [(1, 0), (0, 1), (-1, -1)]
    triples = [
        (p0, p1, p2)
        for s0 in range(n + 1)
        for s1 in range(n - s0 + 1)
        for p0 in partitions(s0)
        for p1 in partitions(s1)
        for p2 in partitions(n - s0 - s1)
    ]
    order = (3 ** n) * math.factorial(n)
    csizes = []
    for p0, p1, p2 in triples:
        z = 1
        for p in (p0, p1, p2):
            for k, m in Counter(p).items():
                z *= ((3 * k) ** m) * math.factorial(m)
        assert order % z == 0
        csizes.append(order // z)
    assert sum(csizes) == order

    def split3(counts):
        items = list(counts.items())
        per_item = []
        for k, m in items:
            opts = []
            for c0 in range(m + 1):
                for c1 in range(m - c0 + 1):
                    c2 = m - c0 - c1
                    num = math.factorial(m)
                    den = math.factorial(c0) * math.factorial(c1) * math.factorial(c2)
                    assert num % den == 0
                    mult = num // den
                    opts.append((k, c0, c1, c2, mult))
            per_item.append(opts)
        for combo in product(*per_item):
            l0, l1, l2, mult = [], [], [], 1
            for k, c0, c1, c2, mt in combo:
                mult *= mt
                l0.extend([k] * c0)
                l1.extend([k] * c1)
                l2.extend([k] * c2)
            yield l0, l1, l2, mult

    class_splits = []
    for p0, p1, p2 in triples:
        s0_l = list(split3(Counter(p0)))
        s1_l = list(split3(Counter(p1)))
        s2_l = list(split3(Counter(p2)))
        by_sz = {}
        for a0, b0, c0, m0 in s0_l:
            for a1, b1, c1, m1 in s1_l:
                for a2, b2, c2, m2 in s2_l:
                    exp = (len(b1) + 2 * len(c1) + 2 * len(b2) + 4 * len(c2)) % 3
                    coef = z3_scale(m0 * m1 * m2, W_POW[exp])
                    t0 = tuple(sorted(a0 + a1 + a2, reverse=True))
                    t1 = tuple(sorted(b0 + b1 + b2, reverse=True))
                    t2 = tuple(sorted(c0 + c1 + c2, reverse=True))
                    key = (sum(t0), sum(t1), sum(t2))
                    d = by_sz.setdefault(key, {})
                    tk = (t0, t1, t2)
                    d[tk] = z3_add(d.get(tk, (0, 0)), coef)
        class_splits.append(by_sz)

    table = []
    for a0, a1, a2 in triples:
        key = (sum(a0), sum(a1), sum(a2))
        row = []
        for c_idx in range(len(triples)):
            tot = (0, 0)
            for (t0, t1, t2), coef in class_splits[c_idx].get(key, {}).items():
                v = chi_sn(a0, t0) * chi_sn(a1, t1) * chi_sn(a2, t2)
                if v:
                    tot = z3_add(tot, z3_scale(v, coef))
            row.append(tot)
        table.append(row)

    nc = len(triples)
    for i in range(nc):
        for j in range(i, nc):
            ip = (0, 0)
            for c in range(nc):
                ip = z3_add(ip, z3_scale(csizes[c], z3_mul(table[i][c], z3_conj(table[j][c]))))
            assert ip == ((order, 0) if i == j else (0, 0)), f"C_3 wr S_{n} orth fail {i},{j}"

    ct_idx = [i for i, (a0, a1, a2) in enumerate(triples) if (sum(a1) + 2 * sum(a2)) % 3 == 0]
    w_ct, w_all = [], []
    for i in range(nc):
        sq = [z3_mul(x, x) for x in table[i]]
        ok = True
        for j in ct_idx:
            ip = (0, 0)
            for c in range(nc):
                ip = z3_add(ip, z3_scale(csizes[c], z3_mul(sq[c], z3_conj(table[j][c]))))
            assert ip[1] == 0 and ip[0] % order == 0 and ip[0] >= 0
            if ip[0] == 0:
                ok = False
                break
        if ok:
            w_all.append(triples[i])
            if i in ct_idx:
                w_ct.append(triples[i])
    return triples, csizes, order, table, w_ct, w_all


# ---------------------------------------------------------------------------
# 4. Exact Coupled Mackey Verifiers (B_n / D_n / PB_n^+ / C_3 wr S_n / C_4 wr S_16)
# ---------------------------------------------------------------------------

def coupled_mackey_bn_matrix(alpha, beta, j):
    """Return exact integer matrix M[g_idx][d_idx] = M_j(alpha, beta; gamma, delta)
    for gamma |- a+b-2j and delta |- 2j, asserting exact divisibility."""
    a, b = sum(alpha), sum(beta)
    n = a + b
    assert 0 <= j <= min(a, b)
    p_aj, cs_aj, f_aj, _ = sn_table(a - j)
    p_bj, cs_bj, f_bj, _ = sn_table(b - j)
    p_j, cs_j, f_j, _ = sn_table(j)
    p_g, _, _, t_g = sn_table(n - 2 * j)
    p_d, _, _, t_d = sn_table(2 * j)
    n0, n1, n3 = len(p_aj), len(p_j), len(p_bj)
    A = [[chi_sn(alpha, tuple(sorted(p_aj[c0] + p_j[c1], reverse=True))) for c1 in range(n1)] for c0 in range(n0)]
    B = [[chi_sn(beta, tuple(sorted(p_j[c1] + p_bj[c3], reverse=True))) for c1 in range(n1)] for c3 in range(n3)]
    mu_idx_g = {mu: i for i, mu in enumerate(p_g)}
    mu_idx_d = {mu: i for i, mu in enumerate(p_d)}
    by_mu_g = [[] for _ in range(len(p_g))]
    for c0 in range(n0):
        for c3 in range(n3):
            mu = tuple(sorted(p_aj[c0] + p_bj[c3], reverse=True))
            by_mu_g[mu_idx_g[mu]].append((c0, c3, cs_aj[c0] * cs_bj[c3]))
    by_nu_d = [[] for _ in range(len(p_d))]
    for c1 in range(n1):
        for c2 in range(n1):
            nu = tuple(sorted(p_j[c1] + p_j[c2], reverse=True))
            by_nu_d[mu_idx_d[nu]].append((c1, c2, cs_j[c1] * cs_j[c2]))
    ng, nd = len(p_g), len(p_d)
    F_mat = {}
    for nu_i in range(nd):
        for c1, c2, w12 in by_nu_d[nu_i]:
            av = [A[c0][c1] * A[c0][c2] for c0 in range(n0)]
            bv = [B[c3][c1] * B[c3][c2] for c3 in range(n3)]
            if not any(av) or not any(bv):
                continue
            for mu_i in range(ng):
                s = sum(w03 * av[c0] * bv[c3] for c0, c3, w03 in by_mu_g[mu_i])
                if s:
                    F_mat[(mu_i, nu_i)] = F_mat.get((mu_i, nu_i), 0) + w12 * s
    by_nu = {}
    for (mu_i, nu_i), val in F_mat.items():
        by_nu.setdefault(nu_i, []).append((mu_i, val))
    active_nus = list(by_nu.keys())
    denom = f_aj * f_bj * f_j * f_j
    M = []
    for g in range(ng):
        tg = t_g[g]
        h_vec = [(nu_i, sum(tg[mu_i] * val for mu_i, val in by_nu[nu_i])) for nu_i in active_nus]
        h_vec = [(nu_i, hv) for nu_i, hv in h_vec if hv]
        row = []
        for d in range(nd):
            td = t_d[d]
            val = sum(hv * td[nu_i] for nu_i, hv in h_vec)
            assert val % denom == 0 and val >= 0
            row.append(val // denom)
        M.append(row)
    return p_g, p_d, M


def check_coupled_mackey_bn(alpha, beta, max_j=None, pb_plus_sym=False):
    """Verify coupled Mackey positivity for chi^{(alpha, beta)}^2 up to max_j."""
    a, b = sum(alpha), sum(beta)
    if max_j is None:
        max_j = min(a, b)
    misses = []
    total_pairs = 0
    for j in range(max_j + 1):
        p_g, p_d, M = coupled_mackey_bn_matrix(alpha, beta, j)
        ng, nd = len(p_g), len(p_d)
        total_pairs += ng * nd
        if not pb_plus_sym:
            for g in range(ng):
                for d in range(nd):
                    if M[g][d] == 0:
                        misses.append((j, p_g[g], p_d[d]))
        else:
            idx_g = {p: i for i, p in enumerate(p_g)}
            idx_d = {p: i for i, p in enumerate(p_d)}
            for g in range(ng):
                gt = idx_g[conj_part(p_g[g])]
                for d in range(nd):
                    dt = idx_d[conj_part(p_d[d])]
                    # For split targets (g=g^t, d=d^t): M[g][d] must be > 0 (and M[g][d]+M[gt][dt] = 2*M[g][d])
                    if M[g][d] + M[gt][dt] == 0:
                        misses.append((j, p_g[g], p_d[d]))
    return misses, total_pairs


def check_c3_mackey_exact(alphas, return_mults=False):
    """Exact coupled Mackey verification for C_3 wr S_n / Z."""
    sz = [sum(a) for a in alphas]
    n = sum(sz)
    mats_by_c = {}
    for m00 in range(sz[0] + 1):
        for m01 in range(sz[0] - m00 + 1):
            m02 = sz[0] - m00 - m01
            for m10 in range(min(sz[1], sz[0] - m00) + 1):
                for m11 in range(min(sz[1] - m10, sz[1] - m01) + 1):
                    m12 = sz[1] - m10 - m11
                    if m12 > sz[2] - m02:
                        continue
                    m20 = sz[0] - m00 - m10
                    m21 = sz[1] - m01 - m11
                    m22 = sz[2] - m02 - m12
                    if m20 < 0 or m21 < 0 or m22 < 0 or m20 + m21 + m22 != sz[2]:
                        continue
                    c = (m00 + m12 + m21, m01 + m10 + m22, m02 + m20 + m11)
                    mats_by_c.setdefault(c, []).append(((m00, m01, m02), (m10, m11, m12), (m20, m21, m22)))
    all_c = [
        (c0, c1, n - c0 - c1)
        for c0 in range(n + 1)
        for c1 in range(n - c0 + 1)
        if (c1 + 2 * (n - c0 - c1)) % 3 == 0
    ]
    misses = []
    mults = {} if return_mults else None
    for c in all_c:
        mats = mats_by_c.get(c, [])
        p0, _, _, _ = sn_table(c[0])
        p1, _, _, _ = sn_table(c[1])
        p2, _, _, _ = sn_table(c[2])
        if not mats:
            misses.append((c, "NO_MATRIX"))
            if return_mults:
                for g0 in p0:
                    for g1 in p1:
                        for g2 in p2:
                            mults[(g0, g1, g2)] = 0
            continue
        W = {}
        for M in mats:
            tables = [[sn_table(M[i][j]) for j in range(3)] for i in range(3)]
            denom = 1
            for i in range(3):
                for j in range(3):
                    denom *= tables[i][j][2]
            ranges = [range(len(tables[i][j][0])) for i in range(3) for j in range(3)]
            for cf in product(*ranges):
                val = 1
                for i in range(3):
                    rmu = tuple(sorted(sum((tables[i][j][0][cf[i * 3 + j]] for j in range(3)), ()), reverse=True))
                    v = chi_sn(alphas[i], rmu)
                    if not v:
                        val = 0
                        break
                    val *= v
                if not val:
                    continue
                for j in range(3):
                    cmu = tuple(sorted(sum((tables[i][j][0][cf[i * 3 + j]] for i in range(3)), ()), reverse=True))
                    v = chi_sn(alphas[j], cmu)
                    if not v:
                        val = 0
                        break
                    val *= v
                if not val:
                    continue
                w = val
                for idx in range(9):
                    i, j = divmod(idx, 3)
                    w *= tables[i][j][1][cf[idx]]
                mu0 = tuple(sorted(tables[0][0][0][cf[0]] + tables[1][2][0][cf[5]] + tables[2][1][0][cf[7]], reverse=True))
                mu1 = tuple(sorted(tables[0][1][0][cf[1]] + tables[1][0][0][cf[3]] + tables[2][2][0][cf[8]], reverse=True))
                mu2 = tuple(sorted(tables[0][2][0][cf[2]] + tables[2][0][0][cf[6]] + tables[1][1][0][cf[4]], reverse=True))
                key = (mu0, mu1, mu2)
                W[key] = W.get(key, Fraction(0)) + Fraction(w, denom)
        for g0 in p0:
            for g1 in p1:
                for g2 in p2:
                    s = Fraction(0)
                    for (m0, m1, m2), w in W.items():
                        v = chi_sn(g0, m0) * chi_sn(g1, m1) * chi_sn(g2, m2)
                        if v:
                            s += w * v
                    assert s.denominator == 1 and s >= 0
                    if return_mults:
                        mults[(g0, g1, g2)] = s.numerator
                    if s == 0:
                        misses.append((c, (g0, g1, g2)))
    return (misses, mults) if return_mults else misses


def verify_c4_s16_all_sectors():
    """Exhaustively verify all 45 canonical central-trivial sectors of C_4 wr S_16 / Z
    with alpha = (2, 2) using exact integer arithmetic."""
    seen = set()
    canon = []
    orbits = {}
    all_ct_count = 0
    total_all_targets = 0
    for c0 in range(17):
        for c1 in range(17 - c0):
            for c2 in range(17 - c0 - c1):
                c3 = 16 - c0 - c1 - c2
                if (c1 + 2 * c2 + 3 * c3) % 4 != 0:
                    continue
                all_ct_count += 1
                c = (c0, c1, c2, c3)
                total_all_targets += (
                    len(sn_table(c0)[0]) * len(sn_table(c1)[0])
                    * len(sn_table(c2)[0]) * len(sn_table(c3)[0])
                )
                orb = []
                for s in range(4):
                    rot = c[s:] + c[:s]
                    orb.append(rot)
                    orb.append((rot[0], rot[3], rot[2], rot[1]))
                rep = max(orb)
                orbits.setdefault(rep, set()).add(c)
                if rep not in seen:
                    seen.add(rep)
                    canon.append(rep)
    canon.sort(reverse=True)
    assert all_ct_count == 245 and len(canon) == 45 and total_all_targets == 91017
    assert sum(len(v) for v in orbits.values()) == 245

    def find_mats(c):
        mats = []
        col_rem = [4, 4, 4, 4]
        ad_rem = list(c)
        grid = [[0] * 4 for _ in range(4)]

        def bt(i, j, row_rem):
            if i == 4:
                mats.append(tuple(tuple(r) for r in grid))
                return
            ad = (i + j) % 4
            if j == 3:
                v = row_rem
                if 0 <= v <= col_rem[j] and v <= ad_rem[ad]:
                    if i == 3 and v != col_rem[j]:
                        return
                    grid[i][j] = v
                    col_rem[j] -= v
                    ad_rem[ad] -= v
                    if i < 3 or (all(x == 0 for x in col_rem) and all(x == 0 for x in ad_rem)):
                        bt(i + 1, 0, 4)
                    col_rem[j] += v
                    ad_rem[ad] += v
                return
            lo = 0 if i < 3 else col_rem[j]
            hi = min(row_rem, col_rem[j], ad_rem[ad])
            if i == 3:
                hi = min(hi, col_rem[j])
            for v in range(lo, hi + 1):
                grid[i][j] = v
                col_rem[j] -= v
                ad_rem[ad] -= v
                bt(i, j + 1, row_rem - v)
                col_rem[j] += v
                ad_rem[ad] += v

        bt(0, 0, 4)
        return mats

    alpha = (2, 2)
    assert chi_sn(alpha, (4,)) == 0
    total_targets = 0
    for c in canon:
        mats = find_mats(c)
        assert len(mats) >= 1
        mats.sort(key=lambda M: (sum(x == 4 for r in M for x in r), sum(x == 3 for r in M for x in r)))
        p = [sn_table(ck)[0] for ck in c]
        total_targets += len(p[0]) * len(p[1]) * len(p[2]) * len(p[3])
        rem = None
        for M in mats:
            tables = [[sn_table(M[i][j]) for j in range(4)] for i in range(4)]
            denom = 1
            for i in range(4):
                for j in range(4):
                    denom *= tables[i][j][2]
            valid = [[[idx for idx, pt in enumerate(tables[i][j][0]) if all(x <= 3 for x in pt)] for j in range(4)] for i in range(4)]
            row_opts = []
            for i in range(4):
                opts = []
                for tup in product(*[valid[i][j] for j in range(4)]):
                    rmu = tuple(sorted(sum((tables[i][j][0][tup[j]] for j in range(4)), ()), reverse=True))
                    rv = chi_sn(alpha, rmu)
                    if rv:
                        w = rv
                        for j in range(4):
                            w *= tables[i][j][1][tup[j]]
                        opts.append((tup, w))
                row_opts.append(opts)
            W = {}
            for r0, w0 in row_opts[0]:
                for r1, w1 in row_opts[1]:
                    for r2, w2 in row_opts[2]:
                        for r3, w3 in row_opts[3]:
                            cv = 1
                            for j in range(4):
                                cmu = tuple(sorted(
                                    tables[0][j][0][r0[j]] + tables[1][j][0][r1[j]]
                                    + tables[2][j][0][r2[j]] + tables[3][j][0][r3[j]],
                                    reverse=True
                                ))
                                v = chi_sn(alpha, cmu)
                                if not v:
                                    cv = 0
                                    break
                                cv *= v
                            if not cv:
                                continue
                            w = w0 * w1 * w2 * w3 * cv
                            rows = (r0, r1, r2, r3)
                            mus = [[], [], [], []]
                            for i in range(4):
                                for j in range(4):
                                    mus[(i + j) % 4].extend(tables[i][j][0][rows[i][j]])
                            key = tuple(tuple(sorted(m, reverse=True)) for m in mus)
                            W[key] = W.get(key, 0) + w
            if rem is None:
                by123 = {}
                for (m0, m1, m2, m3), w in W.items():
                    by123.setdefault((m1, m2, m3), []).append((m0, w))
                new_rem = []
                for g0 in p[0]:
                    by23 = {}
                    for (m1, m2, m3), items in by123.items():
                        s = sum(chi_sn(g0, m0) * w for m0, w in items)
                        if s:
                            by23.setdefault((m2, m3), []).append((m1, s))
                    if not by23:
                        for g1 in p[1]:
                            for g2 in p[2]:
                                for g3 in p[3]:
                                    new_rem.append((g0, g1, g2, g3))
                        continue
                    for g1 in p[1]:
                        by3 = {}
                        for (m2, m3), items in by23.items():
                            s = sum(chi_sn(g1, m1) * w for m1, w in items)
                            if s:
                                by3.setdefault(m3, []).append((m2, s))
                        if not by3:
                            for g2 in p[2]:
                                for g3 in p[3]:
                                    new_rem.append((g0, g1, g2, g3))
                            continue
                        for g2 in p[2]:
                            m3_list = []
                            for m3, items in by3.items():
                                s = sum(chi_sn(g2, m2) * w for m2, w in items)
                                if s:
                                    m3_list.append((m3, s))
                            if not m3_list:
                                for g3 in p[3]:
                                    new_rem.append((g0, g1, g2, g3))
                                continue
                            for g3 in p[3]:
                                s = sum(chi_sn(g3, m3) * w for m3, w in m3_list)
                                assert s % denom == 0 and s >= 0
                                if s == 0:
                                    new_rem.append((g0, g1, g2, g3))
                rem = new_rem
            else:
                still = []
                for g0, g1, g2, g3 in rem:
                    s = sum(w * chi_sn(g0, m0) * chi_sn(g1, m1) * chi_sn(g2, m2) * chi_sn(g3, m3) for (m0, m1, m2, m3), w in W.items())
                    assert s % denom == 0 and s >= 0
                    if s == 0:
                        still.append((g0, g1, g2, g3))
                rem = still
            if not rem:
                break
        assert not rem, f"C_4 wr S_16 failed on sector {c}: {rem[:3]}"
    return len(canon), total_targets


# ---------------------------------------------------------------------------
# 5. Exact check of small A_m witnesses, m=3,5,6 transfer-matrix ingredients,
#    abstract counterexample, and B_6^+ split obstruction
# ---------------------------------------------------------------------------

def verify_small_am_witnesses():
    """Exact verification of non-self-conjugate A_m-universal witnesses mu_m != mu_m^t
    for all m in {2, 4, 5, ..., 15}: g(mu_m, mu_m, nu) + g(mu_m, mu_m, nu^t) > 0 for all nu |- m."""
    witnesses = [
        (2, (2,)),
        (4, (3, 1)),
        (5, (4, 1)),
        (6, (4, 2)),
        (7, (4, 2, 1)),
        (8, (4, 3, 1)),
        (9, (4, 3, 2)),
        (10, (5, 3, 1, 1)),
        (11, (5, 3, 2, 1)),
        (12, (8, 3, 1)),
        (13, (5, 4, 2, 1, 1)),
        (14, (5, 4, 3, 1, 1)),
        (15, (6, 4, 2, 2, 1)),
    ]
    assert [m for m, _ in witnesses] == [2, 4] + list(range(5, 16))
    for m, mu in witnesses:
        assert sum(mu) == m and mu != conj_part(mu)
        pm, csm, fm, tm = sn_table(m)
        idx = {p: i for i, p in enumerate(pm)}
        im = idx[mu]
        sq = [x * x for x in tm[im]]
        for g_idx, g in enumerate(pm):
            gt_idx = idx[conj_part(g)]
            ip1 = sum(csm[c] * sq[c] * tm[g_idx][c] for c in range(len(pm)))
            ip2 = sum(csm[c] * sq[c] * tm[gt_idx][c] for c in range(len(pm)))
            assert ip1 % fm == 0 and ip2 % fm == 0 and ip1 >= 0 and ip2 >= 0
            assert ip1 + ip2 > 0, f"A_{m} witness {mu} failed on {g}"


def verify_m3_m5_m6_ingredients():
    # m=3: chi^{(2,1)} on S_3
    p3, cs3, f3, t3 = sn_table(3)
    i21 = p3.index((2, 1))
    nz3 = {p3[c]: t3[i21][c] for c in range(len(p3)) if t3[i21][c] != 0}
    assert nz3 == {(1, 1, 1): 2, (3,): -1}, f"Unexpected S_3 (2,1): {nz3}"
    for g in range(len(p3)):
        ip = sum(cs3[c] * (t3[i21][c] ** 2) * t3[g][c] for c in range(len(p3)))
        assert ip % f3 == 0 and ip > 0

    # m=5: chi^{(3,1,1)} on S_5
    p5, cs5, f5, t5 = sn_table(5)
    i311 = p5.index((3, 1, 1))
    nz5 = {p5[c]: t5[i311][c] for c in range(len(p5)) if t5[i311][c] != 0}
    assert nz5 == {(1, 1, 1, 1, 1): 6, (2, 2, 1): -2, (5,): 1}, f"Unexpected S_5 (3,1,1): {nz5}"
    # Standalone 5-block: (chi^{(3,1,1)})^2 covers all of Irr(S_5)
    for g in range(len(p5)):
        ip = sum(cs5[c] * (t5[i311][c] ** 2) * t5[g][c] for c in range(len(p5)))
        assert ip % f5 == 0 and ip > 0
    # Standalone 4-block Res_{S_4}^{S_5}((3,1,1)) has universal square with multiplicity >= 2
    p4, cs4, f4, t4 = sn_table(4)
    res4_5 = [chi_sn((3, 1, 1), tuple(sorted(c + (1,), reverse=True))) for c in p4]
    for g in range(len(p4)):
        ip = sum(cs4[c] * (res4_5[c] ** 2) * t4[g][c] for c in range(len(p4)))
        assert ip % f4 == 0 and ip // f4 >= 2

    # m=6: chi^{(3,2,1)} on S_6
    p6, cs6, f6, t6 = sn_table(6)
    i321 = p6.index((3, 2, 1))
    nz6 = {p6[c]: t6[i321][c] for c in range(len(p6)) if t6[i321][c] != 0}
    assert nz6 == {(1, 1, 1, 1, 1, 1): 16, (3, 1, 1, 1): -2, (3, 3): -2, (5, 1): 1}, f"Unexpected S_6 (3,2,1): {nz6}"
    # Standalone 6-block: (chi^{(3,2,1)})^2 covers all of Irr(S_6)
    for g in range(len(p6)):
        ip = sum(cs6[c] * (t6[i321][c] ** 2) * t6[g][c] for c in range(len(p6)))
        assert ip % f6 == 0 and ip > 0
    # Standalone 5-block Res_{S_5}^{S_6}((3,2,1)) contains universal (3,1,1)
    res5_6 = [chi_sn((3, 2, 1), tuple(sorted(c + (1,), reverse=True))) for c in p5]
    ip_311 = sum(cs5[c] * res5_6[c] * t5[i311][c] for c in range(len(p5)))
    assert ip_311 == f5  # multiplicity 1
    # Standalone 4-block Res_{S_4}^{S_6}((3,2,1)) has universal square
    res4_6 = [chi_sn((3, 2, 1), tuple(sorted(c + (1, 1), reverse=True))) for c in p4]
    for g in range(len(p4)):
        ip = sum(cs4[c] * (res4_6[c] ** 2) * t4[g][c] for c in range(len(p4)))
        assert ip % f4 == 0 and ip > 0

    # Exact rational verification of m=6 path cone K_2 = {x > 0, |y| <= x/2}
    P1_mat = ((16, -2), (-4, -4))  # D_{(3)} V = D_{(1,1,1)} V
    P2_mat = ((32, -4), (4, 4))    # D_{(2,1)} V
    for M_p in (P1_mat, P2_mat):
        for s in (Fraction(-1, 2), Fraction(1, 2)):
            x1 = M_p[0][0] + M_p[0][1] * s
            y1 = M_p[1][0] + M_p[1][1] * s
            assert x1 >= 15
            assert abs(y1) <= Fraction(1, 2) * x1
    # Endpoint vectors D_t v_end in K_2 and v_end^T (1, s) >= 15 for |s| <= 1/2
    for d_e, r_e in ((1, 1), (2, -1)):
        x0, y0 = 16 * d_e, -4 * r_e
        assert x0 > 0 and abs(y0) <= Fraction(1, 2) * x0
        assert 256 * d_e + 8 * r_e >= 248
    for s in (Fraction(-1, 2), Fraction(1, 2)):
        assert 16 - 2 * s >= 15

    # Exact rational verification of 2x2 cycle transfer-matrix cone K_3 & spectral gap for m=6
    # B1 = [[8, -2], [-1, -2]], det = -18; B2 = [[8, 1], [-1, 1]], det = 9
    B1 = ((8, -2), (-1, -2))
    B2 = ((8, 1), (-1, 1))
    assert B1[0][0] * B1[1][1] - B1[0][1] * B1[1][0] == -18
    assert B2[0][0] * B2[1][1] - B2[0][1] * B2[1][0] == 9
    # Cone K_3 = {x > 0, |y| <= x/3}: verify sharp bounds |y1| <= 5/3 < 22/9 <= x1/3 at s = +-1/3
    for B in (B1, B2):
        for s in (Fraction(-1, 3), Fraction(1, 3)):
            x1 = B[0][0] + B[0][1] * s
            y1 = B[1][0] + B[1][1] * s
            assert x1 >= Fraction(22, 3)
            assert abs(y1) <= Fraction(5, 3) < Fraction(22, 9) <= Fraction(1, 3) * x1
    # Spectral gap check: 18 / (22/3) = 27/11 < 22/3
    assert Fraction(18, 1) / Fraction(22, 3) < Fraction(22, 3)


def verify_abstract_counterexample():
    """Exact verification of Theorem 6(1): K_1 = {1}, K_2 = C_2, L = C_2 x C_2.
    U = {0, 1, 2} on L; V = ({0,1,2,3} x {1}) + ({3} x {eps}) on L x C_2.
    Both U^2 and V^2 are universal, Res_L(V) >= U, yet Tr(A_1 * B_eps) = 0."""
    L = [0, 1, 2, 3]  # XOR group C_2 x C_2
    U_supp = {0, 1, 2}
    V1_supp = {0, 1, 2, 3}
    Ve_supp = {3}
    # 1. U^2 universal on L
    u_sq = {a ^ b for a in U_supp for b in U_supp}
    assert u_sq == set(L)
    # 2. V^2 universal on L x C_2
    v_sq_1 = {a ^ b for a in V1_supp for b in V1_supp} | {a ^ b for a in Ve_supp for b in Ve_supp}
    v_sq_e = {a ^ b for a in V1_supp for b in Ve_supp}
    assert v_sq_1 == set(L) and v_sq_e == set(L)
    # 3. Res_L(V) >= U
    assert U_supp.issubset(V1_supp | Ve_supp)
    # 4. Build A_1 and B_eps (4x4 integer matrices)
    A1 = [[1 if (i in U_supp and j in U_supp) else 0 for j in L] for i in L]
    Be = [[(1 if (i in V1_supp and j in Ve_supp) else 0) + (1 if (i in Ve_supp and j in V1_supp) else 0) for j in L] for i in L]
    tr = sum(A1[i][j] * Be[j][i] for i in L for j in L)
    assert tr == 0, f"Expected Tr(A_1 B_eps) = 0, got {tr}"


def verify_b6_plus_split_obstruction():
    """Non-circular exact verification that B_6^+ -> PB_6^+ fails completely:
    1. Non-split eps_2-invariant candidates ((3),(3)) and ((3),(1,1,1)) miss ((4,1,1), ()).
    2. Split irreps chi^{((2,1),(2,1)), +- } are built directly by 20-coset induction from
       H^+ = (B_3 x B_3) cap B_6^+ on explicit signed-permutation representatives of every
       even conjugacy class (including both halves of all 5 split classes), verifying exact
       orthogonality, real values +-3 on ((3),(3))^+-, vanishing on all four 5-cycle split
       classes, conjugation of g_+ to g_+^{-1} by (23)(56) in A_6, and <chi^{+-}^2, eps_2> = 0."""
    bps, csizes, order, table, _ = bn_char_table(6, check_full_orth=True)
    # 1. Non-split eps_2-invariant candidates on B_6^+: ((3),(3)) and ((3),(1,1,1))
    for alpha, beta in [((3,), (3,)), ((3,), (1, 1, 1))]:
        m_list, _ = check_coupled_mackey_bn(alpha, beta, max_j=0, pb_plus_sym=True)
        assert (0, (4, 1, 1), ()) in m_list, f"B_6^+ non-split {(alpha, beta)} did not miss ((4,1,1),())"

    # 2. Direct 20-coset induction of phi_+, phi_- from H^+ = (B_3 x B_3) cap B_6^+
    def perm_is_even(p):
        inv = 0
        for i in range(len(p)):
            for j in range(i + 1, len(p)):
                if p[i] > p[j]:
                    inv += 1
        return (inv % 2) == 0

    def inv_signed(g):
        p, s = g
        ip = [0] * 6
        isg = [0] * 6
        for i in range(6):
            ip[p[i]] = i
            isg[p[i]] = s[i]
        return tuple(ip), tuple(isg)

    def conj_by_perm(r_perm, g):
        """Return r^{-1} g r for pure permutation r_perm."""
        gp, gs = g
        r_inv = [0] * 6
        for i, v in enumerate(r_perm):
            r_inv[v] = i
        np = tuple(r_inv[gp[r_perm[i]]] for i in range(6))
        ns = tuple(gs[r_perm[i]] for i in range(6))
        return np, ns

    def rep_for_cycle_type(rp, rm):
        """Explicit signed-permutation representative in B_6 for cycle type (rp, rm)."""
        p = list(range(6))
        s = [1] * 6
        pos = 0
        for L in rp:
            for k in range(L):
                p[pos + k] = pos + ((k + 1) % L)
                s[pos + k] = 1
            pos += L
        for L in rm:
            for k in range(L):
                p[pos + k] = pos + ((k + 1) % L)
                # Use all -1 on odd negative cycles so (-1,-1,-1;(456)) is literally inverted by (56)
                s[pos + k] = -1 if (L % 2 == 1 or k == 0) else 1
            pos += L
        assert pos == 6
        return tuple(p), tuple(s)

    def phi_pm_on_hplus(x):
        """Evaluate the two integer-valued 2D irreps phi_+, phi_- of H^+ = (B_3 x B_3) cap B_6^+
        induced from omega_1 x (eps_2 * omega_2) and omega_1 x (eps_2 * bar(omega_2)) on B_3^+ x B_3^+."""
        xp, xs = x
        if set(xp[:3]) != {0, 1, 2}:
            return 0, 0
        a3_map = {(0, 1, 2): 0, (1, 2, 0): 1, (2, 0, 1): 2}
        b3_map = {(3, 4, 5): 0, (4, 5, 3): 1, (5, 3, 4): 2}
        k1 = a3_map.get(xp[:3])
        if k1 is None:
            return 0, 0
        k2 = b3_map.get(xp[3:])
        assert k2 is not None  # x in B_6^+ with even left half forces even right half
        e2 = xs[3] * xs[4] * xs[5]
        vp = e2 * (2 if (k1 + k2) % 3 == 0 else -1)
        vm = e2 * (2 if (k1 - k2) % 3 == 0 else -1)
        return vp, vm

    # Build 20 left coset representatives in A_6 for H^+ = (B_3 x B_3) cap B_6^+
    cosets = []
    for subset in combinations(range(6), 3):
        comp = tuple(i for i in range(6) if i not in subset)
        r = subset + comp
        if not perm_is_even(r):
            r = subset + (comp[1], comp[0], comp[2])
        assert perm_is_even(r)
        cosets.append(r)
    assert len(cosets) == 20

    def ind_chi_pm(g):
        sp, sm = 0, 0
        for r in cosets:
            vp, vm = phi_pm_on_hplus(conj_by_perm(r, g))
            sp += vp
            sm += vm
        return sp, sm

    assert order % 2 == 0
    b6p_order = order // 2
    idx_21 = bps.index(((2, 1), (2, 1)))
    idx_eps2 = bps.index(((), (6,)))
    t_odd = (1, 0, 2, 3, 4, 5)
    assert not perm_is_even(t_odd)

    b6p_classes = []  # (label, size, chi_p, chi_m, eps2_val)
    split_labels = set()
    for c, (rp, rm) in enumerate(bps):
        if (sum(x - 1 for x in rp) + sum(x - 1 for x in rm)) % 2 != 0:
            continue
        is_split = (
            all(x % 2 == 1 for x in rp) and len(set(rp)) == len(rp)
            and all(x % 2 == 1 for x in rm) and len(set(rm)) == len(rm)
        )
        g_rep = rep_for_cycle_type(rp, rm)
        assert perm_is_even(g_rep[0])
        eps2_v = table[idx_eps2][c]
        if is_split:
            split_labels.add((rp, rm))
            assert csizes[c] % 2 == 0
            half_sz = csizes[c] // 2
            g_minus = conj_by_perm(t_odd, g_rep)
            cp1, cm1 = ind_chi_pm(g_rep)
            cp2, cm2 = ind_chi_pm(g_minus)
            assert cp1 + cm1 == table[idx_21][c] and cp2 + cm2 == table[idx_21][c]
            if (rp, rm) == ((3,), (3,)):
                assert {cp1, cm1} == {3, -3} and cp2 == -cp1 and cm2 == -cm1
                # Explicitly verify u = (23)(56) in A_6 (0-indexed (12)(45)) conjugates g_+ to g_+^{-1}
                u_even = (0, 2, 1, 3, 5, 4)
                assert perm_is_even(u_even)
                assert conj_by_perm(u_even, g_rep) == inv_signed(g_rep)
            else:
                # All four 5-cycle split classes vanish identically
                assert cp1 == 0 and cm1 == 0 and cp2 == 0 and cm2 == 0
            b6p_classes.append(((rp, rm, '+'), half_sz, cp1, cm1, eps2_v))
            b6p_classes.append(((rp, rm, '-'), half_sz, cp2, cm2, eps2_v))
        else:
            cp, cm = ind_chi_pm(g_rep)
            assert cp == cm and cp + cm == table[idx_21][c]
            b6p_classes.append(((rp, rm, '0'), csizes[c], cp, cm, eps2_v))

    assert split_labels == {((3,), (3,)), ((5, 1), ()), ((), (5, 1)), ((5,), (1,)), ((1,), (5,))}
    assert sum(sz for _, sz, _, _, _ in b6p_classes) == b6p_order
    # Exact orthogonality and <chi^{+-}^2, eps_2> = 0
    ip_pp = sum(sz * cp * cp for _, sz, cp, _, _ in b6p_classes)
    ip_mm = sum(sz * cm * cm for _, sz, _, cm, _ in b6p_classes)
    ip_pm = sum(sz * cp * cm for _, sz, cp, cm, _ in b6p_classes)
    assert ip_pp == b6p_order and ip_mm == b6p_order and ip_pm == 0
    s_eps2_p = sum(sz * cp * cp * ev for _, sz, cp, _, ev in b6p_classes)
    s_eps2_m = sum(sz * cm * cm * ev for _, sz, _, cm, ev in b6p_classes)
    assert s_eps2_p == 0 and s_eps2_m == 0, f"Expected B_6^+ split chars to miss eps_2, got {s_eps2_p}, {s_eps2_m}"


# ---------------------------------------------------------------------------
# 6. Main verification runner
# ---------------------------------------------------------------------------

def main():
    t_start_ns = time.monotonic_ns()
    print("=== Exact Integer/Rational Verification Suite (Weyl & Wreath Tensor Squares) ===")

    # 1. Symmetric-group tables orthogonality up to S_10 + non-sc A_m witnesses (m = 2, 4..15)
    for n in range(1, 11):
        verify_sn_table_orthogonality(n)
    verify_small_am_witnesses()
    print("S_1..S_10 exact character-table orthogonality and non-self-conjugate A_m witnesses (m = 2, 4..15) verified.")

    # 2. Explicit Symmetric LR Splitting Lemma up to 2j = 20
    n_lr = verify_symmetric_lr_lemma(20)
    assert n_lr == 1538  # includes empty partition at 2j=0 + 1537 for 2j=2..20
    print(f"Symmetric LR splitting lemma verified on all {n_lr} partitions of 2j <= 20.")

    # 3. Full exact B_n / PB_n / D_n / PD_n character tables for n = 2..10 (full orth <= 8, deg-sq for 9..10)
    expected_pb_ct = {2: False, 3: False, 4: False, 5: False, 6: False, 7: True, 8: False, 9: False, 10: False}
    expected_bn_to_pb = {2: True, 3: False, 4: False, 5: False, 6: True, 7: True, 8: False, 9: False, 10: True}
    expected_pd_ct = {2: False, 3: False, 4: True, 5: False, 6: False, 7: True, 8: True, 9: False, 10: True}
    expected_dn_to_pd = {2: False, 3: False, 4: True, 5: False, 6: True, 7: True, 8: True, 9: False, 10: True}
    for n in range(2, 11):
        bps, csizes, order, table, id_idx = bn_char_table(n, check_full_orth=(n <= 8))
        nc = len(bps)
        ct_idx = [i for i, (a, b) in enumerate(bps) if sum(b) % 2 == 0]
        pb_ct, pb_any = [], []
        for i in range(nc):
            sq = [x * x for x in table[i]]
            ok = True
            for j in ct_idx:
                ip = sum(csizes[c] * sq[c] * table[j][c] for c in range(nc))
                assert ip % order == 0 and ip >= 0
                if ip == 0:
                    ok = False
            if ok:
                pb_any.append(bps[i])
                if sum(bps[i][1]) % 2 == 0:
                    pb_ct.append(bps[i])
        assert (len(pb_ct) > 0) == expected_pb_ct[n], f"PB_{n} mismatch"
        assert (len(pb_any) > 0) == expected_bn_to_pb[n], f"B_{n}->PB_{n} mismatch"

        dn_cls, dn_irr, dn_ord = dn_char_table(n, bps, csizes, order, table, check_full_orth=(n <= 8))
        nd = len(dn_irr)
        dn_ct_idx = [i for i, x in enumerate(dn_irr) if x[1]]
        pd_ct, pd_any = [], []
        for i, (lbl, is_ct, ri) in enumerate(dn_irr):
            sq = [x * x for x in ri]
            ok = True
            for j in dn_ct_idx:
                ip = sum(dn_cls[c][3] * sq[c] * dn_irr[j][2][c] for c in range(nd))
                assert ip % dn_ord == 0 and ip >= 0
                if ip == 0:
                    ok = False
            if ok:
                pd_any.append(lbl)
                if is_ct:
                    pd_ct.append(lbl)
        assert (len(pd_ct) > 0) == expected_pd_ct[n], f"PD_{n} mismatch"
        assert (len(pd_any) > 0) == expected_dn_to_pd[n], f"D_{n}->PD_{n} mismatch"
        if n == 6:
            assert ((1,), (3, 1, 1)) in pd_any, "Expected ((1,), (3,1,1)) faithful witness for D_6 -> PD_6"
    print("Full exact B_n, PB_n, D_n, PD_n character tables (n = 2..10, incl. split chars) verified.")

    # 4. Theorem 1 closure of B_18 (m=9) + confirmation of PB_12, PB_16 and B_8 exclusion
    p9, cs9, f9, t9 = sn_table(9)
    assert len(p9) == 30
    sc9 = [p for p in p9 if p == conj_part(p)]
    assert sorted(sc9) == [(3, 3, 3), (5, 1, 1, 1, 1)]
    i51111 = p9.index((5, 1, 1, 1, 1))
    misses_s9 = []
    for g in range(len(p9)):
        ip = sum(cs9[c] * (t9[i51111][c] ** 2) * t9[g][c] for c in range(len(p9)))
        assert ip % f9 == 0 and ip >= 0
        if ip == 0:
            misses_s9.append(p9[g])
    assert misses_s9 == [(3, 3, 3)], f"Unexpected S_9 misses for (5,1^4): {misses_s9}"
    i333 = p9.index((3, 3, 3))
    i81 = p9.index((8, 1))
    assert sum(cs9[c] * (t9[i333][c] ** 2) * t9[i81][c] for c in range(len(p9))) == 0
    m8, _ = check_coupled_mackey_bn((2, 2), (2, 2))
    assert (0, (6, 1, 1), ()) in m8
    p_g4, p_d4, M_b8_j2 = coupled_mackey_bn_matrix((2, 2), (2, 2), 2)
    assert M_b8_j2[p_g4.index((4,))][p_d4.index((1, 1, 1, 1))] == 2
    b_counts = {}
    for name, a, b in [
        ("PB_12", (3, 2, 1), (3, 2, 1)),
        ("PB_16", (4, 2, 1, 1), (4, 2, 1, 1)),
        ("B_18->PB_18", (5, 1, 1, 1, 1), (5, 1, 1, 1, 1)),
    ]:
        ms, cnt = check_coupled_mackey_bn(a, b)
        assert not ms, f"{name} failed: {ms[:3]}"
        b_counts[name] = cnt
    assert b_counts["B_18->PB_18"] == 6586
    print(f"Theorem 1 finite cases verified: PB_12 ({b_counts['PB_12']} pairs), PB_16 ({b_counts['PB_16']} pairs), "
          f"B_18->PB_18 ({b_counts['B_18->PB_18']} pairs; S_9 (5,1^4) misses only (3,3,3) and (3,3,3) misses (8,1)); B_8 miss ((6,1,1),()) and parity mult 2 confirmed.")

    # 5. Theorem 2 finite cases: PB_{2m}^+ & B_{2m}^+ -> PB_{2m}^+
    for name, a in [
        ("PB_4^+", (2,)),
        ("PB_8^+", (3, 1)),
        ("B_10^+->PB_10^+", (4, 1)),
        ("PB_12^+", (4, 2)),
    ]:
        ms, _ = check_coupled_mackey_bn(a, a, pb_plus_sym=True)
        assert not ms, f"{name} failed: {ms[:3]}"
    verify_b6_plus_split_obstruction()
    print("Theorem 2 finite cases verified: PB_4^+, PB_8^+, B_10^+->PB_10^+, PB_12^+ certified; B_6^+ failure confirmed via 20-coset induction.")

    # 6. Theorem 3 / Computational result 7: PD_{4k+2} verified cases (PD_10, PD_14, PD_18, PD_22)
    pd_counts = {}
    for name, a, b, mj in [
        ("PD_10", (2, 2), (3, 2, 1), 2),
        ("PD_14", (3, 2, 1), (4, 2, 1, 1), 3),
        ("PD_18", (4, 2, 1, 1), (4, 3, 2, 1), 4),
        ("PD_22", (4, 3, 2, 1), (5, 3, 2, 1, 1), 5),
    ]:
        assert sum(a) % 2 == 0 and sum(b) % 2 == 0 and a != b and sum(a) + sum(b) == 4 * mj + 2
        ms, cnt = check_coupled_mackey_bn(a, b, max_j=mj)
        assert not ms, f"{name} failed: {ms[:3]}"
        pd_counts[name] = cnt
    print("PD_{4k+2} exact coupled Mackey verified: "
          + ", ".join(f"{k} ({v} pairs)" for k, v in pd_counts.items()) + ".")

    # 7. Theorem 4 / Computational result 8: Centerless D_{2m+1} (verified up to D_23 + exact D_13 exclusion)
    sc6 = [p for p in partitions(6) if p == conj_part(p)]
    sc7 = [p for p in partitions(7) if p == conj_part(p)]
    assert sc6 == [(3, 2, 1)] and sc7 == [(4, 1, 1, 1)]
    m13, _ = check_coupled_mackey_bn((3, 2, 1), (4, 1, 1, 1), max_j=6)
    assert (6, (1,), (12,)) in m13 and (6, (1,), (1,) * 12) in m13
    d_counts = {}
    for name, a, b in [
        ("D_7", (2, 1), (2, 2)),
        ("D_11", (3, 1, 1), (3, 2, 1)),
        ("D_15", (4, 1, 1, 1), (4, 2, 1, 1)),
        ("D_17", (3, 3, 2), (3, 3, 3)),
        ("D_19", (5, 1, 1, 1, 1), (5, 2, 1, 1, 1)),
        ("D_21", (4, 3, 2, 1), (4, 3, 3, 1)),
        ("D_23", (6, 1, 1, 1, 1, 1), (6, 2, 1, 1, 1, 1)),
    ]:
        ms, cnt = check_coupled_mackey_bn(a, b)
        assert not ms, f"{name} failed: {ms[:3]}"
        d_counts[name] = cnt
    print("Odd D_{2m+1} verified: D_13 exclusion confirmed; "
          + ", ".join(f"{k} ({v} pairs)" for k, v in d_counts.items()) + ".")

    # 8. Theorem 5 / Computational result 9: C_3 wr S_n / Z + C_4 wr S_16 / Z + m=3,5,6 ingredients
    for n, exp_ct in [(2, True), (3, True), (4, False)]:
        _, _, _, _, w_ct, w_all = check_c3_full_table(n)
        assert (len(w_ct) > 0) == exp_ct and (len(w_all) > 0) == exp_ct
    assert check_c3_mackey_exact(((2, 1), (2, 1), (2, 1))) == []
    assert check_c3_mackey_exact(((2, 2), (2, 1), (2, 1))) == []
    assert check_c3_mackey_exact(((2, 1), (2, 2), (2, 2))) == []
    m_c3_12 = check_c3_mackey_exact(((2, 2), (2, 2), (2, 2)))
    assert ((6, 6, 0), ((6,), (1, 1, 1, 1, 1, 1), ())) in m_c3_12
    assert ((6, 6, 0), ((1, 1, 1, 1, 1, 1), (6,), ())) in m_c3_12
    n_c4_sec, n_c4_tgts = verify_c4_s16_all_sectors()
    assert n_c4_sec == 45 and n_c4_tgts == 17280
    verify_m3_m5_m6_ingredients()
    print(f"Wreath checks verified: C_3 wr S_2..4 (Z[zeta_3]), C_3 wr S_9..12 (incl. S_12 6-cycle miss), "
          f"C_4 wr S_16 ({n_c4_sec} canonical Dih_4-orbit sectors, {n_c4_tgts} representative-sector / 91017 total targets, 0 misses), m=3,5,6 character ingredients, and m=6 cone bounds.")

    # 9. Theorem 6: Abstract coupled-Mackey counterexample
    verify_abstract_counterexample()
    print("Theorem 6 verified: abstract coupled-Mackey counterexample (Tr(A_1 B_eps) = 0).")

    elapsed_ms = (time.monotonic_ns() - t_start_ns) // 1_000_000
    print(f"All verification checks completed with 0 failures (exact arithmetic, 0 floats) in {elapsed_ms} ms.")


if __name__ == "__main__":
    main()
