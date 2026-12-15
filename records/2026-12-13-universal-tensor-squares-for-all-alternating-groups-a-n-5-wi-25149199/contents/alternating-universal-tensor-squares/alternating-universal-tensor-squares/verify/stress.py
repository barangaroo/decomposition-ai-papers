#!/usr/bin/env python3
"""Adversarial stress test for Universal Tensor Squares of All Alternating Simple Groups A_n (n >= 5).

Standard library only (plus a C++17 compiler for ASan+UBSan and mutation tests).
Pure exact integer and quadratic-field Q(sqrt(D)) arithmetic throughout; zero floats.
Output is fully deterministic (no wall-clock timings or local paths).

Verification and adversarial checks:
  1. Independent recomputation:
     - ASan+UBSan build of an_witness_search.cpp cross-checked bitwise mod P1 and P2
       across all 672 Kronecker residue pairs (one canonical witness per degree, n = 5..15)
       against exact-integer Python Murnaghan-Nakayama character tables.
     - Exact class-dependent quadratic-field Q(sqrt(D)) A_n split-conjugacy-class character
       tables (n = 5..10; e.g. D in {-7, -15} for A_8), full orthogonality matrix, and exact
       multiplicity match across all 985 nonsplit-input tensor-square pairs (non-self-conjugate
       inputs against every A_n irrep including both split halves chi^{lambda,+}, chi^{lambda,-}).
     - Direct mod-p Kronecker verification of the analytic theorem witness mu_n = (L_1+eps, L_2, ...)
       for all 10 overlap degrees n = 46..55.
     - Independent check of diagonal-hook partition enumeration vs orientation-filtered
       (w_1 >= h_1) ordinary partition enumeration (n = 1..35, 43,035 partitions), plus
       independent ordinary enumeration of n = 47 (0 partitions with max(W_4, H_4) <= 24).
  2. Paper-lemma exact stress tests:
     - Marked-letter Ryser forcing uniqueness D = B_{M-2} and initial-unmarked-prefix
       property across all M in 4..20, 0 <= r <= M//2, eps in {1, 2}.
     - Exact Lemma 10 & Proposition 13(b) initial-segment placement, row/column block-length
       (L = L^t) agreement (33 (M, r, eps) calls covering 17 distinct (M, r) geometries at
       M in {9, 10, 11}, with 27 r >= 1 interior checks covering 14 distinct (M, r) geometries),
       and 10 Pauli-conjugated path-contraction fixtures (6 distinct path placements) at
       M in {9, 10, 11}, plus direct oriented Band (M = 9, n = 46..51, and extra-range low-M
       checks at M in {6, 7, 8}) and oriented Balance (M = 9, r in {1, 2}, n = 48..51)
       verification against mod-P1/P2 Kronecker dumps without transposing lam.
     - Direct unseparated exact-integer tensor contractions t_{mu'} = t_mu otimes N_1^{otimes eps}
       for r = 0 (M = 3, eps = 1, 2) and r = 1 (M = 4, eps = 1, 2 and M = 5, eps = 1, 2 at d = 1, 2).
     - Exact Pieri lemma O_4(T) + S^(x) >= H_4(T+x) for all even T in 10..36, x in {2, 3, 4}
       (with 7,027 constructive proofs for even T in 14..36, x in {3, 4} satisfying T > 3x),
       explicitly asserting exact boundary failures outside T > 3x at (4, 2), (6, 3), (6, 4), (8, 4).
     - Constructive subdiagram containment check mu' subseteq lambda for Band.
  3. Boundary and excluded cases:
     - A_3 = C_3 (0 universal irreps), A_4 (unique 3D irrep is universal; three 1D irreps fail).
     - S_9 (0 of 30 irreps universal) vs A_9 (7 non-self-conjugate pairs universal).
     - Self-conjugate split halves chi^{lambda,+-} failing at n in {5, 7, 8, 9, 12, 13}
       (exact counts verified for n = 5..15).
  4. Adversarial mutations (22 distinct corruptions rejected) + python3 -O refusal on both
     verify.py and stress.py.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import ast
import concurrent.futures
import itertools
import math
import os
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify

MUTATIONS = 0


def must_fail(label, thunk, expected_substr=None):
    """Assert that a corrupted certificate, witness, or false hypothesis is rejected for the expected reason."""
    global MUTATIONS
    try:
        thunk()
    except (AssertionError, ValueError, RuntimeError) as exc:
        if expected_substr is not None:
            assert expected_substr in str(exc), (
                f"mutation {label} failed with unexpected error {exc!r} (expected {expected_substr!r})"
            )
        MUTATIONS += 1
        return
    raise AssertionError(f"mutation accepted: {label}")


# ---------------------------------------------------------------------------
# Independent exact-integer Murnaghan-Nakayama & Q(sqrt(D)) A_n character engine
# ---------------------------------------------------------------------------
def ordinary_partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in ordinary_partitions(n - first, first):
            yield (first,) + rest


def class_size_sn(n, cyc):
    denom = 1
    for part, mult in Counter(cyc).items():
        denom *= (part ** mult) * math.factorial(mult)
    return math.factorial(n) // denom


def diag_hooks(lam):
    c = verify.conj(lam)
    return tuple(lam[i] + c[i] - 2 * i - 1 for i in range(len(lam)) if lam[i] > i)


@lru_cache(maxsize=None)
def dim_specht(lam):
    if not lam:
        return 1
    n = sum(lam)
    c = verify.conj(lam)
    prod_hooks = 1
    for i, row in enumerate(lam):
        for j in range(row):
            prod_hooks *= (row - j) + (c[j] - i) - 1
    return math.factorial(n) // prod_hooks


@lru_cache(maxsize=None)
def chi_sn(lam, cyc):
    if not cyc:
        return 1 if not lam else 0
    c0 = cyc[0]
    rest = cyc[1:]
    if c0 == 1:
        if not rest:
            return 1 if lam == (1,) else 0
        return dim_specht(lam)
    k = len(lam)
    betas = [lam[i] + k - 1 - i for i in range(k)]
    bset = set(betas)
    total = 0
    for idx, b in enumerate(betas):
        nb = b - c0
        if nb >= 0 and nb not in bset:
            leg = sum(1 for x in betas if nb < x < b)
            new_betas = sorted([nb if j == idx else betas[j] for j in range(k)], reverse=True)
            mu = tuple(new_betas[i] - (k - 1 - i) for i in range(k))
            while mu and mu[-1] == 0:
                mu = mu[:-1]
            val = chi_sn(mu, rest)
            if val:
                total += -val if (leg & 1) else val
    return total


def build_sn_table(n):
    parts = list(ordinary_partitions(n))
    n_fact = math.factorial(n)
    c_sizes = [class_size_sn(n, ct) for ct in parts]
    part_to_idx = {p: i for i, p in enumerate(parts)}
    table = [[chi_sn(lam, ct) for ct in parts] for lam in parts]
    # Full row-orthogonality check for small n, norm check for all n <= 15.
    for i in range(len(parts)):
        norm = sum(c_sizes[k] * table[i][k] * table[i][k] for k in range(len(parts)))
        assert norm == n_fact
        if n <= 10:
            for j in range(i + 1, len(parts)):
                ip = sum(c_sizes[k] * table[i][k] * table[j][k] for k in range(len(parts)))
                assert ip == 0
    return parts, part_to_idx, c_sizes, n_fact, table


def kronecker_row_sn(table, c_sizes, n_fact, idx_a, idx_b):
    m = len(table)
    prod_ab = [c_sizes[k] * table[idx_a][k] * table[idx_b][k] for k in range(m)]
    res = []
    for i in range(m):
        s = sum(prod_ab[k] * table[i][k] for k in range(m))
        assert s % n_fact == 0
        res.append(s // n_fact)
    return res


def qconj(x):
    """Exact complex conjugate of a + b*sqrt(D) represented as (Fraction a, Fraction b, int D)."""
    a, b, D = x
    return (a, -b if D < 0 else b, D)


def qmul(x, y):
    """Exact product of two quadratic-field elements on the same conjugacy class."""
    a1, b1, D1 = x
    a2, b2, D2 = y
    if b1 == 0 and b2 == 0:
        return (a1 * a2, Fraction(0), 0)
    if b1 == 0:
        return (a1 * a2, a1 * b2, D2)
    if b2 == 0:
        return (a1 * a2, b1 * a2, D1)
    assert D1 == D2
    return (a1 * a2 + b1 * b2 * D1, a1 * b2 + b1 * a2, D1)


def build_exact_an_table(n):
    """Build exact Q(sqrt(D)) character table of A_n with explicit split conjugacy classes."""
    parts = list(ordinary_partitions(n))
    even_cycs = [c for c in parts if sum(x - 1 for x in c) % 2 == 0]
    split_cycs = {c for c in even_cycs if all(x % 2 == 1 for x in c) and len(c) == len(set(c))}

    an_classes = []
    for c in even_cycs:
        sz = class_size_sn(n, c)
        if c in split_cycs:
            assert sz % 2 == 0
            an_classes.append((c, +1, sz // 2))
            an_classes.append((c, -1, sz // 2))
        else:
            an_classes.append((c, 0, sz))

    an_order = math.factorial(n) // 2
    assert sum(sz for _, _, sz in an_classes) == an_order

    an_irreps = []
    seen = set()
    for lam in parts:
        cl = verify.conj(lam)
        if lam == cl:
            h = diag_hooks(lam)
            H = math.prod(h)
            r = len(h)
            eps_sgn = -1 if ((n - r) // 2) % 2 == 1 else 1
            D_val = eps_sgn * H
            for sgn_ir in (+1, -1):
                vals = []
                for c, tag, _ in an_classes:
                    if c == h:
                        vals.append((Fraction(eps_sgn, 2), Fraction(sgn_ir * tag, 2), D_val))
                    else:
                        vals.append((Fraction(chi_sn(lam, c), 2), Fraction(0), 0))
                an_irreps.append((("SC", lam, sgn_ir), vals))
        else:
            key = min(lam, cl)
            if key in seen:
                continue
            seen.add(key)
            vals = [(Fraction(chi_sn(key, c)), Fraction(0), 0) for c, _, _ in an_classes]
            an_irreps.append((("NSC", key), vals))

    assert len(an_irreps) == len(an_classes)

    def inner_exact(v1, v2):
        rat = Fraction(0)
        rads = {}
        for k, (_, _, sz) in enumerate(an_classes):
            a, b, D = qmul(v1[k], qconj(v2[k]))
            rat += sz * a
            if b != 0:
                rads[D] = rads.get(D, Fraction(0)) + sz * b
        for coeff in rads.values():
            assert coeff == 0
        res = rat / an_order
        assert res.denominator == 1
        return int(res)

    # Assert complete orthogonality matrix of Irr(A_n).
    for i in range(len(an_irreps)):
        for j in range(len(an_irreps)):
            assert inner_exact(an_irreps[i][1], an_irreps[j][1]) == (1 if i == j else 0)

    return an_classes, an_irreps, inner_exact


# ---------------------------------------------------------------------------
# 1. Paper-Lemma Stress Tests: Ryser forcing, direct tensor contractions, Pieri
# ---------------------------------------------------------------------------
def check_ryser_and_unmarked_prefix(M, r, eps, marked_override=None):
    """Verify exact marked-letter Ryser forcing D = B_{M-2} and initial-unmarked-prefix property."""
    L = verify.candidate_L(M, r)
    L_rows = list(L)
    if marked_override is not None:
        marked = set(marked_override)
    elif r == 0:
        marked = set(range(3, M + 1))
    else:
        b = r // 2
        marked = set(range(3, M)) | {M + b}

    assert len(marked) == M - 2, f"Marked set size {len(marked)} != M-2"
    assert 1 not in marked and 2 not in marked, "Letters 1 and 2 must remain unmarked"

    # Row marked counts on B(L) + eps singleton blocks of size 1 (which carry only letter 1).
    row_t = [sum(1 for a in range(1, rl + 1) if a in marked) for rl in L_rows] + [0] * eps
    exp_t = [max(M - 1 - (i + 1), 0) for i in range(len(L_rows))] + [0] * eps
    assert row_t == exp_t, f"Ryser margin mismatch at M={M}, r={r}, eps={eps}: {row_t} != {exp_t}"

    # Ryser prefix margin equality: sum_{i=1}^k t_i == sum_j min(k, t_j) for all k.
    # Because singletons have t = 0 (carrying unmarked letter 1), marked cells are forced into B(L),
    # and equality in every column forces A = D = B_{M-2} uniquely.
    for k in range(1, len(row_t) + 1):
        assert sum(row_t[:k]) == sum(min(k, tj) for tj in row_t)

    D = {(i + 1, j + 1) for i, rl in enumerate(L_rows) for j in range(rl) if (i + 1) + (j + 1) <= M - 1}
    assert len(D) == (M - 2) * (M - 1) // 2

    # Unmarked alphabet ordering: letter 1 is first, and every block (including eps singletons)
    # inherits an initial prefix of the unmarked alphabet.
    ell = L_rows[0]
    unmarked = [a for a in range(1, ell + 1) if a not in marked]
    assert unmarked[0] == 1 and unmarked[1] == 2
    for rl in L_rows + [1] * eps:
        rem = [a for a in range(1, rl + 1) if a not in marked]
        assert rem == unmarked[:len(rem)]


def matmul2(A, B):
    return [[A[i][0] * B[0][j] + A[i][1] * B[1][j] for j in range(2)] for i in range(2)]


def test_direct_tensor_contractions(override_N1=None):
    """Exact-integer direct tensor contractions for r = 0 (M = 3) and r = 1 (M = 4, M = 5)."""
    I2 = [[1, 0], [0, 1]]
    Z2 = [[1, 0], [0, -1]]
    T2 = [[0, 1], [1, 0]]
    J2 = [[0, 1], [-1, 0]]
    Q = [[1, 1], [1, 2]]
    Qi = [[2, -1], [-1, 1]]
    Ns = [matmul2(matmul2(Q, X), Qi) for X in (I2, Z2, T2, J2)]
    assert Ns[0] == I2 and Ns[0][0][0] == 1
    if override_N1 is not None:
        Ns[0] = override_N1

    # (A) r = 0, M = 3, eps in {1, 2}, theta' = (2 + eps, 2, 1) (OpenAI Example path:conjugation-example).
    u_path3 = {}
    for p23 in ((0, 1), (1, 0)):
        s1 = 1 if p23 == (0, 1) else -1
        for p45 in ((0, 1), (1, 0)):
            s2 = 1 if p45 == (0, 1) else -1
            a = (0, p23[0], p23[1], p45[0], p45[1])
            for q12 in ((0, 1), (1, 0)):
                t1 = 1 if q12 == (0, 1) else -1
                for q34 in ((0, 1), (1, 0)):
                    t2 = 1 if q34 == (0, 1) else -1
                    b_tup = (q12[0], q12[1], q34[0], q34[1], 0)
                    u_path3[(a, b_tup)] = u_path3.get((a, b_tup), 0) + s1 * s2 * t1 * t2

    for eps in (1, 2):
        tot = 0
        for (a, b_tup), coeff in u_path3.items():
            c1 = 0
            for perm in itertools.permutations(range(3)):
                inv = sum(1 for x in range(3) for y in range(x + 1, 3) if perm[x] > perm[y])
                sgn = -1 if (inv & 1) else 1
                c1 += sgn * Ns[perm[0]][a[0]][b_tup[0]] * Ns[perm[1]][a[1]][b_tup[1]] * Ns[perm[2]][a[2]][b_tup[2]]
            c2 = 0
            for perm in itertools.permutations(range(2)):
                sgn = -1 if perm == (1, 0) else 1
                c2 += sgn * Ns[perm[0]][a[3]][b_tup[3]] * Ns[perm[1]][a[4]][b_tup[4]]
            ce = Ns[0][0][0] ** eps
            tot += coeff * c1 * c2 * ce
        assert tot == 12, f"Expected exact contraction 12 at M=3, r=0, eps={eps}, got {tot}"

    # (B) r = 1, M = 4 (576 unseparated terms) and M = 5 (2304 unseparated terms, d=1 & d=2), eps in {1, 2}.
    def eval_N(idx, a, c):
        return Ns[idx][a][c] if (a < 2 and c < 2) else 0

    Q_coords = [(2, 0), (0, 2), (2, 1), (1, 2)]

    def eval_Q(idx, a, c):
        return 1 if (a, c) == Q_coords[idx] else 0

    def alt_col(slots, eval_fn, rw, cw):
        k = len(slots)
        s_val = 0
        for perm in itertools.permutations(range(k)):
            inv = sum(1 for x in range(k) for y in range(x + 1, k) if perm[x] > perm[y])
            sgn = -1 if (inv & 1) else 1
            prod = 1
            for si in range(k):
                v = eval_fn(perm[si], rw[slots[si]], cw[slots[si]])
                if v == 0:
                    prod = 0
                    break
                prod *= v
            s_val += sgn * prod
        return s_val

    def expand_blocks(blocks, npos):
        terms = [(tuple([0] * npos), 1)]
        for blk in blocks:
            k = len(blk)
            if k == 1:
                continue
            nt = []
            for perm in itertools.permutations(range(k)):
                inv = sum(1 for x in range(k) for y in range(x + 1, k) if perm[x] > perm[y])
                sgn = -1 if (inv & 1) else 1
                for w, cf in terms:
                    wl = list(w)
                    for ti, pi in enumerate(blk):
                        wl[pi] = perm[ti]
                    nt.append((tuple(wl), cf * sgn))
            terms = nt
        return terms

    contraction_values = {}
    for M in (4, 5):
        K = 2 * M - 1
        ell = M + 1
        L = verify.candidate_L(M, 1)
        B_L = [(i + 1, j + 1) for i, rl in enumerate(L) for j in range(rl)]
        D = {(i, j) for (i, j) in B_L if i + j <= M - 1}
        F = [c for c in B_L if c not in D]
        path = [None] * K
        path[0] = (ell, 1)
        path[K - 1] = (1, ell)
        for j in range(1, M):
            path[2 * j - 1] = (M - j, j)
        for j in range(2, M):
            path[2 * j - 2] = (M + 1 - j, j)
        E_plus = [(1, M)]
        E_minus = [(M, 1)]
        pos_list = path + E_plus + E_minus
        pos_idx = {c: idx for idx, c in enumerate(pos_list)}

        row_blocks = [
            sorted([pos_idx[c] for c in F if c[0] == i], key=lambda idx: pos_list[idx][1])
            for i in range(1, ell + 1)
        ]
        row_blocks = [b for b in row_blocks if b]
        col_blocks = [
            sorted([pos_idx[c] for c in F if c[1] == j], key=lambda idx: pos_list[idx][0])
            for j in range(1, ell + 1)
        ]
        col_blocks = [b for b in col_blocks if b]

        u_F = {}
        for rw, rc in expand_blocks(row_blocks, len(F)):
            for cw, cc in expand_blocks(col_blocks, len(F)):
                u_F[(rw, cw)] = u_F.get((rw, cw), 0) + rc * cc

        # d = 1 elongated column on (mid, E_+, E_-) with flag (N_1, Q_1, Q_2).
        mid = K // 2
        flag3 = [("N", 0), ("Q", 0), ("Q", 1)]

        def eval_f3(fi, a, c):
            kind, idx = flag3[fi]
            return eval_N(idx, a, c) if kind == "N" else eval_Q(idx, a, c)

        tot_F = 0
        for (rw, cw), cf in u_F.items():
            prod = cf
            for p in range(K):
                if p == mid:
                    continue
                v = eval_N(0, rw[p], cw[p])
                if v == 0:
                    prod = 0
                    break
                prod *= v
            if prod == 0:
                continue
            vc = alt_col((mid, K, K + 1), eval_f3, rw, cw)
            if vc != 0:
                is_sep = (
                    all(rw[p] < 2 and cw[p] < 2 for p in range(K))
                    and (rw[K] == 2 and cw[K] < 2)
                    and (rw[K + 1] < 2 and cw[K + 1] == 2)
                )
                assert is_sep, "Non-separated term survived contraction!"
                tot_F += prod * vc

        for eps in (1, 2):
            tot_Fp = tot_F * (eval_N(0, 0, 0) ** eps)
            assert tot_F == 1 and tot_Fp == 1
        contraction_values[(M, 1)] = (len(u_F), tot_F)

        # At M = 5, also verify d = 2 (height-4 elongated column with Q-conjugated N_1, N_2, Q_1, Q_2).
        if M == 5:
            flag4 = [("N", 0), ("N", 1), ("Q", 0), ("Q", 1)]

            def eval_f4(fi, a, c):
                kind, idx = flag4[fi]
                return eval_N(idx, a, c) if kind == "N" else eval_Q(idx, a, c)

            tot_d2 = 0
            for (rw, cw), cf in u_F.items():
                prod = cf
                for seg in ((0, 1), (2,), (5, 6), (7, 8)):
                    v = alt_col(seg, eval_N, rw, cw)
                    if v == 0:
                        prod = 0
                        break
                    prod *= v
                if prod == 0:
                    continue
                vc = alt_col((3, 4, 9, 10), eval_f4, rw, cw)
                if vc != 0:
                    is_sep = (
                        all(rw[p] < 2 and cw[p] < 2 for p in range(K))
                        and (rw[9] == 2 and cw[9] < 2)
                        and (rw[10] < 2 and cw[10] == 2)
                    )
                    assert is_sep
                    tot_d2 += prod * vc
            for eps in (1, 2):
                tot_d2_p = tot_d2 * (eval_N(0, 0, 0) ** eps)
                assert tot_d2 == -16 and tot_d2_p == -16
            contraction_values[(5, 2)] = (len(u_F), tot_d2)

    return contraction_values


def construct_band_subdiagram(lam, K, r, eps, d, q):
    """Constructive check of mu' = (mu_1 + eps, mu_2, ...) subseteq lam under the Band criterion."""
    w = list(lam)
    h = list(verify.conj(lam))
    assert 1 <= d <= 4 and 0 <= q <= 8
    assert sum(w[:d]) >= K + eps * d, f"Band row-sum margin failed: W_{d}={sum(w[:d])} < K+eps*d={K + eps * d}"
    assert d * q + 7 + d <= K, f"Band path margin failed: dq+7+d={d * q + 7 + d} > K={K}"
    assert q <= w[0] - eps, f"q={q} > w_1 - eps = {w[0] - eps}"
    caps = [max(0, (h[i] - d) // 2) for i in range(min(q, len(h)))]
    assert sum(caps) >= r, f"Band capacity failed: {sum(caps)} < r={r}"

    # Fill even attachment heights e_1 >= ... >= e_t > 0 summing to 2r.
    rem_r = r
    e_list = []
    for cap in caps:
        take = min(cap, rem_r)
        if take > 0:
            e_list.append(2 * take)
            rem_r -= take
    assert rem_r == 0
    t = len(e_list)
    assert t <= q

    # Fill path columns inside columns 1..w_1 - eps up to total K.
    w_lim = w[0] - eps
    pi_cols = [d] * t
    rem_k = K - d * t
    assert rem_k >= 7 + d
    for col_idx in range(t, w_lim):
        if rem_k == 0:
            break
        add = min(d, h[col_idx], rem_k)
        if add > 0:
            pi_cols.append(add)
            rem_k -= add
    assert rem_k == 0 and len(pi_cols) <= w_lim
    assert all(pi_cols[i] >= pi_cols[i + 1] for i in range(len(pi_cols) - 1))

    # Elongate first t columns by e_i, then append eps height-1 columns.
    mu_cols = [pi_cols[i] + (e_list[i] if i < t else 0) for i in range(len(pi_cols))]
    mu_prime_cols = mu_cols + [1] * eps
    assert sum(mu_prime_cols) == K + 2 * r + eps
    assert all(mu_prime_cols[i] >= mu_prime_cols[i + 1] for i in range(len(mu_prime_cols) - 1))
    assert len(mu_prime_cols) <= len(h)
    for i, ch in enumerate(mu_prime_cols):
        assert ch <= h[i], f"Subdiagram violation at col {i}: {ch} > {h[i]}"
    return verify.conj(tuple(mu_prime_cols))


def _perm_sign(seq):
    inv = sum(1 for i in range(len(seq)) for j in range(i + 1, len(seq)) if seq[i] > seq[j])
    return -1 if (inv & 1) else 1


def _adj2(Y):
    return [[Y[1][1], -Y[0][1]], [-Y[1][0], Y[0][0]]]


def _pauli_segment_matrix(a, start_pos):
    """Exact permutation sum A_{a, p} from Lemma 11(2), cross-checked against its closed form."""
    I2 = [[1, 0], [0, 1]]
    Z2 = [[1, 0], [0, -1]]
    T2 = [[0, 1], [1, 0]]
    J2 = [[0, 1], [-1, 0]]
    Ms = [I2, Z2, T2, J2]
    total = [[0, 0], [0, 0]]
    for perm in itertools.permutations(range(a)):
        sgn = _perm_sign(perm)
        prod = I2
        for off, idx in enumerate(perm):
            pos = start_pos + off  # 1-based path position
            mat = Ms[idx] if (pos % 2 == 1) else _adj2(Ms[idx])
            prod = matmul2(prod, mat)
        for r_i in range(2):
            for c_i in range(2):
                total[r_i][c_i] += sgn * prod[r_i][c_i]
    # Cross-check against Lemma 11(2) closed formula a! * (-1)^(e - delta) * M_1 ... M_a.
    e_cnt = sum(1 for off in range(a) if (start_pos + off) % 2 == 0)
    delta = 1 if (start_pos % 2 == 0) else 0
    pref = math.factorial(a) * (-1 if ((e_cnt - delta) & 1) else 1)
    closed = I2
    for idx in range(a):
        closed = matmul2(closed, Ms[idx])
    closed = [[pref * closed[r_i][c_i] for c_i in range(2)] for r_i in range(2)]
    assert total == closed, f"Pauli segment mismatch at a={a}, p={start_pos}: {total} != {closed}"
    return total


def _check_initial_marked_segment(cells, D_set, marked):
    """Assert that D_set occupies the exact initial segment of a row or column block
    with cardinality matching the marked letters in 1..len(cells), returning block length."""
    blen = len(cells)
    m_letters = [a for a in range(1, blen + 1) if a in marked]
    u_letters = [a for a in range(1, blen + 1) if a not in marked]
    d_pos = [idx for idx, c in enumerate(cells) if c in D_set]
    f_pos = [idx for idx, c in enumerate(cells) if c not in D_set]
    assert len(d_pos) == len(m_letters) and len(f_pos) == len(u_letters)
    assert d_pos == list(range(len(m_letters))), "D must occupy an exact initial segment"
    return blen


def check_m_ge_9_lemma10_and_prop13_geometry(M, r, eps):
    """Exact verification of Lemma 10 initial-segment placement, row/column block-length
    (L = L^t) agreement, and Prop 13(b) F-decomposition at M >= 9."""
    L = verify.candidate_L(M, r)
    K = 2 * M - 1
    ell = L[0]
    b = r // 2
    marked = set(range(3, M + 1)) if r == 0 else (set(range(3, M)) | {M + b})
    assert len(marked) == M - 2 and 1 not in marked and 2 not in marked

    B_L = {(i + 1, j + 1) for i, rl in enumerate(L) for j in range(rl)}
    D = {(i, j) for (i, j) in B_L if i + j <= M - 1}
    F = B_L - D
    assert len(D) == (M - 2) * (M - 1) // 2
    assert len(F) == K + 2 * r

    # Verify exact initial-segment placement on every row and column block, and
    # confirm row/column block-length (L = L^t) agreement.
    row_indices = sorted({c[0] for c in B_L})
    col_indices = sorted({c[1] for c in B_L})
    row_lens = []
    for i in row_indices:
        row_cells = sorted([c for c in B_L if c[0] == i], key=lambda c: c[1])
        row_lens.append(_check_initial_marked_segment(row_cells, D, marked))
    col_lens = []
    for j in col_indices:
        col_cells = sorted([c for c in B_L if c[1] == j], key=lambda c: c[0])
        col_lens.append(_check_initial_marked_segment(col_cells, D, marked))
    assert row_lens == col_lens == list(L)

    # Verify exact F = {p_1, ..., p_K} sqcup E_+ sqcup E_- decomposition and block lengths.
    if r == 0:
        path = [None] * K
        for j in range(1, M + 1):
            path[2 * j - 2] = (M + 1 - j, j)
        for j in range(1, M):
            path[2 * j - 1] = (M - j, j)
        E_plus = set()
        E_minus = set()
    else:
        path = [None] * K
        path[0] = (ell, 1)
        path[K - 1] = (1, ell)
        for j in range(1, M):
            path[2 * j - 1] = (M - j, j)
        for j in range(2, M):
            path[2 * j - 2] = (M + 1 - j, j)
        E_plus = {(1, j) for j in range(M, ell)} | {(2, j) for j in range(M, M + b)}
        E_minus = {(j, i) for (i, j) in E_plus}

    path_set = set(path)
    assert len(path_set) == K
    assert len(E_plus) == r and len(E_minus) == r
    assert path_set.isdisjoint(E_plus) and path_set.isdisjoint(E_minus) and E_plus.isdisjoint(E_minus)
    assert path_set | E_plus | E_minus == F

    row_len_F = Counter(c[0] for c in F)
    col_len_F = Counter(c[1] for c in F)

    if r >= 1:
        # Interior path positions p_5..p_{K-4} (0-based indices 4..K-5) have row and col block length == 2 in F.
        for idx in range(4, K - 4):
            cell = path[idx]
            assert row_len_F[cell[0]] == 2 and col_len_F[cell[1]] == 2, (
                f"Interior path cell p_{idx+1}={cell} has extended block at M={M}, r={r}"
            )
        # Only rows 1, 2 can have length > 2 in F; only cols 1, 2 can have length > 2 in F.
        assert all(row_len_F[i] <= 2 for i in row_len_F if i not in (1, 2))
        assert all(col_len_F[j] <= 2 for j in col_len_F if j not in (1, 2))
        # Every cell of E_+ lies in a column of length <= 2 in F (so pair letters lie in P + X_+).
        assert all(col_len_F[c[1]] <= 2 for c in E_plus)
        # Every cell of E_- lies in a row of length <= 2 in F (so pair letters lie in P + X_-).
        assert all(row_len_F[c[0]] <= 2 for c in E_minus)
        # Check exact boundary extension: p_1, p_2 in col 1 (extended by E_-); p_3, p_4 in col 2 (if b>=1).
        assert path[0][1] == 1 and path[1][1] == 1
        assert path[2][1] == 2 and path[3][1] == 2
        assert path[K - 4][0] == 2 and path[K - 3][0] == 2
        assert path[K - 2][0] == 1 and path[K - 1][0] == 1
    return path, row_len_F, col_len_F


def verify_prop13b_path_placement_and_pauli(lam, M, r, eps, d, q, shift_chosen_by=0):
    """Construct exact Prop 13(b) path placement at M >= 9, assert interior isolation, and verify
    nonzero Pauli-conjugated path contraction (-1)^t [Q B Q^{-1}]_{11} with N_1 = Q I Q^{-1} = I."""
    K = 2 * M - 1
    path, row_len_F, col_len_F = check_m_ge_9_lemma10_and_prop13_geometry(M, r, eps)
    # Run constructive Band subdiagram first to verify mu' subseteq lam and build pi.
    mu_p = construct_band_subdiagram(lam, K, r, eps, d, q)
    h = list(verify.conj(lam))
    w_lim = lam[0] - eps
    caps = [max(0, (h[i] - d) // 2) for i in range(min(q, len(h)))]
    rem_r = r
    t = 0
    for cap in caps:
        take = min(cap, rem_r)
        if take > 0:
            t += 1
            rem_r -= take
    assert rem_r == 0 and 1 <= t <= q

    unchosen = []
    rem_k = K - d * t
    for col_idx in range(t, w_lim):
        if rem_k == 0:
            break
        add = min(d, h[col_idx], rem_k)
        if add > 0:
            unchosen.append(add)
            rem_k -= add
    assert rem_k == 0 and sum(unchosen) == K - d * t >= 7 + d

    prefix = []
    prefix_len = 0
    split_idx = 0
    for idx, ch in enumerate(unchosen):
        prefix.append(ch)
        prefix_len += ch
        split_idx = idx + 1
        if prefix_len >= 4:
            break
    suffix = unchosen[split_idx:]
    assert 4 <= prefix_len <= 3 + d
    assert sum(suffix) >= 4

    ordered_cols = prefix + [d] * t + suffix
    assert sum(ordered_cols) == K
    # Chosen slots start at 1-based position (prefix_len + 1 + shift_chosen_by).
    chosen_start = prefix_len + shift_chosen_by  # 0-based index into path
    chosen_end = chosen_start + d * t
    assert 0 <= chosen_start and chosen_end <= K
    for idx in range(chosen_start, chosen_end):
        cell = path[idx]
        assert 4 <= idx <= K - 5, f"Chosen path slot p_{idx+1} outside interior p_5..p_{K-4}"
        assert row_len_F[cell[0]] == 2 and col_len_F[cell[1]] == 2, (
            f"Chosen path slot p_{idx+1}={cell} touches extended block"
        )

    # Exact Pauli matrix product B = prod_j A_{a_j, p_j} along path 1..K.
    B = [[1, 0], [0, 1]]
    pos = 1
    for a in ordered_cols:
        B = matmul2(B, _pauli_segment_matrix(a, pos))
        pos += a
    assert pos == K + 1
    det_B = B[0][0] * B[1][1] - B[0][1] * B[1][0]
    assert det_B != 0

    # Find an explicit Q in SL_2(Z) with [Q B Q^{-1}]_{11} != 0 (preserving N_1 = Q I Q^{-1} = I).
    found_Q = None
    val_11 = 0
    for Q in ([[1, 0], [0, 1]], [[1, 1], [0, 1]], [[1, 0], [1, 1]], [[1, 1], [1, 2]]):
        Qi = [[Q[1][1], -Q[0][1]], [-Q[1][0], Q[0][0]]]
        assert matmul2(Q, Qi) == [[1, 0], [0, 1]]
        QBQi = matmul2(matmul2(Q, B), Qi)
        if QBQi[0][0] != 0:
            found_Q = Q
            val_11 = QBQi[0][0]
            break
    assert found_Q is not None and val_11 != 0
    return mu_p, val_11, tuple(ordered_cols)


def _assert_verified_first_prime(line, n, mu, is_dump=False):
    """Assert C++ summary line certifies mu |- n on the first prime P1 (no silent P2 fallback)."""
    assert line.startswith(f"verified n={n} "), f"Unexpected verifier line at n={n}: {line}"
    kv = dict(tok.split("=", 1) for tok in line.split()[1:])
    assert int(kv["n"]) == n
    assert ast.literal_eval(kv["mu"]) == mu
    assert int(kv["p(n)"]) == verify.partition_count(n)
    assert int(kv["zeros_p1"]) == 0, f"First-prime P1 zeros detected at n={n}: {line}"
    assert int(kv["zeros_both"]) == 0
    exp_primes = 2 if is_dump else 1
    assert int(kv["primes_used"]) == exp_primes, f"Unexpected primes_used at n={n}: {line}"
    return kv


def _check_oriented_criteria_for_n(args):
    """Run C++ --dump on analytic mu_n and verify ORIENTED Band (Prop 13) and ORIENTED Balance
    (Prop 15 H_4 <= K sufficient condition and full Young-prefix P_A test) without transposing lambda
    against exact mod-P1/P2 Kronecker dumps."""
    bin_path, n, reverse_orientation = args
    M, r, eps = verify.canonical_params(n)
    K = 2 * M - 1
    mu = verify.analytic_witness_mu(n)
    mu_arg = ",".join(str(x) for x in mu)
    res = subprocess.run([str(bin_path), str(n), "--mu", mu_arg, "--dump"], capture_output=True, text=True)
    assert res.returncode == 0, f"Analytic witness failed at n={n}: {res.stderr.strip()}"

    lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
    _assert_verified_first_prime(lines[0], n, mu, is_dump=True)

    kron = {}
    for ln in lines[1:]:
        if ln.startswith("DUMP "):
            parts = ln.split()
            nu = tuple(int(x) for x in parts[1][1:-1].split(",") if x)
            kron[nu] = (int(parts[2]), int(parts[3]))
    assert len(kron) == verify.partition_count(n)

    A = verify.balance_multiset(M, r, eps) if (M >= 9 and r >= 1) else None
    band_ok = 0
    h4_ok = 0
    young_ok = 0
    zeros = 0
    zero_lams = []
    for lam, (r1, r2) in kron.items():
        tgt = verify.conj(lam) if reverse_orientation else lam
        tr1, tr2 = kron[tgt]
        nz = (tr1 != 0 or tr2 != 0)
        if not nz:
            zeros += 1
            zero_lams.append(lam)
        h = verify.conj(lam)
        if r == 0:
            b_hit = sum(lam[:4]) >= K + 4 * eps
        else:
            b_hit = verify.band_test_passes(lam, h, K, r, eps)
        if b_hit:
            band_ok += 1
            assert nz, f"Oriented Band violation at n={n}, lam={lam}"
        if A is not None:
            y_hit = verify.verify_young_covered(A, h)
            if sum(h[:4]) <= K:
                assert y_hit, f"H_4 <= K failed Young-prefix coverage at n={n}, lam={lam}"
                h4_ok += 1
            if y_hit:
                young_ok += 1
                assert nz, f"Oriented Balance violation at n={n}, lam={lam}"
    assert zeros >= 1, f"Expected >= 1 mod-(P1,P2)-zero target at n={n} so test is falsifiable"
    if not reverse_orientation and (M >= 9 or r == 0):
        # Confirm reversing orientation would genuinely trigger a violation on at least one zero target.
        flip_hits = 0
        for zlam in zero_lams:
            tlam = verify.conj(zlam)
            th = zlam
            b_hit = (sum(tlam[:4]) >= K + 4 * eps) if r == 0 else verify.band_test_passes(tlam, th, K, r, eps)
            bal_hit = (A is not None) and (sum(th[:4]) <= K or verify.verify_young_covered(A, th))
            if b_hit or bal_hit:
                flip_hits += 1
        assert flip_hits >= 1, f"Transpose of zero targets never hit Band/Balance at n={n}"
    return n, len(kron), zeros, band_ok, h4_ok, young_ok


def stress_specht_and_band():
    ryser_count = 0
    for M in range(4, 21):
        for r in range(0, M // 2 + 1):
            for eps in (1, 2):
                check_ryser_and_unmarked_prefix(M, r, eps)
                ryser_count += 1
    assert ryser_count == sum(2 * (M // 2 + 1) for M in range(4, 21)) == 230

    # Exact Lemma 10 initial-segment placement & Prop 13(b) F-decomposition at M = 9, 10, 11.
    geom_count = 0
    interior_count = 0
    distinct_geoms = set()
    distinct_interiors = set()
    for M in (9, 10, 11):
        for eps in (1, 2):
            for r in range(0, (M + 1 - eps) // 2 + 1):
                check_m_ge_9_lemma10_and_prop13_geometry(M, r, eps)
                geom_count += 1
                distinct_geoms.add((M, r))
                if r >= 1:
                    interior_count += 1
                    distinct_interiors.add((M, r))
    assert geom_count == 33 and len(distinct_geoms) == 17
    assert interior_count == 27 and len(distinct_interiors) == 14

    cvals = test_direct_tensor_contractions()
    assert cvals == {(4, 1): (576, 1), (5, 1): (2304, 1), (5, 2): (2304, -16)}

    # Constructive Band subdiagram, interior path isolation, and Pauli matrix product
    # across M in {9, 10, 11}, d in {1, 2, 3, 4}, r >= 1, eps in {1, 2}.
    band_samples = [
        ((20, 4, 4, 4, 4, 4, 4, 4, 2), 9, 2, 1, 1, 4),
        ((21, 4, 4, 4, 4, 4, 4, 4, 2), 9, 2, 2, 1, 4),
        ((11, 10, 6, 6, 6, 6, 5), 9, 2, 1, 2, 4),
        ((12, 10, 6, 6, 6, 6, 5), 9, 2, 2, 2, 4),
        ((9, 8, 7, 7, 7, 7, 5), 9, 2, 1, 3, 2),
        ((10, 8, 7, 7, 7, 7, 5), 9, 2, 2, 3, 2),
        ((9, 8, 8, 8, 6, 5, 3, 3), 9, 2, 1, 4, 1),
        ((10, 8, 8, 8, 6, 5, 3, 3), 9, 2, 2, 4, 1),
        ((13, 12, 10, 9, 7, 5, 4, 3), 10, 3, 2, 3, 3),
        ((15, 13, 11, 10, 8, 6, 5, 5), 11, 3, 1, 4, 2),
    ]
    assert len(band_samples) == 10
    distinct_paths = set()
    for lam, M_val, r_val, eps_val, d_val, q_val in band_samples:
        K_val = 2 * M_val - 1
        n_val = M_val * (M_val + 1) // 2 + 2 * r_val + eps_val
        assert sum(lam) == n_val, f"Sample partition sum {sum(lam)} != {n_val} for {(M_val, r_val, eps_val)}"
        assert q_val < lam[0] - eps_val
        mu_p, val_11, ord_cols = verify_prop13b_path_placement_and_pauli(lam, M_val, r_val, eps_val, d_val, q_val)
        assert sum(mu_p) == K_val + 2 * r_val + eps_val and val_11 != 0
        distinct_paths.add((M_val, r_val, ord_cols))
    assert len(distinct_paths) == 6

    print(
        f"specht and band stress verified: {ryser_count} Ryser triples (M=4..20), "
        f"{geom_count} M=9..11 Lemma-10/Prop-13 geometry calls ({len(distinct_geoms)} distinct (M,r) geometries; "
        f"{interior_count} r>=1 interior checks across {len(distinct_interiors)} distinct geometries), "
        "exact contractions r=0 (M=3: 12) and r=1 (M=4: 1, M=5 d=1: 1, M=5 d=2: -16), "
        f"{len(band_samples)} M=9..11 Pauli fixtures ({len(distinct_paths)} distinct path placements)"
    )


def pieri_failures(T, x):
    """Return all eta in H_4(T+x) having no nu in O_4(T) with eta/nu a horizontal x-strip."""
    Ntot = T + x
    bad = []
    for r1 in range((Ntot + 3) // 4, Ntot + 1):
        for r2 in range(0, min(r1, Ntot - r1) + 1):
            for r3 in range(0, min(r2, Ntot - r1 - r2) + 1):
                r4 = Ntot - r1 - r2 - r3
                if 0 <= r4 <= r3:
                    ok = False
                    for m1 in range(r2, r1 + 1):
                        for m2 in range(r3, r2 + 1):
                            if m1 + m2 > T:
                                break
                            for m3 in range(r4, r3 + 1):
                                m4 = T - m1 - m2 - m3
                                if 0 <= m4 <= r4 and not (m1 == m2 and m3 == m4):
                                    ok = True
                                    break
                            if ok:
                                break
                        if ok:
                            break
                    if not ok:
                        bad.append(tuple(v for v in (r1, r2, r3, r4) if v > 0))
    return bad


def pieri_constructive_check(T, x):
    """Verify the explicit vector-shift proof of O_4(T) + S^(x) >= H_4(T+x) for even T > 3x."""
    assert T % 2 == 0 and T > 3 * x
    Ntot = T + x
    checked = 0
    for r1 in range((Ntot + 3) // 4, Ntot + 1):
        for r2 in range(0, min(r1, Ntot - r1) + 1):
            for r3 in range(0, min(r2, Ntot - r1 - r2) + 1):
                r4 = Ntot - r1 - r2 - r3
                if 0 <= r4 <= r3:
                    checked += 1
                    c4 = r4
                    c3 = r3 - r4
                    c2 = r2 - r3
                    c1 = r1 - r2
                    assert c1 + c2 + c3 + c4 == r1 > x
                    if c1 + c3 == x:
                        # Constructive shift from (c1, 0, c3, 0): move 1 unit from {1, 3} to {2, 4}.
                        a = [c1, 0, c3, 0]
                        src = 0 if c1 > 0 else 2
                        dst = 1 if c2 > 0 else 3
                        assert c2 + c4 >= 1
                        a[src] -= 1
                        a[dst] += 1
                    else:
                        # Any greedy valid vector works since sum(a) = x != c1 + c3.
                        rem = x
                        a = [0, 0, 0, 0]
                        cs = [c1, c2, c3, c4]
                        for h in range(4):
                            take = min(cs[h], rem)
                            a[h] = take
                            rem -= take
                        assert rem == 0
                    # Check resulting column-height multiplicities have >= 1 odd-height column.
                    odd_cols = (a[3] + c3 - a[2]) + (a[1] + c1 - a[0])
                    assert odd_cols >= 1 and odd_cols % 2 == 0
    return checked


def stress_pieri_lemma():
    # Assert exact boundary failures outside hypotheses.
    assert pieri_failures(6, 3) == [(3, 3, 3)]
    assert pieri_failures(6, 4) == [(3, 3, 2, 2), (3, 3, 3, 1), (4, 3, 3)]
    assert pieri_failures(8, 4) == [(3, 3, 3, 3), (4, 4, 4)]
    assert pieri_failures(4, 2) == [(2, 2, 2)]

    # Exhaustively verify 0 failures for all even T in 10..36, x in {2, 3, 4},
    # and run the constructive proof for all even T in 14..36, x in {3, 4}.
    pairs_checked = 0
    shapes_constructive = 0
    for x in (2, 3, 4):
        for T in range(10, 38, 2):
            assert pieri_failures(T, x) == [], f"Unexpected Pieri failure at T={T}, x={x}"
            pairs_checked += 1
            if x in (3, 4) and T >= 14:
                shapes_constructive += pieri_constructive_check(T, x)

    assert pairs_checked == 42 and shapes_constructive == 7027
    print(
        f"pieri stress verified: {pairs_checked} (T,x) pairs (even T=10..36, x=2..4, 0 failures; "
        f"{shapes_constructive} constructive proofs for even T=14..36, x=3..4; boundary failures confirmed at (4,2), (6,3), (6,4), (8,4))"
    )


# ---------------------------------------------------------------------------
# 2. Independent Recomputation (ASan+UBSan, Q(sqrt(D)), enumerator, analytic witnesses)
# ---------------------------------------------------------------------------
def _run_custom_mu(args):
    bin_path, n, mu = args
    mu_arg = ",".join(str(x) for x in mu)
    res = subprocess.run([str(bin_path), str(n), "--mu", mu_arg], capture_output=True, text=True)
    assert res.returncode == 0, f"Analytic witness failed at n={n} mu={mu}: {res.stderr.strip()}"
    line = res.stdout.strip()
    _assert_verified_first_prime(line, n, mu)
    return n, line


def stress_independent_recomputation():
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        bin_san = verify.compile_cpp_verifier(tmp / "an_witness_search_san", sanitize=True)
        bin_opt = verify.compile_cpp_verifier(tmp / "an_witness_search_opt", sanitize=False)

        # (a) Cross-check all 672 Kronecker coefficients for n = 5..15 bitwise mod P1 & P2 under ASan+UBSan.
        total_kron = 0
        for n in range(5, 16):
            mu = verify.canonical_finite_witness(n)
            mu_arg = ",".join(str(x) for x in mu)
            res = subprocess.run(
                [str(bin_san), str(n), "--mu", mu_arg, "--dump"],
                capture_output=True,
                text=True,
            )
            assert res.returncode == 0, f"Sanitizer run failed at n={n}: {res.stderr}"
            lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
            assert lines[0].startswith(f"verified n={n} ")

            cpp_map = {}
            for ln in lines[1:]:
                if ln.startswith("DUMP "):
                    _, nu_s, r1, r2 = ln.split()
                    cpp_map[ast.literal_eval(nu_s)] = (int(r1), int(r2))

            parts, p2i, c_sizes, n_fact, table = build_sn_table(n)
            assert len(cpp_map) == len(parts)
            g_exact = kronecker_row_sn(table, c_sizes, n_fact, p2i[mu], p2i[mu])
            for i, nu in enumerate(parts):
                r1, r2 = cpp_map[nu]
                assert r1 == g_exact[i] % verify.P1
                assert r2 == g_exact[i] % verify.P2
            verify.check_kronecker_coverage(cpp_map, mu)
            total_kron += len(parts)
        assert total_kron == 672

        # (b) Exact Q(sqrt(D)) A_n character tables for n = 5..10 vs S_n Frobenius formula.
        expected_nsc_univ = {5: 2, 6: 2, 7: 5, 8: 5, 9: 7, 10: 11}
        total_an_pairs = 0
        for n in range(5, 11):
            _, an_irreps, inner_exact = build_exact_an_table(n)
            parts, p2i, c_sizes, n_fact, table = build_sn_table(n)
            univ_nsc = 0
            for tag_chi, vals_chi in an_irreps:
                if tag_chi[0] != "NSC":
                    continue
                mu = tag_chi[1]
                g_row = kronecker_row_sn(table, c_sizes, n_fact, p2i[mu], p2i[mu])
                sq_vals = [qmul(v, v) for v in vals_chi]
                direct_univ = True
                for tag_psi, vals_psi in an_irreps:
                    mult = inner_exact(sq_vals, vals_psi)
                    if tag_psi[0] == "NSC":
                        nu = tag_psi[1]
                        exp = g_row[p2i[nu]] + g_row[p2i[verify.conj(nu)]]
                    else:
                        lam = tag_psi[1]
                        exp = g_row[p2i[lam]]
                    assert mult == exp
                    if mult <= 0:
                        direct_univ = False
                    total_an_pairs += 1
                crit_univ = all(g_row[i] + g_row[p2i[verify.conj(parts[i])]] > 0 for i in range(len(parts)))
                assert direct_univ == crit_univ
                if direct_univ:
                    univ_nsc += 1
            assert univ_nsc == expected_nsc_univ[n]
        assert total_an_pairs == 985

        # (c) Verify the analytic theorem candidate mu_n = (L(M,r)_1 + eps, L(M,r)_2, ...) on n = 46..55,
        # AND directly test ORIENTED Band (Prop 13 at M = 9, n = 46..51, plus extra-range low-M checks at
        # M in {6, 7, 8}, n in {24, 31, 39, 40}) and ORIENTED Balance (Prop 15 at M = 9, r in {1, 2}, n = 48..51)
        # without transposing lam against exact mod-P1/P2 Kronecker dumps.
        workers = min(10, os.cpu_count() or 4)
        jobs = [(bin_opt, n, verify.analytic_witness_mu(n)) for n in range(55, 45, -1)]
        oriented_ns = [51, 50, 49, 48, 47, 46, 40, 39, 31, 24]
        oriented_jobs = [(bin_opt, n, False) for n in oriented_ns]
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
            fut_an = ex.map(_run_custom_mu, jobs)
            fut_or = ex.map(_check_oriented_criteria_for_n, oriented_jobs)
            an_res = list(fut_an)
            or_res = list(fut_or)
        assert len(an_res) == 10 and len(or_res) == len(oriented_ns)
        tot_band_m9 = sum(x[3] for x in or_res if x[0] >= 46)
        tot_band_low = sum(x[3] for x in or_res if x[0] < 46)
        tot_h4_or = sum(x[4] for x in or_res if x[0] >= 48)
        tot_young_or = sum(x[5] for x in or_res if x[0] >= 48)
        assert sum(x[4] for x in or_res if x[0] < 48) == 0
        assert sum(x[5] for x in or_res if x[0] < 48) == 0
        tot_zeros_or = sum(x[2] for x in or_res)
        tot_zeros_bal = sum(x[2] for x in or_res if x[0] >= 48)
        assert tot_band_m9 == 885426 and tot_band_low == 63550
        assert tot_h4_or == 14748 and tot_young_or == 508028
        assert tot_zeros_or == 18 and tot_zeros_bal == 8

    # (d) Independent check of diagonal-hook partition enumeration vs ordinary enumeration (n = 1..35).
    def diag_enum_unpruned(n):
        out = []

        def gen(a, b, left):
            k = len(a)
            if left == 0:
                rows, _ = verify.complete_from_diagonal_hooks(a, b)
                out.append(rows)
                return
            xmax = left if k == 0 else min(left, a[-1] - k)
            ymax_base = left if k == 0 else min(left, b[-1] - k)
            for x in range(1, xmax + 1):
                ymin = (left + x - 1) // x
                ymax = min(ymax_base, left + 1 - x)
                if k == 0:
                    ymax = min(ymax, x)
                for y in range(ymin, ymax + 1):
                    gen(a + [x + k], b + [y + k], left + 1 - x - y)

        gen([], [], n)
        return out

    enum_checked = 0
    for n in range(1, 36):
        d_list = diag_enum_unpruned(n)
        o_list = [p for p in ordinary_partitions(n) if p[0] >= len(p)]
        assert len(d_list) == len(set(d_list)) == len(o_list)
        assert set(d_list) == set(o_list)
        enum_checked += len(d_list)

    assert enum_checked == 43035

    # (e) Independent ordinary partition check of n = 47: 0 partitions with max(W_4, H_4) <= 24.
    count_47_all = 0
    count_47_bad = 0
    for p in ordinary_partitions(47):
        count_47_all += 1
        if sum(p[:4]) <= 24:
            c = verify.conj(p)
            if sum(c[:4]) <= 24:
                count_47_bad += 1
    assert count_47_all == 124754 and count_47_bad == 0

    print(
        f"independent recomputation verified: {total_kron} ASan+UBSan Kronecker residue pairs (1 witness/deg, n=5..15), "
        f"{total_an_pairs} exact class-dependent Q(sqrt(D)) nonsplit-input A_n multiplicities (n=5..10), 10 analytic witnesses (n=46..55, all mod P1), "
        f"oriented Band (M=9 n=46..51: {tot_band_m9} hits; extra-range M=6..8 n=24,31,39,40: {tot_band_low} hits), "
        f"oriented Balance (M=9 r=1..2 n=48..51: {tot_h4_or} H_4<=K hits, {tot_young_or} full Young-prefix P_A hits), "
        f"{tot_zeros_or} mod-(P1,P2)-zero targets across all 10 dumps ({tot_zeros_bal} in Balance degrees n=48..51; 0 violations), "
        f"{enum_checked} orientation-filtered diagonal-hook partitions (n=1..35), n=47 ordinary check ({count_47_all} parts, 0 bad)"
    )


# ---------------------------------------------------------------------------
# 3. Boundary and Excluded Cases (A_3, A_4, S_9 vs A_9, SC halves n=5..15)
# ---------------------------------------------------------------------------
def stress_boundary_and_excluded_cases():
    # n = 3 (A_3 = C_3, abelian): 0 universal irreps.
    _, irr3, ip3 = build_exact_an_table(3)
    univ3 = [
        tag for tag, vals in irr3
        if all(ip3([qmul(v, v) for v in vals], v2) > 0 for _, v2 in irr3)
    ]
    assert len(irr3) == 3 and len(univ3) == 0

    # n = 4 (A_4, non-simple): unique 3D irrep chi^{(3,1)}|_{A_4} IS universal; three 1D irreps fail.
    _, irr4, ip4 = build_exact_an_table(4)
    univ4 = [
        tag for tag, vals in irr4
        if all(ip4([qmul(v, v) for v in vals], v2) > 0 for _, v2 in irr4)
    ]
    assert len(irr4) == 4 and univ4 == [("NSC", (2, 1, 1))]  # min((3,1), (2,1,1)) = (2,1,1)
    # Verify exact decomposition chi^2 = 1 + omega + omega^2 + 2*chi.
    vals_3d = dict(irr4)[("NSC", (2, 1, 1))]
    sq_3d = [qmul(v, v) for v in vals_3d]
    mults4 = sorted(ip4(sq_3d, v2) for _, v2 in irr4)
    assert mults4 == [1, 1, 1, 2]

    # S_9 fails for ALL 30 partitions, whereas A_9 succeeds on 7 non-self-conjugate pairs.
    parts9, p2i9, cs9, nf9, tab9 = build_sn_table(9)
    assert len(parts9) == 30
    sn9_univ = [
        lam for i, lam in enumerate(parts9)
        if all(g > 0 for g in kronecker_row_sn(tab9, cs9, nf9, i, i))
    ]
    assert len(sn9_univ) == 0

    # Self-conjugate split halves chi^{lam, +-} for n = 5..15 (exact arithmetic).
    sc_counts = {}
    for n in range(5, 16):
        parts, p2i, cs, nf, tab = build_sn_table(n)
        sc_univ = 0
        for i, lam in enumerate(parts):
            if lam != verify.conj(lam):
                continue
            h = diag_hooks(lam)
            eps_sgn = -1 if ((n - len(h)) // 2) % 2 == 1 else 1
            if eps_sgn == -1:
                continue  # non-real half: <chi^2, 1> = 0
            hi = p2i[h]
            g_row = kronecker_row_sn(tab, cs, nf, i, i)
            ok = True
            for j, nu in enumerate(parts):
                g = g_row[j]
                if nu != verify.conj(nu):
                    val = g + tab[j][hi]
                    assert val % 2 == 0
                    if val <= 0:
                        ok = False
                        break
                elif nu != lam:
                    val = g + tab[j][hi]
                    assert val % 4 == 0
                    if val <= 0:
                        ok = False
                        break
                else:
                    assert (g + 3) % 4 == 0 and (g - 1) % 4 == 0
                    if g - 1 <= 0:
                        ok = False
                        break
            if ok:
                sc_univ += 2
        sc_counts[n] = sc_univ

        # Cross-check SC halves against exact Q(sqrt(D)) table for n <= 10.
        if n <= 10:
            _, irr_an, ip_an = build_exact_an_table(n)
            direct_sc = sum(
                1 for tag, vals in irr_an
                if tag[0] == "SC" and all(ip_an([qmul(v, v) for v in vals], v2) > 0 for _, v2 in irr_an)
            )
            assert direct_sc == sc_univ

    assert sc_counts == {5: 0, 6: 2, 7: 0, 8: 0, 9: 0, 10: 4, 11: 2, 12: 0, 13: 0, 14: 6, 15: 4}
    zero_sc = [n for n, c in sc_counts.items() if c == 0]
    assert zero_sc == [5, 7, 8, 9, 12, 13]

    print(
        "boundary cases verified: A_3 (0 universal), A_4 (1 universal 3D irrep, mults [1,1,1,2]), "
        "S_9 (0/30 universal) vs A_9 (7 NSC pairs universal), SC halves fail at n in [5, 7, 8, 9, 12, 13]"
    )


# ---------------------------------------------------------------------------
# 4. Adversarial Mutations (22 checks) + -O Refusal
# ---------------------------------------------------------------------------
def stress_mutations():
    with tempfile.TemporaryDirectory() as tmpdir:
        bin_path = verify.compile_cpp_verifier(Path(tmpdir) / "an_witness_search", sanitize=False)

        def run_cpp_expect_ok(*args):
            r = subprocess.run([str(bin_path), *args], capture_output=True, text=True)
            assert r.returncode == 0, r.stderr.strip()

        # M1: Reject self-conjugate partition mu = (3, 2, 1) at n = 6 in A_n mode.
        must_fail(
            "self-conjugate mu=(3,2,1) at n=6",
            lambda: run_cpp_expect_ok("6", "--mu", "3,2,1"),
            expected_substr="Rejected self-conjugate partition",
        )

        # M2: Reject non-universal non-self-conjugate partition mu = (6, 1) at n = 7.
        must_fail(
            "non-universal mu=(6,1) at n=7",
            lambda: run_cpp_expect_ok("7", "--mu", "6,1"),
            expected_substr="Rejected n=7 mu=(6,1)",
        )

        # M3: Reject wrong partition sum (4, 2) for n = 7.
        must_fail(
            "wrong sum mu=(4,2) for n=7",
            lambda: run_cpp_expect_ok("7", "--mu", "4,2"),
            expected_substr="Invalid partition (sum 6 != n=7)",
        )

        # M4: Reject non-decreasing parts (2, 4) for n = 6.
        must_fail(
            "non-decreasing mu=(2,4) for n=6",
            lambda: run_cpp_expect_ok("6", "--mu", "2,4"),
            expected_substr="parts must be positive and weakly decreasing",
        )

        # M5: Reject A_9 universal witness (6, 2, 1) under the stricter S_9 criterion (--sn).
        must_fail(
            "A_9 witness under S_9 --sn mode",
            lambda: run_cpp_expect_ok("9", "--mu", "6,2,1", "--sn"),
            expected_substr="Rejected n=9 mu=(6,2,1)",
        )

        # M6: Reject corrupted Kronecker dump with a self-conjugate target zeroed out.
        r = subprocess.run([str(bin_path), "5", "--mu", "4,1", "--dump"], capture_output=True, text=True)
        assert r.returncode == 0
        dump5 = {}
        for ln in r.stdout.splitlines()[1:]:
            if ln.startswith("DUMP "):
                _, nu_s, r1, r2 = ln.split()
                dump5[ast.literal_eval(nu_s)] = (int(r1), int(r2))
        verify.check_kronecker_coverage(dump5, (4, 1))
        bad_sc = dict(dump5)
        bad_sc[(3, 1, 1)] = (0, 0)
        must_fail(
            "zeroed self-conjugate constituent (3,1,1)",
            lambda: verify.check_kronecker_coverage(bad_sc, (4, 1)),
            expected_substr="Uncovered constituent nu=(3, 1, 1)",
        )

        # M7: Reject corrupted Kronecker dump with both members of a conjugate pair zeroed out.
        bad_pair = dict(dump5)
        bad_pair[(4, 1)] = (0, 0)
        bad_pair[(2, 1, 1, 1)] = (0, 0)
        must_fail(
            "zeroed conjugate pair {(4,1), (2,1,1,1)}",
            lambda: verify.check_kronecker_coverage(bad_pair, (4, 1)),
            expected_substr="Uncovered constituent nu=",
        )

        # M8: Reject self-conjugate witness passed to Python Kronecker coverage checker.
        must_fail(
            "self-conjugate mu=(3,1,1) in Python checker",
            lambda: verify.check_kronecker_coverage(dump5, (3, 1, 1)),
            expected_substr="Self-conjugate witness rejected",
        )

        # M21: Reject incomplete Kronecker dump with self-conjugate partition (3,1,1) deleted.
        bad_drop = dict(dump5)
        del bad_drop[(3, 1, 1)]
        must_fail(
            "dropped self-conjugate partition (3,1,1) from dump",
            lambda: verify.check_kronecker_coverage(bad_drop, (4, 1)),
            expected_substr="Incomplete Kronecker table",
        )

        # M22: Reject silent second-prime fallback (zeros_p1 > 0, primes_used = 2).
        fake_fallback = "verified n=5 p(n)=7 mu=(4,1) mode=A_n zeros_p1=1 zeros_both=0 primes_used=2"
        must_fail(
            "silent P2 fallback with zeros_p1=1, primes_used=2",
            lambda: _assert_verified_first_prime(fake_fallback, 5, (4, 1)),
            expected_substr="First-prime P1 zeros detected",
        )

        # M19: Reject reversed-orientation Band claim on n = 22 (M = 6, r = 0, eps = 1),
        # confirming the oriented Kronecker check genuinely falsifies reversed orientation.
        must_fail(
            "reversed-orientation Band on n=22",
            lambda: _check_oriented_criteria_for_n((bin_path, 22, True)),
            expected_substr="Oriented Band violation",
        )

    # M9: Reject weakened Balance bound H_4 <= K + 1 at M = 9, r = 3, eps = 1 (n = 52).
    must_fail(
        "weakened Balance bound H_4 <= K+1 at M=9,r=3,eps=1",
        lambda: verify.verify_balance_h4_bound(9, 3, 1, K_bound=18),
        expected_substr="P_A(",
    )

    # M10: Reject corrupted Balance multiset (drop one part -> sum != n).
    A_corrupt = verify.balance_multiset(10, 2, 1)[:-1]
    must_fail(
        "dropped part in Balance multiset",
        lambda: verify.verify_balance_h4_bound(10, 2, 1, A=A_corrupt),
        expected_substr="Multiset sum mismatch",
    )

    # M11: Reject Balance multiset violating max(A) <= M while preserving sum(A) == n and len(A) >= 2M - 4.
    A_over_M = sorted(verify.balance_multiset(9, 1, 1), reverse=True)
    delta_over = (9 + 1) - A_over_M[0]
    assert delta_over >= 1
    A_over_M[0] += delta_over
    rem_d = delta_over
    for idx_a in range(1, len(A_over_M)):
        while rem_d > 0 and A_over_M[idx_a] >= 2:
            A_over_M[idx_a] -= 1
            rem_d -= 1
    assert rem_d == 0 and sum(A_over_M) == 48 and len(A_over_M) >= 2 * 9 - 4 and max(A_over_M) == 10
    must_fail(
        "Balance multiset violating max(A)<=M (sum and length preserved)",
        lambda: verify.verify_balance_h4_bound(9, 1, 1, A=A_over_M),
        expected_substr="max(A)=10 > M=9",
    )

    # M12: Reject Band construction on a 51-box partition (M=9, r=2, eps=2) when only W_4 >= K
    # (without the +eps*d singleton margin): W_4 = 20 < K + 4*eps = 25 while capacity >= r = 2 holds.
    lam12 = (5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1)
    assert sum(lam12) == 51
    must_fail(
        "Band missing +eps*d margin (51-box partition, W_4=20 < K+4*eps=25)",
        lambda: construct_band_subdiagram(lam12, K=17, r=2, eps=2, d=4, q=1),
        expected_substr="Band row-sum margin failed",
    )

    # M13: Confirm 256-state dichotomy genuinely rejects boundary degree n = 52 (M = 9, r = 3, eps = 1).
    def assert_52_dichotomy():
        ok, _ = verify.check_256_state_dichotomy(9, 3, 1)
        assert ok, "256-state dichotomy failed at n=52"
    must_fail(
        "256-state dichotomy at uncovered boundary n=52",
        assert_52_dichotomy,
        expected_substr="256-state dichotomy failed",
    )

    # M14: Reject dropped degree from boundary closure cover n = 46..66.
    must_fail(
        "dropped degree n=55 from boundary cover",
        lambda: verify.verify_boundary_closure([n for n in range(46, 67) if n != 55]),
        expected_substr="Boundary cover must include all 21 degrees",
    )

    # M15: Reject weakened Balance multiset on the 53 exact-Young boundary partitions at n = 55.
    A55_bad = verify.balance_multiset(9, 4, 2)
    A55_bad = [A55_bad[0] + A55_bad[1]] + A55_bad[2:]
    must_fail(
        "weakened Young multiset at boundary n=55",
        lambda: verify.verify_boundary_closure(A_override={55: A55_bad}),
        expected_substr="Uncovered partition at n=55",
    )

    # M16: Reject false eps = 2 monotonicity assumption (explicit counterexample hook).
    def false_eps2_monotonicity():
        M, K, eps = 11, 21, 2
        n = 70  # M=11, r=1, eps=2
        lam = (K + 2,) + (1,) * (n - K - 2)  # hook: W_1 = K+2 >= K+2*1, yet W_2 = K+3 < K+2*2!
        assert sum(lam) == n
        W1 = lam[0]
        W2 = lam[0] + lam[1]
        assert W1 >= K + eps * 1
        assert W2 >= K + eps * 2, f"eps=2 monotonicity failed: W_2={W2} < {K + eps * 2}"
    must_fail(
        "false eps=2 monotonicity on hook (K+2, 1^{n-K-2})",
        false_eps2_monotonicity,
        expected_substr="eps=2 monotonicity failed",
    )

    # M17: Reject corrupted marked alphabet (marking letter 1 breaks Ryser forcing & singletons).
    must_fail(
        "marking letter 1 in Ryser alphabet",
        lambda: check_ryser_and_unmarked_prefix(6, 1, 1, marked_override={1, 3, 4, 5}),
        expected_substr="Letters 1 and 2 must remain unmarked",
    )

    # M18: Reject corrupted dual flag with [N_1]_{11} = 0 (N_1 = T breaks singleton invariance).
    must_fail(
        "corrupted dual flag N_1 = T ([N_1]_{11} = 0)",
        lambda: test_direct_tensor_contractions(override_N1=[[0, 1], [1, 0]]),
        expected_substr="Expected exact contraction 12",
    )

    # M20: Reject Prop 13(b) placement pushing a chosen column into exterior slot p_4 at M = 9.
    must_fail(
        "Prop 13(b) chosen column placed at exterior slot p_4 (M=9)",
        lambda: verify_prop13b_path_placement_and_pauli((11, 10, 6, 6, 6, 6, 5), 9, 2, 1, 2, 4, shift_chosen_by=-1),
        expected_substr="outside interior p_5..",
    )

    # Optimized Python (-O) refusal on BOTH verify.py and stress.py.
    for script in ("verify.py", "stress.py"):
        r = subprocess.run(
            [sys.executable, "-O", str(HERE / script)],
            capture_output=True,
            text=True,
            timeout=15,
        )
        assert r.returncode != 0 and "Verification requires assertions" in r.stderr, (
            f"python3 -O {script} was not refused: rc={r.returncode}, stderr={r.stderr!r}"
        )

    assert MUTATIONS == 22
    print(f"mutations and -O refusal verified: {MUTATIONS} adversarial mutations rejected, 2 optimized invocations refused")


def main():
    stress_specht_and_band()
    stress_pieri_lemma()
    stress_independent_recomputation()
    stress_boundary_and_excluded_cases()
    stress_mutations()
    print(f"all stress checks completed: {MUTATIONS} mutations rejected, 0 failures")


if __name__ == "__main__":
    main()
