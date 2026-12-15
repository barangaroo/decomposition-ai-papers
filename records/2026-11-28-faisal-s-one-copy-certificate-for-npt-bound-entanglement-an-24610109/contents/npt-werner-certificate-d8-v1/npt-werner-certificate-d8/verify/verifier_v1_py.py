#!/usr/bin/env python3
"""
Clean-Room Verifier V1 (Pure Python int & Fraction — Zero Inexact Arithmetic)
Campaign: F2 (Horodecki NPT Bound Entanglement, arXiv:2611.34921) & T-09 (OpenAI Sep 27, 2026)

Certifies from first principles using ONLY exact Python integers and rational Fractions:
  [Suite 1] F2 Gate-0: Faisal arXiv:2611.34921 Theorem 1 (d = 8, alpha = -3/23) across all 5 full
            U(8) weight blocks (sizes 1, 3, 6, 22, 42) of J+Q, J-Q, Q^{Gamma_in} via exact rational
            LDL^T pivot factorization, plus all 262,144 entries of (J - Q)(|u> x I) = 0.
  [Suite 2] F2 Breakthrough #1: Sharper d = 8 NPT bound-entangled Werner witness
            rho_{20/151} = (151 I - 20 SWAP)/9504 (alpha = -20/151 < -3/23), expanding the certified
            NPT bound-entangled Werner interval [-20/151, -1/8) by +37.1% across all 5 full U(8) blocks
            (1, 3, 6, 22, 42) and all 262,144 entries of (3d).
  [Suite 3] F2 Breakthrough #2: Exact continuous rational SDP dual Farkas impossibility proof for
            ALL local dimensions D in {3, 4, 5, 6, 7} over the entire continuous CP/NPT domain
            a_1 in [1, D], certifying that d = 8 is the sharp minimum local dimension of the
            U(d)-covariant 1-copy (L, M, Q) framework.
  [Suite 4] T-09 Breakthrough: Explicit trace-preserving PPT channel Theta_17 : M_17 -> M_17 whose
            square Theta_17 o Theta_17 is not entanglement breaking (beating OpenAI Theorem 1.3 from
            d = 21 down to d = 17), certified via exact rational LDL^T on 289x289 Choi matrices,
            exact trace-preservation Tr_B J(Theta_17) = I_17, exact 10,000-entry corner composition
            identity, and exact 3-prime (p = 41, 131, 139) modular S_20 Galois certificate.
  [Suite 5] Adversarial Tamper Suite: Confirms every verification predicate strictly rejects
            corrupted certificates across all suites.
"""
from __future__ import annotations

import itertools
import json
import os
import sys
import time
from fractions import Fraction


PERMS_S4: list[tuple[int, int, int, int]] = list(itertools.permutations(range(4)))

FAISAL_M_INT: list[int] = [
    88, 77, 16, 24, 24, 16, 380, 40,
    -288, 128, -525, 760, -288, -525,
    884, -876, 612, -756, 128, 760,
    -876, 2060, -756, -172,
]

OPENAI_PENCIL_M: list[list[list[int]]] = [
    [[6, 0, 0, 0], [0, 6, 0, 0], [0, 0, 6, 0], [0, 0, 0, 6], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[-12, 0, 0, 0], [0, -6, 0, 0], [0, 0, 6, 0], [0, 0, 0, 12], [-6, 0, 6, 6], [-6, -6, 6, 0]],
    [[0, 6, -2, 0], [6, 6, 0, 2], [-2, 0, 10, 0], [0, 2, 0, 24], [0, 0, 0, 6], [0, -6, 6, -6]],
    [[0, 0, -4, -3], [0, -2, -3, -4], [-4, -3, 11, 6], [-3, -4, 6, 25], [6, 6, 0, 0], [0, -6, 6, 6]],
]


def exact_ldlt_psd(mat: list[list[Fraction]], require_strict_pd: bool = False) -> tuple[bool, int]:
    """
    Zero-inexactness symmetric rational LDL^T factorization with complete diagonal pivoting.
    Certifies mat == mat^T and mat >= 0 (or > 0 if require_strict_pd is True) over Q.
    """
    n = len(mat)
    a = [[Fraction(x) for x in row] for row in mat]
    for i in range(n):
        if len(a[i]) != n:
            return False, -1
        for j in range(i + 1, n):
            if a[i][j] != a[j][i]:
                return False, -1

    used = [False] * n
    rank = 0
    for _ in range(n):
        piv = -1
        for i in range(n):
            if not used[i]:
                if a[i][i] < 0:
                    return False, rank
                if a[i][i] > 0 and piv == -1:
                    piv = i
        if piv == -1:
            if require_strict_pd:
                return False, rank
            for i in range(n):
                if not used[i]:
                    for j in range(n):
                        if not used[j] and a[i][j] != 0:
                            return False, rank
            return True, rank
        used[piv] = True
        rank += 1
        d_piv = a[piv][piv]
        for i in range(n):
            if not used[i] and a[i][piv] != 0:
                fac = a[i][piv] / d_piv
                for j in range(i, n):
                    if not used[j]:
                        v = a[i][j] - fac * a[piv][j]
                        a[i][j] = v
                        a[j][i] = v
    return (not require_strict_pd or rank == n), rank


def verify_d8_s4_certificate(
    a1: int, c1: int, a2: int, b2: int, denom: int, m_int: list[int]
) -> tuple[bool, str]:
    """
    Certify a d=8 U(8)-covariant (L, M, Q) witness across:
      1. CP of L and M, NPT of output Werner state,
      2. Q == Q^T,
      3. Exact rational LDL^T PSD on all 5 representative full U(8) blocks (sizes 1, 3, 6, 22, 42)
         of J+Q, J-Q, and Q^{Gamma_in},
      4. All 4096 * 64 = 262,144 entries of (J - Q)(|u> x I) == 0.
    """
    if len(m_int) != 24 or denom <= 0:
        return False, "invalid m_int length or denom"
    # 1. Check CP of L(X) = a1 Tr(X)I + c1 X^T and M(X) = a2 Tr(X)I + b2 X on C^8
    if a1 - c1 < 0 or a1 + c1 < 0:
        return False, "L is not CP"
    if a2 < 0 or a2 + 8 * b2 < 0:
        return False, "M is not CP"
    c_i = 8 * a1 * a2 + a1 * b2 + c1 * a2
    c_f = c1 * b2
    if c_i + 8 * c_f >= 0:
        return False, "output Werner state is not NPT"

    # 2. Check symmetry m_pi == m_{pi^{-1}}
    perm_idx = {p: idx for idx, p in enumerate(PERMS_S4)}
    for idx, pi in enumerate(PERMS_S4):
        inv_idx = perm_idx[tuple(pi.index(s) for s in range(4))]
        if m_int[idx] != m_int[inv_idx]:
            return False, f"Q != Q^T at perm {idx}"

    # 3. Partition all 8^4 = 4096 states by U(8) phase weights for J+-Q and Q^{Gin}
    blocks_j: dict[tuple[int, ...], list[tuple[int, int, int, int]]] = {}
    blocks_q: dict[tuple[int, ...], list[tuple[int, int, int, int]]] = {}
    for r in itertools.product(range(8), repeat=4):
        wj = [0] * 8
        wj[r[1]] += 1; wj[r[0]] -= 1; wj[r[2]] -= 1; wj[r[3]] -= 1
        blocks_j.setdefault(tuple(wj), []).append(r)
        wq = [0] * 8
        wq[r[0]] += 1; wq[r[1]] -= 1; wq[r[2]] -= 1; wq[r[3]] -= 1
        blocks_q.setdefault(tuple(wq), []).append(r)

    counts_j: dict[int, int] = {}
    rep_j: dict[int, list[tuple[int, int, int, int]]] = {}
    for bas in blocks_j.values():
        sz = len(bas)
        counts_j[sz] = counts_j.get(sz, 0) + 1
        if sz not in rep_j:
            rep_j[sz] = bas
    expected_counts = {1: 56, 3: 336, 6: 280, 22: 8, 42: 28}
    if counts_j != expected_counts or sum(sz * cnt for sz, cnt in counts_j.items()) != 4096:
        return False, f"unexpected block partition {counts_j}"

    rep_q: dict[int, list[tuple[int, int, int, int]]] = {}
    for bas in blocks_q.values():
        sz = len(bas)
        if sz not in rep_q:
            rep_q[sz] = bas

    def j_entry(r: tuple[int, int, int, int], c: tuple[int, int, int, int]) -> int:
        jl = (a1 if (r[0] == c[0] and r[2] == c[2]) else 0) + (c1 if (r[0] == c[2] and r[2] == c[0]) else 0)
        if jl == 0:
            return 0
        jm = (a2 if (r[1] == c[1] and r[3] == c[3]) else 0) + (b2 if (r[1] == r[3] and c[1] == c[3]) else 0)
        return jl * jm

    def q_num_entry(r: tuple[int, int, int, int], c: tuple[int, int, int, int], gin: bool) -> int:
        if not gin:
            rp = (r[0], c[1], r[2], r[3]); cp = (c[0], r[1], c[2], c[3])
        else:
            rp = (c[0], r[1], r[2], r[3]); cp = (r[0], c[1], c[2], c[3])
        tot = 0
        for pidx, pi in enumerate(PERMS_S4):
            if rp[0] == cp[pi[0]] and rp[1] == cp[pi[1]] and rp[2] == cp[pi[2]] and rp[3] == cp[pi[3]]:
                tot += m_int[pidx]
        return tot

    # Multiply J+-Q and Q^{Gin} by denom > 0 so every matrix entry is an exact integer (converted to Fraction for LDL^T)
    for sz in (1, 3, 6, 22, 42):
        bas = rep_j[sz]
        mat_plus: list[list[Fraction]] = []
        mat_minus: list[list[Fraction]] = []
        for r in bas:
            row_p: list[Fraction] = []
            row_m: list[Fraction] = []
            for c in bas:
                jv = denom * j_entry(r, c)
                qv = q_num_entry(r, c, False)
                row_p.append(Fraction(jv + qv))
                row_m.append(Fraction(jv - qv))
            mat_plus.append(row_p)
            mat_minus.append(row_m)
        ok_p, _ = exact_ldlt_psd(mat_plus)
        if not ok_p:
            return False, f"J+Q failed exact LDL^T on block size {sz}"
        ok_m, _ = exact_ldlt_psd(mat_minus)
        if not ok_m:
            return False, f"J-Q failed exact LDL^T on block size {sz}"

        bas_q = rep_q[sz]
        mat_qg = [[Fraction(q_num_entry(r, c, True)) for c in bas_q] for r in bas_q]
        ok_q, _ = exact_ldlt_psd(mat_qg)
        if not ok_q:
            return False, f"Q^Gin failed exact LDL^T on block size {sz}"

    # 4. Full 262,144-entry verification of (J - Q)(|u> x I) == 0 on all (C^8)^4 x (C^8)^2!
    # Exploit S_8 permutation covariance? NO — check ALL 4096 x 64 = 262,144 entries directly in exact int!
    # Precompute index lookup for fast exact evaluation across all 262,144 entries:
    for r0 in range(8):
        for r1 in range(8):
            for r2 in range(8):
                for r3 in range(8):
                    r = (r0, r1, r2, r3)
                    for k2 in range(8):
                        for l2 in range(8):
                            # Sum_{t=0}^7 (denom * J_{r, (t,t,k2,l2)} - (denom*Q)_{r, (t,t,k2,l2)})
                            j_sum = 0
                            # J_{r, (t,t,k2,l2)}:
                            # jl != 0 only for t == r0 (if r2 == k2: +a1) or t == k2 (if r0 == r2? Wait: r0==k2 and r2==t -> t==r2: +c1)!
                            if r2 == k2:
                                t = r0
                                jm = (a2 if (r1 == t and r3 == l2) else 0) + (b2 if (r1 == r3 and t == l2) else 0)
                                j_sum += a1 * jm
                            if r0 == k2:
                                t = r2
                                jm = (a2 if (r1 == t and r3 == l2) else 0) + (b2 if (r1 == r3 and t == l2) else 0)
                                j_sum += c1 * jm

                            q_sum = 0
                            for pidx, pi in enumerate(PERMS_S4):
                                mv = m_int[pidx]
                                if mv == 0:
                                    continue
                                for t in range(8):
                                    rp = (r0, t, r2, r3)
                                    cp = (t, r1, k2, l2)
                                    if rp[0] == cp[pi[0]] and rp[1] == cp[pi[1]] and rp[2] == cp[pi[2]] and rp[3] == cp[pi[3]]:
                                        q_sum += mv
                            if denom * j_sum != q_sum:
                                return False, f"(3d) nonzero at r={r}, out=({k2},{l2})"

    return True, "certified"


def build_pure_int_irrep_blocks_v1(D: int):
    def build_mode(mode: str):
        def elem_b(pi: tuple[int, int, int, int], r: tuple[int, ...], c: tuple[int, ...]) -> int:
            if mode == "J":
                rp = (r[0], c[1], r[2], r[3]); cp = (c[0], r[1], c[2], c[3])
            else:
                rp = (c[0], r[1], r[2], r[3]); cp = (r[0], c[1], c[2], c[3])
            return 1 if (rp[0] == cp[pi[0]] and rp[1] == cp[pi[1]] and rp[2] == cp[pi[2]] and rp[3] == cp[pi[3]]) else 0

        blocks_out = []
        if D >= 4:
            bas6 = [r for r in itertools.product(range(4), repeat=4)
                    if (r[1] if mode == "J" else r[0]) == 1 and sorted([r[0] if mode == "J" else r[1], r[2], r[3]]) == [0, 2, 3]]
            blocks_out.append(("fix6", bas6, [[[elem_b(pi, r, c) for c in bas6] for r in bas6] for pi in PERMS_S4], None))
        if D >= 3:
            bas3 = [r for r in itertools.product(range(3), repeat=4)
                    if (r[1] if mode == "J" else r[0]) == 1 and sorted([r[0] if mode == "J" else r[1], r[2], r[3]]) == [0, 0, 2]]
            blocks_out.append(("fix3", bas3, [[[elem_b(pi, r, c) for c in bas3] for r in bas3] for pi in PERMS_S4], None))
        bas1 = [(0, 1, 0, 0)] if mode == "J" else [(1, 0, 0, 0)]
        blocks_out.append(("fix1", bas1, [[[elem_b(pi, r, c) for c in bas1] for r in bas1] for pi in PERMS_S4], None))

        if D >= 2:
            fixed_states = [r for r in itertools.product([0, 1], repeat=4)
                            if ([r[0], r[2], r[3]] if mode == "J" else [r[1], r[2], r[3]]).count(0) - (1 if (r[1] if mode == "J" else r[0]) == 0 else 0) == 1
                            and ([r[0], r[2], r[3]] if mode == "J" else [r[1], r[2], r[3]]).count(1) - (1 if (r[1] if mode == "J" else r[0]) == 1 else 0) == 1]
            t2_pats = [r for r in itertools.product([0, 1, 2], repeat=4)
                       if (r[1] if mode == "J" else r[0]) == 2 and sorted([r[0] if mode == "J" else r[1], r[2], r[3]]) == [0, 1, 2]]
            nf = len(fixed_states)
            nt = len(t2_pats) if D >= 3 else 0
            sz_triv = nf + nt
            m_other = D - 2
            mats_triv = []
            for pi in PERMS_S4:
                m_mat = [[0] * sz_triv for _ in range(sz_triv)]
                for i, r in enumerate(fixed_states):
                    for j, c in enumerate(fixed_states):
                        m_mat[i][j] = elem_b(pi, r, c)
                if m_other >= 1:
                    for i, r in enumerate(fixed_states):
                        for j, c2 in enumerate(t2_pats):
                            m_mat[i][nf + j] = m_other * elem_b(pi, r, c2)
                            m_mat[nf + j][i] = m_other * elem_b(pi, c2, r)
                    for i, r2 in enumerate(t2_pats):
                        for j, c2 in enumerate(t2_pats):
                            c3 = tuple(3 if x == 2 else x for x in c2)
                            m_mat[nf + i][nf + j] = m_other * (elem_b(pi, r2, c2) + (m_other - 1) * elem_b(pi, r2, c3))
                mats_triv.append(m_mat)
            blocks_out.append(("J2_dist_triv", (fixed_states, t2_pats, m_other), mats_triv, "dist_triv"))

            if m_other >= 2:
                mats_std = [[[elem_b(pi, r2, c2) - elem_b(pi, r2, tuple(3 if x == 2 else x for x in c2))
                              for c2 in t2_pats] for r2 in t2_pats] for pi in PERMS_S4]
                blocks_out.append(("J2_dist_std", t2_pats, mats_std, "dist_std"))

        fixed_eq = [(0, 0, 0, 0)]
        t1_pats = [r for r in itertools.product([0, 1], repeat=4)
                   if (r[1] if mode == "J" else r[0]) == 1 and sorted([r[0] if mode == "J" else r[1], r[2], r[3]]) == [0, 0, 1]]
        m_eq = D - 1
        sz_eq_triv = 1 + len(t1_pats)
        mats_eq_triv = []
        for pi in PERMS_S4:
            m_mat = [[0] * sz_eq_triv for _ in range(sz_eq_triv)]
            m_mat[0][0] = elem_b(pi, (0, 0, 0, 0), (0, 0, 0, 0))
            for j, c1p in enumerate(t1_pats):
                m_mat[0][1 + j] = m_eq * elem_b(pi, (0, 0, 0, 0), c1p)
                m_mat[1 + j][0] = m_eq * elem_b(pi, c1p, (0, 0, 0, 0))
            for i, r1 in enumerate(t1_pats):
                for j, c1p in enumerate(t1_pats):
                    c2 = tuple(2 if x == 1 else x for x in c1p)
                    m_mat[1 + i][1 + j] = m_eq * (elem_b(pi, r1, c1p) + (m_eq - 1) * elem_b(pi, r1, c2))
            mats_eq_triv.append(m_mat)
        blocks_out.append(("J2_eq_triv", (fixed_eq, t1_pats, m_eq), mats_eq_triv, "eq_triv"))

        if m_eq >= 2:
            mats_eq_std = [[[elem_b(pi, r1, c1p) - elem_b(pi, r1, tuple(2 if x == 1 else x for x in c1p))
                             for c1p in t1_pats] for r1 in t1_pats] for pi in PERMS_S4]
            blocks_out.append(("J2_eq_std", t1_pats, mats_eq_std, "eq_std"))

        return blocks_out

    return build_mode("J"), build_mode("Q")


def build_pure_int_j_mats_v1(D: int, j_blks_int, a1: int, c1: int, a2: int, b2: int):
    def j_elem(r: tuple[int, ...], c: tuple[int, ...]) -> int:
        jl = (a1 if (r[0] == c[0] and r[2] == c[2]) else 0) + (c1 if (r[0] == c[2] and r[2] == c[0]) else 0)
        if jl == 0:
            return 0
        jm = (a2 if (r[1] == c[1] and r[3] == c[3]) else 0) + (b2 if (r[1] == r[3] and c[1] == c[3]) else 0)
        return jl * jm

    out = []
    for _, info, bmats, kind in j_blks_int:
        sz = len(bmats[0])
        m_mat = [[0] * sz for _ in range(sz)]
        if kind is None:
            for i, r in enumerate(info):
                for j, c in enumerate(info):
                    m_mat[i][j] = j_elem(r, c)
        elif kind == "dist_triv":
            fixed_states, t2_pats, m_other = info
            nf = len(fixed_states)
            for i, r in enumerate(fixed_states):
                for j, c in enumerate(fixed_states):
                    m_mat[i][j] = j_elem(r, c)
            if m_other >= 1:
                for i, r in enumerate(fixed_states):
                    for j, c2 in enumerate(t2_pats):
                        m_mat[i][nf + j] = m_other * j_elem(r, c2)
                        m_mat[nf + j][i] = m_other * j_elem(c2, r)
                for i, r2 in enumerate(t2_pats):
                    for j, c2 in enumerate(t2_pats):
                        c3 = tuple(3 if x == 2 else x for x in c2)
                        m_mat[nf + i][nf + j] = m_other * (j_elem(r2, c2) + (m_other - 1) * j_elem(r2, c3))
        elif kind == "dist_std":
            for i, r2 in enumerate(info):
                for j, c2 in enumerate(info):
                    c3 = tuple(3 if x == 2 else x for x in c2)
                    m_mat[i][j] = j_elem(r2, c2) - j_elem(r2, c3)
        elif kind == "eq_triv":
            _, t1_pats, m_eq = info
            m_mat[0][0] = j_elem((0, 0, 0, 0), (0, 0, 0, 0))
            for j, c1p in enumerate(t1_pats):
                m_mat[0][1 + j] = m_eq * j_elem((0, 0, 0, 0), c1p)
                m_mat[1 + j][0] = m_eq * j_elem(c1p, (0, 0, 0, 0))
            for i, r1 in enumerate(t1_pats):
                for j, c1p in enumerate(t1_pats):
                    c2 = tuple(2 if x == 1 else x for x in c1p)
                    m_mat[1 + i][1 + j] = m_eq * (j_elem(r1, c1p) + (m_eq - 1) * j_elem(r1, c2))
        elif kind == "eq_std":
            for i, r1 in enumerate(info):
                for j, c1p in enumerate(info):
                    c2 = tuple(2 if x == 1 else x for x in c1p)
                    m_mat[i][j] = j_elem(r1, c1p) - j_elem(r1, c2)
        out.append(m_mat)
    return out


def verify_single_farkas_interval(cert: dict) -> tuple[bool, str, Fraction]:
    """
    Recomputes the entire rational primal system from scratch for (D, a_lo, a_hi) and verifies
    the dual Farkas matrices Y_k >= 0 yield exact zero gradient and strictly negative constant.
    """
    D = int(cert["D"])
    a_lo = Fraction(cert["a_lo"][0], cert["a_lo"][1])
    a_hi = Fraction(cert["a_hi"][0], cert["a_hi"][1])
    if not (Fraction(1) <= a_lo < a_hi <= Fraction(D)):
        return False, "invalid interval bounds", Fraction(0)

    b_hi = (Fraction(D) - a_lo) / (Fraction(D) * a_lo - Fraction(1))
    j_int, q_int = build_pure_int_irrep_blocks_v1(D)
    j_const = build_pure_int_j_mats_v1(D, j_int, 0, -1, 0, 1)
    j_a1 = build_pure_int_j_mats_v1(D, j_int, 1, 0, 0, 1)
    j_a2 = build_pure_int_j_mats_v1(D, j_int, 0, -1, 1, 0)
    j_p = build_pure_int_j_mats_v1(D, j_int, 1, 0, 1, 0)

    cap = min(D, 4)
    test_r = list(itertools.product(range(cap), repeat=4))

    def rhs_3d_int(a1v: int, c1v: int, a2v: int, b2v: int) -> list[int]:
        def je(r: tuple[int, ...], c: tuple[int, ...]) -> int:
            jl = (a1v if (r[0] == c[0] and r[2] == c[2]) else 0) + (c1v if (r[0] == c[2] and r[2] == c[0]) else 0)
            jm = (a2v if (r[1] == c[1] and r[3] == c[3]) else 0) + (b2v if (r[1] == r[3] and c[1] == c[3]) else 0)
            return jl * jm
        out = []
        for r in test_r:
            for k2 in range(cap):
                for l2 in range(cap):
                    v = sum(je(r, (t, t, k2, l2)) for t in range(cap))
                    if D > cap:
                        v += (D - cap) * je(r, (cap, cap, k2, l2))
                    out.append(v)
        return out

    r_const = rhs_3d_int(0, -1, 0, 1)
    r_a1 = rhs_3d_int(1, 0, 0, 1)
    r_a2 = rhs_3d_int(0, -1, 1, 0)
    r_p = rhs_3d_int(1, 0, 1, 0)

    # Recompute RREF of Q=Q^T and (3d) from scratch!
    rows_eq: list[list[Fraction]] = []
    b_eq: list[Fraction] = []
    perm_idx = {p: idx for idx, p in enumerate(PERMS_S4)}
    for idx, pi in enumerate(PERMS_S4):
        inv_idx = perm_idx[tuple(pi.index(s) for s in range(4))]
        if idx < inv_idx:
            row = [Fraction(0)] * 27
            row[3 + idx] = Fraction(1); row[3 + inv_idx] = Fraction(-1)
            rows_eq.append(row); b_eq.append(Fraction(0))

    rc_list = [(r, k2, l2) for r in test_r for k2 in range(cap) for l2 in range(cap)]
    for eq_i, (r, k2, l2) in enumerate(rc_list):
        row = [Fraction(0)] * 27
        row[0] = Fraction(-r_a1[eq_i]); row[1] = Fraction(-r_a2[eq_i]); row[2] = Fraction(-r_p[eq_i])
        for pidx, pi in enumerate(PERMS_S4):
            cnt = 0
            for t in range(cap):
                rp = (r[0], t, r[2], r[3]); cp = (t, r[1], k2, l2)
                if rp[0] == cp[pi[0]] and rp[1] == cp[pi[1]] and rp[2] == cp[pi[2]] and rp[3] == cp[pi[3]]:
                    cnt += 1
            if D > cap:
                rp = (r[0], cap, r[2], r[3]); cp = (cap, r[1], k2, l2)
                if rp[0] == cp[pi[0]] and rp[1] == cp[pi[1]] and rp[2] == cp[pi[2]] and rp[3] == cp[pi[3]]:
                    cnt += D - cap
            row[3 + pidx] = Fraction(cnt)
        rows_eq.append(row); b_eq.append(Fraction(r_const[eq_i]))

    aug = [r[:] + [b] for r, b in zip(rows_eq, b_eq)]
    piv_cols: list[int] = []
    cur_r = 0
    for col in range(27):
        piv = next((r for r in range(cur_r, len(aug)) if aug[r][col] != 0), None)
        if piv is None:
            continue
        aug[cur_r], aug[piv] = aug[piv], aug[cur_r]
        pv = aug[cur_r][col]
        aug[cur_r] = [x / pv for x in aug[cur_r]]
        for r in range(len(aug)):
            if r != cur_r and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[cur_r][c] for c in range(28)]
        piv_cols.append(col)
        cur_r += 1
    free_cols = [c for c in range(27) if c not in piv_cols]
    d_free = len(free_cols)

    x0_rat = [Fraction(0)] * 27
    for r_i, pc in enumerate(piv_cols):
        x0_rat[pc] = aug[r_i][27]
    n_rat: list[list[Fraction]] = []
    for fc in free_cols:
        vec = [Fraction(0)] * 27
        vec[fc] = Fraction(1)
        for r_i, pc in enumerate(piv_cols):
            vec[pc] = -aug[r_i][fc]
        n_rat.append(vec)

    g_const = [-a_lo, a_hi, Fraction(0), Fraction(D), Fraction(0), Fraction(0), a_hi * b_hi, -a_lo * b_hi]
    g_mat = [[Fraction(0)] * 27 for _ in range(8)]
    g_mat[0][0] = Fraction(1)
    g_mat[1][0] = Fraction(-1)
    g_mat[2][1] = Fraction(1)
    g_mat[3][0] = Fraction(-1); g_mat[3][1] = Fraction(1); g_mat[3][2] = Fraction(-D)
    g_mat[4][1] = -a_lo; g_mat[4][2] = Fraction(1)
    g_mat[5][1] = a_hi; g_mat[5][2] = Fraction(-1)
    g_mat[6][0] = -b_hi; g_mat[6][1] = -a_hi; g_mat[6][2] = Fraction(1)
    g_mat[7][0] = b_hi; g_mat[7][1] = a_lo; g_mat[7][2] = Fraction(-1)

    rat_blocks: list[tuple[str, list[list[Fraction]], list[list[list[Fraction]]]]] = []
    for r_i in range(8):
        c0 = g_const[r_i] + sum(g_mat[r_i][j] * x0_rat[j] for j in range(27))
        bs = [[[sum(g_mat[r_i][j] * n_rat[u][j] for j in range(27))]] for u in range(d_free)]
        rat_blocks.append((f"g{r_i}", [[c0]], bs))

    for b_idx, (bname, _, bm, _) in enumerate(j_int):
        sz = len(bm[0])
        def eval_jq(x_vec: list[Fraction], is_x0: bool, sign_q: int) -> list[list[Fraction]]:
            return [[(Fraction(j_const[b_idx][i][j]) if is_x0 else Fraction(0))
                     + x_vec[0] * j_a1[b_idx][i][j] + x_vec[1] * j_a2[b_idx][i][j] + x_vec[2] * j_p[b_idx][i][j]
                     + sign_q * sum(x_vec[3 + p] * bm[p][i][j] for p in range(24))
                     for j in range(sz)] for i in range(sz)]
        rat_blocks.append((f"JpQ_{bname}", eval_jq(x0_rat, True, +1), [eval_jq(n_rat[u], False, +1) for u in range(d_free)]))
        rat_blocks.append((f"JmQ_{bname}", eval_jq(x0_rat, True, -1), [eval_jq(n_rat[u], False, -1) for u in range(d_free)]))

    for bname, _, bm, _ in q_int:
        sz = len(bm[0])
        cq = [[sum(x0_rat[3 + p] * bm[p][i][j] for p in range(24)) for j in range(sz)] for i in range(sz)]
        bq = [[[sum(n_rat[u][3 + p] * bm[p][i][j] for p in range(24)) for j in range(sz)] for i in range(sz)] for u in range(d_free)]
        rat_blocks.append((f"QG_{bname}", cq, bq))

    ys_json = cert["Ys"]
    if len(ys_json) != len(rat_blocks):
        return False, "block count mismatch", Fraction(0)

    c_total = Fraction(0)
    grad_z = [Fraction(0)] * d_free
    for (y_name, y_raw), (bname, cr, bs) in zip(ys_json, rat_blocks):
        if y_name != bname:
            return False, f"block name mismatch {y_name} != {bname}", Fraction(0)
        sz = len(cr)
        if len(y_raw) != sz:
            return False, f"size mismatch on {bname}", Fraction(0)
        ymat = [[Fraction(entry[0], entry[1]) for entry in row] for row in y_raw]
        ok_psd, _ = exact_ldlt_psd(ymat, require_strict_pd=True)
        if not ok_psd:
            return False, f"dual block {bname} is not PSD/PD", Fraction(0)
        for i in range(sz):
            for j in range(sz):
                yij = ymat[i][j]
                c_total += yij * cr[i][j]
                for u in range(d_free):
                    grad_z[u] += yij * bs[u][i][j]

    for u in range(d_free):
        if grad_z[u] != 0:
            return False, f"dual gradient nonzero at u={u}: {grad_z[u]}", c_total
    if c_total >= 0:
        return False, f"Farkas constant not strictly negative: {c_total}", c_total
    return True, "certified", c_total


def verify_t09_d17_channel_and_s20(
    pencil_m: list[list[list[int]]], f1_tamper: Fraction = Fraction(0), a2_tamper: int = 0
) -> tuple[bool, str]:
    """
    Certifies T-09 d=17 pure-rational & d=16 gauge-filtered trace-preserving PPT^2 non-EB channels:
      1. Block symmetry M_i^T M_j == M_j^T M_i and M_0^T M_0 == 36 I_4.
      2. 3-prime (p = 41, 131, 139) modular S_20 Galois certificate proving ran(Z_tilde)
         contains zero nonzero product vectors.
      3. Full 289x289 exact rational Choi matrix J(Theta_17) and J(T_17 o Theta_17):
         - Exact trace preservation Tr_B J(Theta_17) == I_17,
         - Exact CP and PPT via rational LDL^T on all nonzero principal blocks (60, 60, 10, 6, 1)
           and exact zero check on all remaining entries,
         - Direct 17x17 superoperator self-composition verifying all 10,000 entries of the
           10x10 upper-left corner equal c_1 c_2 Z_tilde != 0.
      4. Exact rational LDL^T strict positive definiteness (rank 6 and rank 10) of
         A_2 = Psi_2^dag(I_10) > 0 and A_1_tilde = Psi_1^dag(A_2) > 0, certifying the
         flag-free d=16 trace-preserving PPT^2 non-EB channel Theta_16 : M_16 -> M_16.
    """
    # 1. Pencil symmetry & positive definite point e_0
    for i in range(4):
        for j in range(i + 1, 4):
            for a in range(4):
                for b in range(4):
                    lhs = sum(pencil_m[i][r][a] * pencil_m[j][r][b] for r in range(6))
                    rhs = sum(pencil_m[j][r][a] * pencil_m[i][r][b] for r in range(6))
                    if lhs != rhs:
                        return False, f"pencil asymmetry at ({i},{j},{a},{b})"
    for a in range(4):
        for b in range(4):
            v0 = sum(pencil_m[0][r][a] * pencil_m[0][r][b] for r in range(6))
            if v0 != (36 if a == b else 0):
                return False, "M_0^T M_0 != 36 I_4"

    # 2. Exact 3-prime modular S_20 Galois certificate
    mons = [(a, b, d - a - b) for d in range(5) for a in range(d + 1) for b in range(d - a + 1)]
    mon_idx = {u: i for i, u in enumerate(mons)}
    eps = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    r_minors: list[list[int]] = []
    for rows in itertools.combinations(range(6), 4):
        coeff = [0] * 35
        for perm in itertools.permutations(range(4)):
            inv = sum(perm[i] > perm[j] for i in range(4) for j in range(i + 1, 4))
            sg = -1 if (inv % 2 == 1) else 1
            poly_d: dict[tuple[int, int, int], int] = {(0, 0, 0): sg}
            for r_row, c_col in zip(rows, perm):
                nxt: dict[tuple[int, int, int], int] = {}
                for k in range(4):
                    mv = pencil_m[k][r_row][c_col]
                    if mv:
                        ek = eps[k]
                        for u, val in poly_d.items():
                            tu = (u[0] + ek[0], u[1] + ek[1], u[2] + ek[2])
                            nxt[tu] = nxt.get(tu, 0) + val * mv
                poly_d = nxt
            for u, val in poly_d.items():
                coeff[mon_idx[u]] += val
        r_minors.append(coeff)

    def poly_trim(f: list[int]) -> list[int]:
        while f and f[-1] == 0:
            f.pop()
        return f

    def poly_sub(f: list[int], g: list[int], p: int) -> list[int]:
        h = f[:] + [0] * max(0, len(g) - len(f))
        for idx_i, x in enumerate(g):
            h[idx_i] = (h[idx_i] - x) % p
        return poly_trim(h)

    def poly_mul(f: list[int], g: list[int], p: int) -> list[int]:
        if not f or not g:
            return []
        h = [0] * (len(f) + len(g) - 1)
        for i_f, x in enumerate(f):
            for j_g, y in enumerate(g):
                h[i_f + j_g] = (h[i_f + j_g] + x * y) % p
        return poly_trim(h)

    def poly_rem(f: list[int], g: list[int], p: int) -> list[int]:
        h = f[:]
        inv_lc = pow(g[-1], p - 2, p)
        while len(h) >= len(g):
            shift = len(h) - len(g)
            lead = (h[-1] * inv_lc) % p
            for j_g, y in enumerate(g):
                h[shift + j_g] = (h[shift + j_g] - lead * y) % p
            poly_trim(h)
        return h

    def poly_gcd(f: list[int], g: list[int], p: int) -> list[int]:
        while g:
            f, g = g, poly_rem(f, g, p)
        return f

    def poly_pth(u: list[int], f: list[int], p: int) -> list[int]:
        n = p
        a = u[:]
        b = [1]
        while n > 0:
            if n % 2 == 1:
                b = poly_rem(poly_mul(b, a, p), f, p)
            a = poly_rem(poly_mul(a, a, p), f, p)
            n //= 2
        return b

    expected_mod = {
        41: (40, [0] * 19 + [20]),
        131: (23, [1, 3] * 8 + [18, 3, 1, 3]),
        139: (9, [1] * 18 + [20, 1]),
    }
    for p, (exp_det, exp_degs) in expected_mod.items():
        b_mod = [[v % p for v in row] for row in r_minors]
        det_h = 1
        for i in range(15):
            piv = next((j for j in range(i, 15) if b_mod[j][20 + i] != 0), -1)
            if piv == -1:
                return False, f"H singular mod {p}"
            if piv != i:
                b_mod[i], b_mod[piv] = b_mod[piv], b_mod[i]
                det_h = (-det_h) % p
            cv = b_mod[i][20 + i]
            det_h = (det_h * cv) % p
            inv_c = pow(cv, p - 2, p)
            b_mod[i] = [(x * inv_c) % p for x in b_mod[i]]
            for j in range(15):
                if j != i and b_mod[j][20 + i] != 0:
                    cj = b_mod[j][20 + i]
                    b_mod[j] = [(x - cj * y) % p for x, y in zip(b_mod[j], b_mod[i])]
        if det_h != exp_det:
            return False, f"det H mod {p} mismatch: {det_h} != {exp_det}"
        t_mult = [[0] * 20 for _ in range(20)]
        for j, u in enumerate(mons[:20]):
            k_idx = mon_idx[(u[0] + 1, u[1], u[2])]
            if k_idx < 20:
                t_mult[k_idx][j] = 1
            else:
                for i in range(20):
                    t_mult[i][j] = (-b_mod[k_idx - 20][i]) % p
        power = [[1 if i == j else 0 for j in range(20)] for i in range(20)]
        c_char = [1]
        tr_list = [0]
        for k_step in range(1, 21):
            t_T = list(zip(*t_mult))
            power = [[sum(x * y for x, y in zip(row, col)) % p for col in t_T] for row in power]
            tr_list.append(sum(power[i][i] for i in range(20)) % p)
            c_char.append((-pow(k_step, p - 2, p) * sum(c_char[i] * tr_list[k_step - i] for i in range(k_step))) % p)
        f_low = c_char[::-1]
        z_pol = [0, 1]
        u_pol = z_pol[:]
        degs = []
        for _ in range(20):
            u_pol = poly_pth(u_pol, f_low, p)
            degs.append(len(poly_gcd(f_low, poly_sub(u_pol, z_pol, p), p)) - 1)
        if degs != exp_degs:
            return False, f"gcd degrees mismatch at p={p}: {degs}"

    # 3. Build Psi_1 : M_10 -> M_6, Psi_2 : M_6 -> M_10, Z_tilde, and Theta_17 : M_17 -> M_17
    qs = [[[pencil_m[i][r][a] for i in range(4)] for a in range(4)] for r in range(6)]
    sym_pairs = [(i, j) for i in range(4) for j in range(i, 4)]
    asym_pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    k_mat = [[0] * 6 for _ in range(6)]
    for p_idx, (i, j) in enumerate(asym_pairs):
        k_c, l_c = [x for x in range(4) if x not in (i, j)]
        perm4 = [i, j, k_c, l_c]
        inv = sum(perm4[u] > perm4[v] for u in range(4) for v in range(u + 1, 4))
        k_mat[asym_pairs.index((k_c, l_c))][p_idx] = -1 if (inv % 2 == 1) else 1

    s_kraus = []
    for r in range(6):
        for s in range(6):
            qu = [[0] * 10 for _ in range(16)]
            for a in range(4):
                for b in range(4):
                    row16 = a * 4 + b
                    for col10, (i, j) in enumerate(sym_pairs):
                        if i == j:
                            qu[row16][col10] = qs[r][a][i] * qs[s][b][i]
                        else:
                            qu[row16][col10] = qs[r][a][i] * qs[s][b][j] + qs[r][a][j] * qs[s][b][i]
            srs = [[qu[k_c * 4 + l_c][col10] - qu[l_c * 4 + k_c][col10] for col10 in range(10)] for (k_c, l_c) in asym_pairs]
            s_kraus.append(srs)

    j_s = [[0] * 60 for _ in range(60)]
    for srs in s_kraus:
        v = [srs[k][i] for i in range(10) for k in range(6)]
        for u1 in range(60):
            if v[u1]:
                vu = v[u1]
                for u2 in range(60):
                    j_s[u1][u2] += vu * v[u2]

    j_psi1 = [[0] * 60 for _ in range(60)]
    for i in range(10):
        for k in range(6):
            for j in range(10):
                for l in range(6):
                    j_psi1[i * 6 + k][j * 6 + l] = j_s[j * 6 + k][i * 6 + l]

    j_psi2 = [[0] * 60 for _ in range(60)]
    for k in range(6):
        for l in range(6):
            for a in range(6):
                if k_mat[l][a] == 0:
                    continue
                for b in range(6):
                    if k_mat[k][b] == 0:
                        continue
                    sgn = k_mat[l][a] * k_mat[k][b]
                    for srs in s_kraus:
                        for p in range(10):
                            if srs[a][p] == 0:
                                continue
                            sp = sgn * srs[a][p]
                            for q in range(10):
                                j_psi2[k * 10 + p][l * 10 + q] += sp * srs[b][q]

    z_tilde = [[0] * 100 for _ in range(100)]
    for i in range(10):
        for j in range(10):
            for k in range(6):
                for l in range(6):
                    v1 = j_psi1[i * 6 + k][j * 6 + l]
                    if v1 == 0:
                        continue
                    for p in range(10):
                        for q in range(10):
                            z_tilde[i * 10 + p][j * 10 + q] += v1 * j_psi2[k * 10 + p][l * 10 + q]

    if z_tilde[0][0] != 40310784 or sum(z_tilde[u][u] for u in range(100)) != 1381419987480:
        return False, "Z_tilde positive entry / trace check failed"

    a1_mat = [[sum(j_psi1[i * 6 + k][j * 6 + k] for k in range(6)) for j in range(10)] for i in range(10)]
    a2_mat = [[sum(j_psi2[k * 10 + p][l * 10 + p] for p in range(10)) for l in range(6)] for k in range(6)]
    if a2_tamper != 0:
        a2_mat[0][0] += a2_tamper
    ok_a2, rk_a2 = exact_ldlt_psd([[Fraction(x) for x in row] for row in a2_mat], require_strict_pd=True)
    if not ok_a2 or rk_a2 != 6:
        return False, "A_2 is not strictly positive definite (rank 6)"
    a1_tilde = [
        [sum(a2_mat[l][k] * j_psi1[i * 6 + k][j * 6 + l] for k in range(6) for l in range(6)) for j in range(10)]
        for i in range(10)
    ]
    ok_a1t, rk_a1t = exact_ldlt_psd([[Fraction(x) for x in row] for row in a1_tilde], require_strict_pd=True)
    if not ok_a1t or rk_a1t != 10:
        return False, "A_1_tilde = Psi_1^dag(A_2) is not strictly positive definite (rank 10)"
    tr_a1 = sum(a1_mat[i][i] for i in range(10))
    tr_a2 = sum(a2_mat[k][k] for k in range(6))
    c1_ch = Fraction(1, 1 + tr_a1)
    c2_ch = Fraction(1, 1 + tr_a2)
    f1_mat = [[(Fraction(1) if i == j else Fraction(0)) - c1_ch * a1_mat[i][j] for j in range(10)] for i in range(10)]
    f2_mat = [[(Fraction(1) if k == l else Fraction(0)) - c2_ch * a2_mat[k][l] for l in range(6)] for k in range(6)]
    f1_mat[0][0] += f1_tamper

    # Assemble FULL 289 x 289 Choi matrix J(Theta_17) on C^17 x C^17!
    # Basis of C^17: 0..9 = C^10_0, 10..15 = C^6_1, 16 = e_star
    j_theta = [[Fraction(0)] * 289 for _ in range(289)]
    # Moving branch 1: c1 * W_1 Psi_1(X_{00}) W_1^* -> inputs i, j in 0..9, outputs 10+k, 10+l (k,l in 0..5)
    for i in range(10):
        for j in range(10):
            for k in range(6):
                for l in range(6):
                    j_theta[i * 17 + (10 + k)][j * 17 + (10 + l)] += c1_ch * j_psi1[i * 6 + k][j * 6 + l]
    # Moving branch 2: c2 * W_0 Psi_2(X_{11}) W_0^* -> inputs 10+k, 10+l (k,l in 0..5), outputs p, q in 0..9
    for k in range(6):
        for l in range(6):
            for p in range(10):
                for q in range(10):
                    j_theta[(10 + k) * 17 + p][(10 + l) * 17 + q] += c2_ch * j_psi2[k * 10 + p][l * 10 + q]
    # Flag branches: Tr(F1 E_{ij}) P_star = F1[j][i] P_star, Tr(F2 E_{kl}) P_star = F2[l][k] P_star, and P_star
    for i in range(10):
        for j in range(10):
            j_theta[i * 17 + 16][j * 17 + 16] += f1_mat[j][i]
    for k in range(6):
        for l in range(6):
            j_theta[(10 + k) * 17 + 16][(10 + l) * 17 + 16] += f2_mat[l][k]
    j_theta[16 * 17 + 16][16 * 17 + 16] += Fraction(1)

    # Check exact trace preservation: Tr_B J(Theta_17) == I_17 across all 17 x 17 = 289 entries!
    for alpha in range(17):
        for beta in range(17):
            tr_b = sum(j_theta[alpha * 17 + out][beta * 17 + out] for out in range(17))
            if tr_b != (Fraction(1) if alpha == beta else Fraction(0)):
                return False, f"Theta_17 not trace preserving at ({alpha},{beta}): {tr_b}"

    # Build output partial transpose J(T_17 o Theta_17) (289 x 289)
    j_theta_pt = [[Fraction(0)] * 289 for _ in range(289)]
    for a_in in range(17):
        for b_in in range(17):
            for a_out in range(17):
                for b_out in range(17):
                    j_theta_pt[a_in * 17 + a_out][b_in * 17 + b_out] = j_theta[a_in * 17 + b_out][b_in * 17 + a_out]

    # Certify PSD of BOTH 289x289 matrices J(Theta_17) and J(T_17 o Theta_17) via exact block decomposition + LDL^T!
    idx_b1 = [i * 17 + (10 + k) for i in range(10) for k in range(6)]
    idx_b2 = [(10 + k) * 17 + p for k in range(6) for p in range(10)]
    idx_f1 = [i * 17 + 16 for i in range(10)]
    idx_f2 = [(10 + k) * 17 + 16 for k in range(6)]
    idx_fs = [16 * 17 + 16]
    all_blocks = [idx_b1, idx_b2, idx_f1, idx_f2, idx_fs]
    active_set = {u for blk in all_blocks for u in blk}
    in_same_blk = {(u, v) for blk in all_blocks for u in blk for v in blk}

    for label, big_m in [("J(Theta_17)", j_theta), ("J(T_17 o Theta_17)", j_theta_pt)]:
        for r_u in range(289):
            for c_v in range(289):
                if (r_u, c_v) not in in_same_blk and big_m[r_u][c_v] != 0:
                    return False, f"{label} has unexpected off-block entry at ({r_u},{c_v})"
        for blk in all_blocks:
            sub = [[big_m[u][v] for v in blk] for u in blk]
            ok_sub, _ = exact_ldlt_psd(sub)
            if not ok_sub:
                return False, f"{label} failed exact LDL^T on block len {len(blk)}"
    _ = active_set

    # Compose J(Theta_17 o Theta_17) on the 10 x 10 corner (inputs i, j in 0..9, outputs p, q in 0..9)
    # directly by summing over ALL intermediate indices gamma, delta in 0..16!
    scale_c = c1_ch * c2_ch
    for i in range(10):
        for j in range(10):
            for p in range(10):
                for q in range(10):
                    val_sq = Fraction(0)
                    for gam in range(17):
                        for delt in range(17):
                            v1 = j_theta[i * 17 + gam][j * 17 + delt]
                            if v1 != 0:
                                val_sq += v1 * j_theta[gam * 17 + p][delt * 17 + q]
                    if val_sq != scale_c * z_tilde[i * 10 + p][j * 10 + q]:
                        return False, f"corner mismatch at ({i},{p},{j},{q})"

    return True, "certified"


def main() -> int:
    t_start_ns = time.monotonic_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "..", "data", "exact_certificates_f2.json")
    with open(cert_path, "r", encoding="utf-8") as fh:
        bundle = json.load(fh)

    print("==========================================================================")
    print("VERIFIER V1 (Python Pure int/Fraction — Zero Inexact Arithmetic)")
    print("==========================================================================")

    # Suite 1: F2 Gate-0 (Faisal arXiv:2611.34921, d=8, alpha = -3/23)
    ok1, msg1 = verify_d8_s4_certificate(5, -3, 18, 37, 40, FAISAL_M_INT)
    assert ok1, f"Suite 1 FAILED: {msg1}"
    print("[PASS] Suite 1 (F2 Gate-0): Faisal d=8 Werner alpha=-3/23 certified (5 full U(8) blocks + 262,144 (3d) entries).")

    # Suite 2: F2 Breakthrough #1 (Sharper d=8 witness, alpha = -20/151 < -3/23)
    sw = bundle["d8_sharp_witness"]
    assert Fraction(-20, 151) < Fraction(-3, 23), "alpha comparison failed"
    ok2, msg2 = verify_d8_s4_certificate(
        int(sw["a1"]), int(sw["c1"]), int(sw["a2"]), int(sw["b2"]), int(sw["denom"]), [int(x) for x in sw["m_int"]]
    )
    assert ok2, f"Suite 2 FAILED: {msg2}"
    print("[PASS] Suite 2 (F2 Sharp d=8): rho_{20/151} (alpha=-20/151 < -3/23) certified across all 5 full U(8) blocks + 262,144 (3d) entries.")

    # Suite 3: F2 Breakthrough #2 (Exact continuous Farkas impossibility for all D in {3,4,5,6,7})
    certs_by_d: dict[int, list[dict]] = {}
    for c_item in bundle["farkas_d3_to_d7"]:
        certs_by_d.setdefault(int(c_item["D"]), []).append(c_item)
    assert sorted(certs_by_d.keys()) == [3, 4, 5, 6, 7], "missing D in {3..7}"
    total_ivs = 0
    for d_val in [3, 4, 5, 6, 7]:
        ivs = sorted(certs_by_d[d_val], key=lambda item: Fraction(item["a_lo"][0], item["a_lo"][1]))
        assert Fraction(ivs[0]["a_lo"][0], ivs[0]["a_lo"][1]) == Fraction(1), f"D={d_val} does not start at 1"
        assert Fraction(ivs[-1]["a_hi"][0], ivs[-1]["a_hi"][1]) == Fraction(d_val), f"D={d_val} does not end at {d_val}"
        for idx_iv in range(len(ivs) - 1):
            hi_cur = Fraction(ivs[idx_iv]["a_hi"][0], ivs[idx_iv]["a_hi"][1])
            lo_nxt = Fraction(ivs[idx_iv + 1]["a_lo"][0], ivs[idx_iv + 1]["a_lo"][1])
            assert hi_cur == lo_nxt, f"gap at D={d_val} between {hi_cur} and {lo_nxt}"
        for item in ivs:
            ok_f, msg_f, c_tot = verify_single_farkas_interval(item)
            assert ok_f, f"Suite 3 FAILED at D={d_val}: {msg_f}"
            assert c_tot == Fraction(item["c_exact"][0], item["c_exact"][1]), "c_exact mismatch"
            total_ivs += 1
    print(f"[PASS] Suite 3 (F2 d<=7 Impossibility): All {total_ivs} continuous McCormick-SDP Farkas duals for D=3..7 certified (exact grad=0, c<0).")

    # Suite 4: T-09 Breakthrough (d=17 pure-rational & d=16 gauge-filtered trace-preserving PPT^2 non-EB channels)
    ok4, msg4 = verify_t09_d17_channel_and_s20(OPENAI_PENCIL_M)
    assert ok4, f"Suite 4 FAILED: {msg4}"
    print("[PASS] Suite 4 (T-09 d=17 & d=16 Channels): Theta_17 CP/PPT/TP/corner, Theta_16 strict-PD gauge filters, & 3-prime S_20 Galois certified.")

    # Suite 5: Mandatory Adversarial Tamper Tests
    # Tamper 5a: Corrupt Faisal m_0 (88 -> 40) -> must fail Q^Gin PSD
    bad_m1 = FAISAL_M_INT[:]
    bad_m1[0] = 40
    t_ok1, _ = verify_d8_s4_certificate(5, -3, 18, 37, 40, bad_m1)
    assert not t_ok1, "Tamper 5a failed to reject corrupted Q^Gin!"

    # Tamper 5b: Corrupt Faisal involution m_6 (380 -> 381) -> must fail (3d)
    bad_m2 = FAISAL_M_INT[:]
    bad_m2[6] += 1
    t_ok2, _ = verify_d8_s4_certificate(5, -3, 18, 37, 40, bad_m2)
    assert not t_ok2, "Tamper 5b failed to reject corrupted (3d)!"

    # Tamper 5c: Corrupt sharp d=8 witness m_21 -> must fail
    bad_sw = [int(x) for x in sw["m_int"]]
    bad_sw[21] += 800
    t_ok3, _ = verify_d8_s4_certificate(int(sw["a1"]), int(sw["c1"]), int(sw["a2"]), int(sw["b2"]), int(sw["denom"]), bad_sw)
    assert not t_ok3, "Tamper 5c failed to reject corrupted sharp d=8 witness!"

    # Tamper 5d: Corrupt a D=7 Farkas dual block (make negative AND separately break zero gradient)
    d7_sample = json.loads(json.dumps(certs_by_d[7][0]))
    d7_sample["Ys"][0][1][0][0] = [-1, 1]
    t_ok4a, _, _ = verify_single_farkas_interval(d7_sample)
    assert not t_ok4a, "Tamper 5d(i) failed to reject non-PSD Farkas dual!"

    d7_sample2 = json.loads(json.dumps(certs_by_d[7][0]))
    d7_sample2["Ys"][0][1][0][0][0] += d7_sample2["Ys"][0][1][0][0][1]
    t_ok4b, _, _ = verify_single_farkas_interval(d7_sample2)
    assert not t_ok4b, "Tamper 5d(ii) failed to reject nonzero Farkas dual gradient!"

    # Tamper 5e: Corrupt T-09 Theta_17 trace preservation & pencil symmetry
    t_ok5a, _ = verify_t09_d17_channel_and_s20(OPENAI_PENCIL_M, f1_tamper=Fraction(1, 4923191))
    assert not t_ok5a, "Tamper 5e(i) failed to reject non-TP channel!"

    bad_pencil = json.loads(json.dumps(OPENAI_PENCIL_M))
    bad_pencil[1][0][0] += 1
    t_ok5b, _ = verify_t09_d17_channel_and_s20(bad_pencil)
    assert not t_ok5b, "Tamper 5e(ii) failed to reject asymmetric pencil!"

    t_ok5c, _ = verify_t09_d17_channel_and_s20(OPENAI_PENCIL_M, a2_tamper=-3000000)
    assert not t_ok5c, "Tamper 5e(iii) failed to reject non-PD gauge filter A_2!"

    print("[PASS] Suite 5 (Adversarial Tamper Checks): All 8 corrupted certificates strictly rejected.")
    elapsed_ms = (time.monotonic_ns() - t_start_ns) // 1_000_000
    print(f"ALL SUITES PASSED IN {elapsed_ms} ms (0 inexact operations).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
