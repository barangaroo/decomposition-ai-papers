#!/usr/bin/env python3
"""
100% Pure Python 3 Stdlib Double-Sided Symmetry-Breaking Verifier for the
Final 8 Heavy Pairs of Part 4 (Zero Floats, Zero Third-Party Packages).

Mathematical soundness of double-sided (G_stab, H_stab) symmetry breaking:
  At any search node with partial bijection P = {(j_t, i_t)}, let:
    G_stab = {g in Aut(A) : g(i_t) = i_t for all (j_t, i_t) in P},
    H_stab = {h in Aut(B) : h(j_t) = j_t for all (j_t, i_t) in P}.
  - Branching on an unassigned j in B: if pi extends P with pi(j) = i, then
    for any g in G_stab, pi' = g o pi is ALSO a valid mutually-intersecting
    bijection extending P with pi'(j) = g(i). Thus trying one representative
    per G_stab-orbit in domB[j] is 100% lossless.
  - Branching on an unassigned i in A: if pi extends P with pi^{-1}(i) = j,
    then for any h in H_stab, pi' = pi o h^{-1} is ALSO a valid mutually-
    intersecting bijection extending P with (pi')^{-1}(i) = h(j). Thus trying
    one representative per H_stab-orbit in domA[i] is 100% lossless.
  - For odd-odd pairs (A, B) whose unique C_20 puncture points cA, cB are fixed
    by Aut(A) and Aut(B) respectively, forbidding pi(cB) = cA (proved impossible
    in Part 3) is 100% invariant under Aut(A) x Aut(B).

Also includes built-in verification:
  1. Bit-for-bit fixed-point equivalence test of _assign21_fast vs iv._assign21_py.
  2. Positive control 1: (#10, #10) [AG(2,3)] MUST return SAT + 65,025-pair verified witness.
  3. Positive control 2: relaxed (#7, #7) MUST return SAT + verified witness.
  4. Cross-check UNSAT pair (#4, #12) (known UNSAT from task-391).
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import json
import os
import multiprocessing as mp
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # [package note] was an absolute path
import independent_verify_lb22 as iv

ALL21 = iv.ALL21
_POP11 = iv._POP11


def _assign21_fast(
    A: Dict[str, Any],
    B: Dict[str, Any],
    pi: List[int],
    inv: List[int],
    domB: List[int],
    domA: List[int],
    placedB: int,
    placedA: int,
    placed: int,
    js: int,
    is_: int,
) -> Optional[Tuple[int, int, int]]:
    A_b2 = A["B"][2]
    A_b3 = A["B"][3]
    B_b2 = B["B"][2]
    B_b3 = B["B"][3]
    min_k_A = 1 if A_b2 > 0 else (2 if A_b3 > 0 else 3)
    min_k_B = 1 if B_b2 > 0 else (2 if B_b3 > 0 else 3)
    w9_min_A = 5 if (A_b2 == 0 and A_b3 == 0) else (min_k_A + 1)
    w9_min_B = 5 if (B_b2 == 0 and B_b3 == 0) else (min_k_B + 1)

    q = [(js, is_)]
    qh = 0

    A_cols, B_cols = A["cols"], B["cols"]
    A_vm, B_vm = A["vec_mask"], B["vec_mask"]
    A_duals, B_duals = A["duals"], B["duals"]
    A_dof, B_dof = A["duals_of_pt"], B["duals_of_pt"]
    A_c2, A_c3, A_c4 = A["cov2_set"], A["cov3_set"], A["cov4_set"]
    B_c2, B_c3, B_c4 = B["cov2_set"], B["cov3_set"], B["cov4_set"]
    A_u2, A_u3, A_u3p, A_u4 = A["u2"], A["u3"], A["u3_pair"], A["u4"]
    B_u2, B_u3, B_u3p, B_u4 = B["u2"], B["u3"], B["u3_pair"], B["u4"]
    A_w8, A_w8_of = A["w8"], A["w8_of"]
    B_w8, B_w8_of = B["w8"], B["w8_of"]
    A_w9, A_w9_of = A["w9"], A["w9_of"]
    B_w9, B_w9_of = B["w9"], B["w9_of"]
    pop11 = _POP11

    def restrict_B(uj: int, allow: int) -> bool:
        old = domB[uj]
        nd = old & allow
        if not nd:
            return False
        if nd != old:
            diff = old ^ nd
            domB[uj] = nd
            u_bit = 1 << uj
            nu_bit = ALL21 ^ u_bit
            while diff:
                dl = diff & -diff
                diff ^= dl
                ri = dl.bit_length() - 1
                if inv[ri] == -1 and (domA[ri] & u_bit):
                    nda = domA[ri] & nu_bit
                    if not nda:
                        return False
                    domA[ri] = nda
                    if not (nda & (nda - 1)):
                        q.append((nda.bit_length() - 1, ri))
            if not (nd & (nd - 1)):
                q.append((uj, nd.bit_length() - 1))
        return True

    def restrict_A(ui: int, allow: int) -> bool:
        old = domA[ui]
        nd = old & allow
        if not nd:
            return False
        if nd != old:
            diff = old ^ nd
            domA[ui] = nd
            u_bit = 1 << ui
            nu_bit = ALL21 ^ u_bit
            while diff:
                dl = diff & -diff
                diff ^= dl
                rj = dl.bit_length() - 1
                if pi[rj] == -1 and (domB[rj] & u_bit):
                    ndb = domB[rj] & nu_bit
                    if not ndb:
                        return False
                    domB[rj] = ndb
                    if not (ndb & (ndb - 1)):
                        q.append((rj, ndb.bit_length() - 1))
            if not (nd & (nd - 1)):
                q.append((nd.bit_length() - 1, ui))
        return True

    while qh < len(q):
        j, i = q[qh]
        qh += 1
        if pi[j] != -1:
            if pi[j] != i:
                return None
            continue
        if inv[i] != -1:
            if inv[i] != j:
                return None
            continue
        bi = 1 << i
        bj = 1 << j
        old_dBj = domB[j]
        old_dAi = domA[i]
        if not (old_dBj & bi) or not (old_dAi & bj):
            return None

        pi[j] = i
        inv[i] = j
        domB[j] = bi
        domA[i] = bj
        placedB |= bj
        placedA |= bi
        placed += 1

        # Exact domain removal using old_dAi ^ bj and old_dBj ^ bi
        nbi = ALL21 ^ bi
        um = old_dAi ^ bj
        while um:
            lsb = um & -um
            um ^= lsb
            j2 = lsb.bit_length() - 1
            if pi[j2] == -1:
                nd = domB[j2] & nbi
                if not nd:
                    return None
                domB[j2] = nd
                if not (nd & (nd - 1)):
                    q.append((j2, nd.bit_length() - 1))
        nbj = ALL21 ^ bj
        um = old_dBj ^ bi
        while um:
            lsb = um & -um
            um ^= lsb
            i2 = lsb.bit_length() - 1
            if inv[i2] == -1:
                nd = domA[i2] & nbj
                if not nd:
                    return None
                domA[i2] = nd
                if not (nd & (nd - 1)):
                    q.append((nd.bit_length() - 1, i2))

        # Unrolled D2/D3/D4 dual-word vs W8 covering propagation (B -> A)
        for di in B_dof[j]:
            f = B_duals[di]
            sz = len(f)
            if sz == 4:
                f0, f1, f2, f3 = f
                p0, p1, p2, p3 = pi[f0], pi[f1], pi[f2], pi[f3]
                unp = (p0 == -1) + (p1 == -1) + (p2 == -1) + (p3 == -1)
                if unp == 0:
                    if ((1 << p0) | (1 << p1) | (1 << p2) | (1 << p3)) in A_c4:
                        return None
                elif unp == 1:
                    if p0 == -1:
                        if not restrict_B(f0, A_u4[p1][p2][p3]):
                            return None
                    elif p1 == -1:
                        if not restrict_B(f1, A_u4[p0][p2][p3]):
                            return None
                    elif p2 == -1:
                        if not restrict_B(f2, A_u4[p0][p1][p3]):
                            return None
                    else:
                        if not restrict_B(f3, A_u4[p0][p1][p2]):
                            return None
            elif sz == 3:
                f0, f1, f2 = f
                p0, p1, p2 = pi[f0], pi[f1], pi[f2]
                unp = (p0 == -1) + (p1 == -1) + (p2 == -1)
                if unp == 0:
                    if ((1 << p0) | (1 << p1) | (1 << p2)) in A_c3:
                        return None
                elif unp == 1:
                    if p0 == -1:
                        if not restrict_B(f0, A_u3[p1][p2]):
                            return None
                    elif p1 == -1:
                        if not restrict_B(f1, A_u3[p0][p2]):
                            return None
                    else:
                        if not restrict_B(f2, A_u3[p0][p1]):
                            return None
                elif unp == 2:
                    if p0 != -1:
                        al = A_u3p[p0]
                        if not restrict_B(f1, al) or not restrict_B(f2, al):
                            return None
                    elif p1 != -1:
                        al = A_u3p[p1]
                        if not restrict_B(f0, al) or not restrict_B(f2, al):
                            return None
                    else:
                        al = A_u3p[p2]
                        if not restrict_B(f0, al) or not restrict_B(f1, al):
                            return None
            else:
                f0, f1 = f
                p0, p1 = pi[f0], pi[f1]
                if p0 == -1:
                    if not restrict_B(f0, A_u2[p1]):
                        return None
                elif p1 == -1:
                    if not restrict_B(f1, A_u2[p0]):
                        return None
                else:
                    if ((1 << p0) | (1 << p1)) in A_c2:
                        return None

        # Unrolled D2/D3/D4 dual-word vs W8 covering propagation (A -> B)
        for di in A_dof[i]:
            g = A_duals[di]
            sz = len(g)
            if sz == 4:
                g0, g1, g2, g3 = g
                p0, p1, p2, p3 = inv[g0], inv[g1], inv[g2], inv[g3]
                unp = (p0 == -1) + (p1 == -1) + (p2 == -1) + (p3 == -1)
                if unp == 0:
                    if ((1 << p0) | (1 << p1) | (1 << p2) | (1 << p3)) in B_c4:
                        return None
                elif unp == 1:
                    if p0 == -1:
                        if not restrict_A(g0, B_u4[p1][p2][p3]):
                            return None
                    elif p1 == -1:
                        if not restrict_A(g1, B_u4[p0][p2][p3]):
                            return None
                    elif p2 == -1:
                        if not restrict_A(g2, B_u4[p0][p1][p3]):
                            return None
                    else:
                        if not restrict_A(g3, B_u4[p0][p1][p2]):
                            return None
            elif sz == 3:
                g0, g1, g2 = g
                p0, p1, p2 = inv[g0], inv[g1], inv[g2]
                unp = (p0 == -1) + (p1 == -1) + (p2 == -1)
                if unp == 0:
                    if ((1 << p0) | (1 << p1) | (1 << p2)) in B_c3:
                        return None
                elif unp == 1:
                    if p0 == -1:
                        if not restrict_A(g0, B_u3[p1][p2]):
                            return None
                    elif p1 == -1:
                        if not restrict_A(g1, B_u3[p0][p2]):
                            return None
                    else:
                        if not restrict_A(g2, B_u3[p0][p1]):
                            return None
                elif unp == 2:
                    if p0 != -1:
                        al = B_u3p[p0]
                        if not restrict_A(g1, al) or not restrict_A(g2, al):
                            return None
                    elif p1 != -1:
                        al = B_u3p[p1]
                        if not restrict_A(g0, al) or not restrict_A(g2, al):
                            return None
                    else:
                        al = B_u3p[p2]
                        if not restrict_A(g0, al) or not restrict_A(g1, al):
                            return None
            else:
                g0, g1 = g
                p0, p1 = inv[g0], inv[g1]
                if p0 == -1:
                    if not restrict_A(g0, B_u2[p1]):
                        return None
                elif p1 == -1:
                    if not restrict_A(g1, B_u2[p0]):
                        return None
                else:
                    if ((1 << p0) | (1 << p1)) in B_c2:
                        return None

        # W8(B) linearly independent in G_A (inline fast-paths for pc=2,3,4 when A_b2==0!)
        for vi in B_w8_of[j]:
            v = B_w8[vi]
            pm = v & placedB
            pc = pop11[pm & 2047] + pop11[pm >> 11]
            if pc < min_k_A:
                continue
            unp_m = v ^ pm
            if A_b2 == 0 and pc <= 4:
                m = pm
                lsb = m & -m; m ^= lsb; x0 = A_cols[pi[lsb.bit_length() - 1]]
                lsb = m & -m; m ^= lsb; x1 = A_cols[pi[lsb.bit_length() - 1]]
                if pc == 2:
                    forb = A_vm[x0 ^ x1]
                elif pc == 3:
                    x2 = A_cols[pi[m.bit_length() - 1]]
                    s01 = x0 ^ x1
                    s012 = s01 ^ x2
                    if A_b3 == 0:
                        forb = A_vm[s012]
                    else:
                        if not s012:
                            return None
                        forb = A_vm[s01] | A_vm[x0 ^ x2] | A_vm[x1 ^ x2] | A_vm[s012]
                else:
                    lsb = m & -m; m ^= lsb; x2 = A_cols[pi[lsb.bit_length() - 1]]
                    x3 = A_cols[pi[m.bit_length() - 1]]
                    s01 = x0 ^ x1
                    s23 = x2 ^ x3
                    s0123 = s01 ^ s23
                    if not s0123:
                        return None
                    s012 = s01 ^ x2
                    s013 = s01 ^ x3
                    s023 = s23 ^ x0
                    s123 = s23 ^ x1
                    if A_b3 == 0:
                        forb = A_vm[s012] | A_vm[s013] | A_vm[s023] | A_vm[s123] | A_vm[s0123]
                    else:
                        if not (s012 and s013 and s023 and s123):
                            return None
                        forb = (
                            A_vm[s01] | A_vm[x0 ^ x2] | A_vm[x0 ^ x3]
                            | A_vm[x1 ^ x2] | A_vm[x1 ^ x3] | A_vm[s23]
                            | A_vm[s012] | A_vm[s013] | A_vm[s023] | A_vm[s123] | A_vm[s0123]
                        )
            else:
                piv = [0, 0, 0, 0, 0, 0, 0, 0]
                m = pm
                while m:
                    lsb = m & -m
                    m ^= lsb
                    val = A_cols[pi[lsb.bit_length() - 1]]
                    while val:
                        b = val.bit_length() - 1
                        pb = piv[b]
                        if pb:
                            val ^= pb
                        else:
                            piv[b] = val
                            break
                    else:
                        return None
                if not unp_m:
                    continue
                cand = 0
                um = unp_m
                while um:
                    lsb = um & -um
                    um ^= lsb
                    cand |= domB[lsb.bit_length() - 1]
                forb = 0
                while cand:
                    lsb = cand & -cand
                    cand ^= lsb
                    val = A_cols[lsb.bit_length() - 1]
                    while val:
                        pb = piv[val.bit_length() - 1]
                        if pb:
                            val ^= pb
                        else:
                            break
                    else:
                        forb |= lsb
            if forb and unp_m:
                allow = ALL21 ^ forb
                um = unp_m
                while um:
                    lsb = um & -um
                    um ^= lsb
                    uj = lsb.bit_length() - 1
                    if domB[uj] & forb:
                        if not restrict_B(uj, allow):
                            return None

        # W8(A) linearly independent in G_B (inline fast-paths for pc=2,3,4 when B_b2==0!)
        for ui_idx in A_w8_of[i]:
            u = A_w8[ui_idx]
            pm = u & placedA
            pc = pop11[pm & 2047] + pop11[pm >> 11]
            if pc < min_k_B:
                continue
            unp_m = u ^ pm
            if B_b2 == 0 and pc <= 4:
                m = pm
                lsb = m & -m; m ^= lsb; x0 = B_cols[inv[lsb.bit_length() - 1]]
                lsb = m & -m; m ^= lsb; x1 = B_cols[inv[lsb.bit_length() - 1]]
                if pc == 2:
                    forb = B_vm[x0 ^ x1]
                elif pc == 3:
                    x2 = B_cols[inv[m.bit_length() - 1]]
                    s01 = x0 ^ x1
                    s012 = s01 ^ x2
                    if B_b3 == 0:
                        forb = B_vm[s012]
                    else:
                        if not s012:
                            return None
                        forb = B_vm[s01] | B_vm[x0 ^ x2] | B_vm[x1 ^ x2] | B_vm[s012]
                else:
                    lsb = m & -m; m ^= lsb; x2 = B_cols[inv[lsb.bit_length() - 1]]
                    x3 = B_cols[inv[m.bit_length() - 1]]
                    s01 = x0 ^ x1
                    s23 = x2 ^ x3
                    s0123 = s01 ^ s23
                    if not s0123:
                        return None
                    s012 = s01 ^ x2
                    s013 = s01 ^ x3
                    s023 = s23 ^ x0
                    s123 = s23 ^ x1
                    if B_b3 == 0:
                        forb = B_vm[s012] | B_vm[s013] | B_vm[s023] | B_vm[s123] | B_vm[s0123]
                    else:
                        if not (s012 and s013 and s023 and s123):
                            return None
                        forb = (
                            B_vm[s01] | B_vm[x0 ^ x2] | B_vm[x0 ^ x3]
                            | B_vm[x1 ^ x2] | B_vm[x1 ^ x3] | B_vm[s23]
                            | B_vm[s012] | B_vm[s013] | B_vm[s023] | B_vm[s123] | B_vm[s0123]
                        )
            else:
                piv2 = [0, 0, 0, 0, 0, 0, 0, 0]
                m = pm
                while m:
                    lsb = m & -m
                    m ^= lsb
                    val = B_cols[inv[lsb.bit_length() - 1]]
                    while val:
                        b = val.bit_length() - 1
                        pb = piv2[b]
                        if pb:
                            val ^= pb
                        else:
                            piv2[b] = val
                            break
                    else:
                        return None
                if not unp_m:
                    continue
                cand = 0
                um = unp_m
                while um:
                    lsb = um & -um
                    um ^= lsb
                    cand |= domA[lsb.bit_length() - 1]
                forb = 0
                while cand:
                    lsb = cand & -cand
                    cand ^= lsb
                    val = B_cols[lsb.bit_length() - 1]
                    while val:
                        pb = piv2[val.bit_length() - 1]
                        if pb:
                            val ^= pb
                        else:
                            break
                    else:
                        forb |= lsb
            if forb and unp_m:
                allow = ALL21 ^ forb
                um = unp_m
                while um:
                    lsb = um & -um
                    um ^= lsb
                    ui = lsb.bit_length() - 1
                    if domA[ui] & forb:
                        if not restrict_A(ui, allow):
                            return None

        # W9(B) nullity <= 1 in G_A
        if B_w9:
            for vi in B_w9_of[j]:
                v = B_w9[vi]
                pm = v & placedB
                pc = pop11[pm & 2047] + pop11[pm >> 11]
                if pc < w9_min_A:
                    continue
                piv3 = [0, 0, 0, 0, 0, 0, 0, 0]
                nul = 0
                m = pm
                while m:
                    lsb = m & -m
                    m ^= lsb
                    val = A_cols[pi[lsb.bit_length() - 1]]
                    while val:
                        b = val.bit_length() - 1
                        pb = piv3[b]
                        if pb:
                            val ^= pb
                        else:
                            piv3[b] = val
                            break
                    else:
                        nul += 1
                        if nul >= 2:
                            return None
                if nul == 1:
                    unp_m = v ^ pm
                    if not unp_m:
                        continue
                    cand = 0
                    um = unp_m
                    while um:
                        lsb = um & -um
                        um ^= lsb
                        cand |= domB[lsb.bit_length() - 1]
                    forb = 0
                    while cand:
                        lsb = cand & -cand
                        cand ^= lsb
                        val = A_cols[lsb.bit_length() - 1]
                        while val:
                            pb = piv3[val.bit_length() - 1]
                            if pb:
                                val ^= pb
                            else:
                                break
                        else:
                            forb |= lsb
                    if forb:
                        allow = ALL21 ^ forb
                        um = unp_m
                        while um:
                            lsb = um & -um
                            um ^= lsb
                            uj = lsb.bit_length() - 1
                            if domB[uj] & forb:
                                if not restrict_B(uj, allow):
                                    return None

        # W9(A) nullity <= 1 in G_B
        if A_w9:
            for ui_idx in A_w9_of[i]:
                u = A_w9[ui_idx]
                pm = u & placedA
                pc = pop11[pm & 2047] + pop11[pm >> 11]
                if pc < w9_min_B:
                    continue
                piv4 = [0, 0, 0, 0, 0, 0, 0, 0]
                nul = 0
                m = pm
                while m:
                    lsb = m & -m
                    m ^= lsb
                    val = B_cols[inv[lsb.bit_length() - 1]]
                    while val:
                        b = val.bit_length() - 1
                        pb = piv4[b]
                        if pb:
                            val ^= pb
                        else:
                            piv4[b] = val
                            break
                    else:
                        nul += 1
                        if nul >= 2:
                            return None
                if nul == 1:
                    unp_m = u ^ pm
                    if not unp_m:
                        continue
                    cand = 0
                    um = unp_m
                    while um:
                        lsb = um & -um
                        um ^= lsb
                        cand |= domA[lsb.bit_length() - 1]
                    forb = 0
                    while cand:
                        lsb = cand & -cand
                        cand ^= lsb
                        val = B_cols[lsb.bit_length() - 1]
                        while val:
                            pb = piv4[val.bit_length() - 1]
                            if pb:
                                val ^= pb
                            else:
                                break
                        else:
                            forb |= lsb
                    if forb:
                        allow = ALL21 ^ forb
                        um = unp_m
                        while um:
                            lsb = um & -um
                            um ^= lsb
                            ui = lsb.bit_length() - 1
                            if domA[ui] & forb:
                                if not restrict_A(ui, allow):
                                    return None

    return placedB, placedA, placed


def _filter_stab(assigned: List[int], grp: List[Tuple[int, ...]]) -> List[Tuple[int, ...]]:
    if len(grp) <= 1:
        return grp
    pts = [k for k in range(21) if assigned[k] != -1]
    if not pts:
        return grp
    return [g for g in grp if all(g[k] == k for k in pts)]


def _orbit_reps_in_mask(mask: int, grp: List[Tuple[int, ...]]) -> List[int]:
    if len(grp) <= 1:
        out: List[int] = []
        m = mask
        while m:
            lsb = m & -m
            m ^= lsb
            out.append(lsb.bit_length() - 1)
        return out
    reps: List[int] = []
    rem = mask
    while rem:
        lsb = rem & -rem
        x = lsb.bit_length() - 1
        reps.append(x)
        for g in grp:
            rem &= ~(1 << g[x])
    return reps


def _choose_branch_double(
    pi_l: List[int],
    inv_l: List[int],
    domB_l: List[int],
    domA_l: List[int],
    G_stab: List[Tuple[int, ...]],
    H_stab: List[Tuple[int, ...]],
    A_dof: List[List[int]],
    B_dof: List[List[int]],
) -> Tuple[bool, int, List[int]]:
    """
    Pick unassigned variable (j in B or i in A) minimizing effective orbit-reduced
    branching factor (tie-breaking on larger dual-degree, reversed coord order 20..0).
    Returns (pickB, var_idx, list_of_orbit_rep_values).
    """
    hasG = len(G_stab) > 1
    hasH = len(H_stab) > 1
    pop11 = _POP11

    if not hasG and not hasH:
        pickB, bv, bc, bd = True, -1, 100, -1
        for i in range(20, -1, -1):
            if inv_l[i] == -1:
                di = domA_l[i]
                c = pop11[di & 2047] + pop11[di >> 11]
                d = len(A_dof[i])
                if c < bc or (c == bc and d > bd):
                    bc, bd, bv, pickB = c, d, i, False
        for j in range(20, -1, -1):
            if pi_l[j] == -1:
                dj = domB_l[j]
                c = pop11[dj & 2047] + pop11[dj >> 11]
                d = len(B_dof[j])
                if c < bc or (c == bc and d > bd):
                    bc, bd, bv, pickB = c, d, j, True
        mask = domB_l[bv] if pickB else domA_l[bv]
        vals: List[int] = []
        while mask:
            lsb = mask & -mask
            mask ^= lsb
            vals.append(lsb.bit_length() - 1)
        return pickB, bv, vals

    best_pickB = True
    best_v = -1
    best_reps: List[int] = []
    best_k = 100
    best_score = -1

    # Consider branching on j in B (mod G_stab)
    # Note: if j is fixed by H_stab, branching on j preserves 100% of H_stab.
    for j in range(20, -1, -1):
        if pi_l[j] != -1:
            continue
        dj = domB_l[j]
        if hasG:
            reps = _orbit_reps_in_mask(dj, G_stab)
            k = len(reps)
        else:
            k = pop11[dj & 2047] + pop11[dj >> 11]
            reps = []
        if k > best_k:
            continue
        # Score: prefer keeping H_stab large + high dual degree
        h_keep = sum(1 for h in H_stab if h[j] == j) if hasH else 1
        sc = (h_keep << 8) + len(B_dof[j])
        if k < best_k or (k == best_k and sc > best_score):
            best_k, best_score, best_v, best_pickB = k, sc, j, True
            best_reps = reps

    # Consider branching on i in A (mod H_stab)
    for i in range(20, -1, -1):
        if inv_l[i] != -1:
            continue
        di = domA_l[i]
        if hasH:
            reps = _orbit_reps_in_mask(di, H_stab)
            k = len(reps)
        else:
            k = pop11[di & 2047] + pop11[di >> 11]
            reps = []
        if k > best_k:
            continue
        g_keep = sum(1 for g in G_stab if g[i] == i) if hasG else 1
        sc = (g_keep << 8) + len(A_dof[i])
        if k < best_k or (k == best_k and sc > best_score):
            best_k, best_score, best_v, best_pickB = k, sc, i, False
            best_reps = reps

    if not best_reps:
        mask = domB_l[best_v] if best_pickB else domA_l[best_v]
        while mask:
            lsb = mask & -mask
            mask ^= lsb
            best_reps.append(lsb.bit_length() - 1)
    return best_pickB, best_v, best_reps


_SHARED_PAIRS: Dict[int, Tuple[Dict[str, Any], Dict[str, Any]]] = {}


def _dfs_double_worker(item: Tuple[int, Any]) -> Tuple[int, int, Optional[Tuple[int, ...]]]:
    pid, task = item
    A, B = _SHARED_PAIRS[pid]
    A_nz, B_nz = A["nz"], B["nz"]
    A_dof, B_dof = A["duals_of_pt"], B["duals_of_pt"]
    nodes = 0

    def dfs(
        pi_l: List[int],
        inv_l: List[int],
        domB_l: List[int],
        domA_l: List[int],
        pB: int,
        pA: int,
        pl: int,
        G_stab: List[Tuple[int, ...]],
        H_stab: List[Tuple[int, ...]],
    ) -> Optional[Tuple[int, ...]]:
        nonlocal nodes
        nodes += 1
        if pl == 21:
            if iv._is_valid_pair_21(A_nz, B_nz, pi_l):
                return tuple(pi_l)
            return None
        pickB, bv, reps = _choose_branch_double(pi_l, inv_l, domB_l, domA_l, G_stab, H_stab, A_dof, B_dof)
        if pickB:
            for i in reps:
                npi, ninv, ndB, ndA = pi_l[:], inv_l[:], domB_l[:], domA_l[:]
                res = _assign21_fast(A, B, npi, ninv, ndB, ndA, pB, pA, pl, bv, i)
                if res is not None:
                    sol = dfs(npi, ninv, ndB, ndA, res[0], res[1], res[2],
                              _filter_stab(ninv, G_stab), _filter_stab(npi, H_stab))
                    if sol is not None:
                        return sol
        else:
            for j in reps:
                npi, ninv, ndB, ndA = pi_l[:], inv_l[:], domB_l[:], domA_l[:]
                res = _assign21_fast(A, B, npi, ninv, ndB, ndA, pB, pA, pl, j, bv)
                if res is not None:
                    sol = dfs(npi, ninv, ndB, ndA, res[0], res[1], res[2],
                              _filter_stab(ninv, G_stab), _filter_stab(npi, H_stab))
                    if sol is not None:
                        return sol
        return None

    sol = dfs(*task)
    return pid, nodes, sol


def _build_root_state(A_full: Dict[str, Any], B_full: Dict[str, Any]) -> Optional[Tuple[Any, ...]]:
    """Build Aut(A) x Aut(B) invariant root state."""
    A = iv._prep_code21_fast(A_full)
    B = iv._prep_code21_fast(B_full)
    pi = [-1] * 21
    inv = [-1] * 21
    domB = [ALL21] * 21
    domA = [ALL21] * 21

    # Root D2/D3 uncovered filtering (invariant under Aut(A) x Aut(B))
    for f in B["duals"]:
        if len(f) == 2:
            for j in f:
                domB[j] &= A["u2_any"]
        elif len(f) == 3:
            for j in f:
                domB[j] &= A["u3_any"]
    for g in A["duals"]:
        if len(g) == 2:
            for i in g:
                domA[i] &= B["u2_any"]
        elif len(g) == 3:
            for i in g:
                domA[i] &= B["u3_any"]

    # Odd-odd C_20 puncture exclusion (Part 3): if both have unique Aut-fixed C_20 puncture point,
    # forbidding pi(cB) = cA is 100% invariant under Aut(A) x Aut(B).
    if (
        A_full["is_odd"]
        and B_full["is_odd"]
        and len(A_full["c20_punct_pts"]) == 1
        and len(B_full["c20_punct_pts"]) == 1
        and (A_full["c20_punct_pts"][0] in A_full["fixed_pts"])
        and (B_full["c20_punct_pts"][0] in B_full["fixed_pts"])
    ):
        cA = A_full["c20_punct_pts"][0]
        cB = B_full["c20_punct_pts"][0]
        domB[cB] &= ALL21 ^ (1 << cA)
        domA[cA] &= ALL21 ^ (1 << cB)

    for j in range(21):
        m = 0
        for i in range(21):
            if ((domB[j] >> i) & 1) and ((domA[i] >> j) & 1):
                m |= 1 << i
        domB[j] = m
        if not m:
            return None
    for i in range(21):
        m = 0
        for j in range(21):
            if (domB[j] >> i) & 1:
                m |= 1 << j
        domA[i] = m
        if not m:
            return None

    return (pi, inv, domB, domA, 0, 0, 0, A_full["auts"], B_full["auts"])


def _expand_double_frontier(
    A_full: Dict[str, Any], B_full: Dict[str, Any], target_tasks: int = 1024
) -> Tuple[int, List[Any], Optional[Tuple[int, ...]]]:
    root = _build_root_state(A_full, B_full)
    if root is None:
        return 1, [], None
    A = iv._prep_code21_fast(A_full)
    B = iv._prep_code21_fast(B_full)
    A_dof, B_dof = A["duals_of_pt"], B["duals_of_pt"]
    frontier = [root]
    bfs_nodes = 0
    for _ in range(9):
        if len(frontier) >= target_tasks:
            break
        nf = []
        for st in frontier:
            pi_l, inv_l, domB_l, domA_l, pB, pA, pl, G_stab, H_stab = st
            bfs_nodes += 1
            if pl == 21:
                if iv._is_valid_pair_21(A["nz"], B["nz"], pi_l):
                    return bfs_nodes, [], tuple(pi_l)
                continue
            pickB, bv, reps = _choose_branch_double(pi_l, inv_l, domB_l, domA_l, G_stab, H_stab, A_dof, B_dof)
            if pickB:
                for i in reps:
                    npi, ninv, ndB, ndA = pi_l[:], inv_l[:], domB_l[:], domA_l[:]
                    res = _assign21_fast(A, B, npi, ninv, ndB, ndA, pB, pA, pl, bv, i)
                    if res is not None:
                        nf.append((npi, ninv, ndB, ndA, res[0], res[1], res[2],
                                   _filter_stab(ninv, G_stab), _filter_stab(npi, H_stab)))
            else:
                for j in reps:
                    npi, ninv, ndB, ndA = pi_l[:], inv_l[:], domB_l[:], domA_l[:]
                    res = _assign21_fast(A, B, npi, ninv, ndB, ndA, pB, pA, pl, j, bv)
                    if res is not None:
                        nf.append((npi, ninv, ndB, ndA, res[0], res[1], res[2],
                                   _filter_stab(ninv, G_stab), _filter_stab(npi, H_stab)))
        frontier = nf
        if not frontier:
            break
    return bfs_nodes, frontier, None


def _self_test_fast_vs_orig(all21: List[Dict[str, Any]]) -> int:
    """Assert bit-for-bit identical fixed points between _assign21_fast and iv._assign21_py."""
    checked = 0
    for id1, id2 in [(7, 7), (7, 12), (3, 11), (11, 11), (8, 12), (4, 12)]:
        A = iv._prep_code21_fast(all21[id1])
        B = iv._prep_code21_fast(all21[id2])
        root = _build_root_state(all21[id1], all21[id2])
        assert root is not None
        pi0, inv0, dB0, dA0, pB0, pA0, pl0, _, _ = root
        states = [(pi0, inv0, dB0, dA0, pB0, pA0, pl0)]
        for depth in range(4):
            nxt = []
            for st in states[:30]:
                pi_l, inv_l, dB_l, dA_l, pB, pA, pl = st
                j = next(k for k in range(21) if pi_l[k] == -1)
                m = dB_l[j]
                tried = 0
                while m and tried < 4:
                    lsb = m & -m
                    m ^= lsb
                    i = lsb.bit_length() - 1
                    tried += 1
                    pi1, inv1, dB1, dA1 = pi_l[:], inv_l[:], dB_l[:], dA_l[:]
                    pi2, inv2, dB2, dA2 = pi_l[:], inv_l[:], dB_l[:], dA_l[:]
                    r1 = iv._assign21_py(A, B, pi1, inv1, dB1, dA1, pB, pA, pl, j, i)
                    r2 = _assign21_fast(A, B, pi2, inv2, dB2, dA2, pB, pA, pl, j, i)
                    assert (r1 is None) == (r2 is None), f"Mismatch None on {(id1, id2)}"
                    if r1 is not None:
                        assert r1 == r2 and pi1 == pi2 and inv1 == inv2 and dB1 == dB2 and dA1 == dA2, (
                            f"Fixed-point mismatch on {(id1, id2)}"
                        )
                        nxt.append((pi1, inv1, dB1, dA1, r1[0], r1[1], r1[2]))
                    checked += 1
            states = nxt
    return checked


def _solve_single_pair_control(A_full: Dict[str, Any], B_full: Dict[str, Any], n_workers: int = 15) -> Tuple[int, Optional[Tuple[int, ...]]]:
    global _SHARED_PAIRS
    _SHARED_PAIRS = {0: (iv._prep_code21_fast(A_full), iv._prep_code21_fast(B_full))}
    bn, fr, sol = _expand_double_frontier(A_full, B_full, target_tasks=256)
    if sol is not None or not fr:
        return bn, sol
    total_nodes = bn
    with iv._MP_CTX.Pool(processes=min(n_workers, len(fr))) as pool:
        for _, nds, s in pool.imap_unordered(_dfs_double_worker, [(0, tk) for tk in fr], chunksize=1):
            total_nodes += nds
            if s is not None:
                pool.terminate()
                return total_nodes, s
    return total_nodes, None


def main() -> int:
    global _SHARED_PAIRS
    t0 = iv.now_ms()
    all21, _ = iv.run_part2(15)

    # Self-test 1: bit-for-bit propagator equivalence
    t_st = iv.now_ms()
    n_checked = _self_test_fast_vs_orig(all21)
    print(f"[SELF-TEST 1] _assign21_fast == iv._assign21_py bit-for-bit on {n_checked} states ({iv.now_ms()-t_st} ms) PASS.", flush=True)

    # Self-test 2: positive control (#10, #10) [AG(2,3)] MUST be SAT
    t_pc1 = iv.now_ms()
    pc1_nodes, pc1_sol = _solve_single_pair_control(all21[10], all21[10], 15)
    assert pc1_sol is not None and iv._is_valid_pair_21(all21[10]["nz"], all21[10]["nz"], pc1_sol)
    print(f"[SELF-TEST 2] Positive control (#10, #10) [AG(2,3)]: SAT verified (65,025/65,025 pairs) in {pc1_nodes} nodes ({iv.now_ms()-t_pc1} ms) PASS.", flush=True)

    # Self-test 3: positive control relaxed (#7, #7) MUST be SAT
    t_pc2 = iv.now_ms()
    C7_rel = dict(all21[7])
    C7_rel["w8"] = all21[7]["w8"][:20]
    C7_rel["nz"] = C7_rel["w8"]
    C7_rel["w8_of"] = [[] for _ in range(21)]
    for idx, u in enumerate(C7_rel["w8"]):
        for c in range(21):
            if (u >> c) & 1:
                C7_rel["w8_of"][c].append(idx)
    C7_rel["duals"] = []
    C7_rel["duals_of_pt"] = [[] for _ in range(21)]
    C7_rel["auts"] = [tuple(range(21))]
    pc2_nodes, pc2_sol = _solve_single_pair_control(C7_rel, C7_rel, 15)
    assert pc2_sol is not None and iv._is_valid_pair_21(C7_rel["nz"], C7_rel["nz"], pc2_sol)
    print(f"[SELF-TEST 3] Positive control relaxed (#7, #7): SAT verified in {pc2_nodes} nodes ({iv.now_ms()-t_pc2} ms) PASS.", flush=True)

    # Self-test 4: cross-check known UNSAT pair (#4, #12)
    t_cc = iv.now_ms()
    cc_nodes, cc_sol = _solve_single_pair_control(all21[4], all21[12], 15)
    assert cc_sol is None
    print(f"[SELF-TEST 4] Cross-check UNSAT (#4, #12): EXACT UNSAT in {cc_nodes} nodes ({iv.now_ms()-t_cc} ms) PASS.", flush=True)

    # Now solve ALL 8 remaining pairs (the 7 unsolved + re-recording (8,8) cleanly under deterministic IDs)
    target_pairs = [(7, 7), (7, 12), (11, 11), (8, 12), (3, 11), (8, 11), (5, 11), (8, 8)]
    _SHARED_PAIRS = {}
    all_work: List[Tuple[int, Any]] = []
    pair_nodes: Dict[int, int] = {}
    pair_remaining: Dict[int, int] = {}
    pair_total_tasks: Dict[int, int] = {}
    pair_labels: Dict[int, Tuple[int, int]] = {}
    results: List[Dict[str, Any]] = []

    print("\nPreparing fine-grained double-symmetry frontiers for final 8 pairs...", flush=True)
    for pid, (id1, id2) in enumerate(target_pairs):
        A_full, B_full = all21[id1], all21[id2]
        _SHARED_PAIRS[pid] = (iv._prep_code21_fast(A_full), iv._prep_code21_fast(B_full))
        pair_labels[pid] = (id1, id2)
        t_prep = iv.now_ms()
        bn, fr, sol = _expand_double_frontier(A_full, B_full, target_tasks=1024)
        assert sol is None, f"Unexpected SAT during BFS on {(id1, id2)}!"
        pair_nodes[pid] = bn
        pair_remaining[pid] = len(fr)
        pair_total_tasks[pid] = len(fr)
        for tk in fr:
            all_work.append((pid, tk))
        print(f"  Prepared ({id1:2d}, {id2:2d}): bfs_nodes={bn} frontier_tasks={len(fr)} ({iv.now_ms()-t_prep} ms)", flush=True)
        if not fr:
            results.append({
                "pair": [id1, id2],
                "status": "EXACT_UNSAT",
                "nodes": bn,
                "frontier_tasks": 0,
                "elapsed_ms": 0,
            })

    t_solve = iv.now_ms()
    total_work = len(all_work)
    done_work = 0
    print(f"\nDraining {total_work} tasks across 15 fork workers (double-sided Aut(A) x Aut(B) symmetry)...", flush=True)
    if all_work:
        with iv._MP_CTX.Pool(processes=15) as pool:
            for pid, nds, sol in pool.imap_unordered(_dfs_double_worker, all_work, chunksize=1):
                assert sol is None, f"UNEXPECTED SAT ON PAIR {pair_labels[pid]}: {sol}"
                pair_nodes[pid] += nds
                pair_remaining[pid] -= 1
                done_work += 1
                if pair_remaining[pid] == 0:
                    id1, id2 = pair_labels[pid]
                    dt = iv.now_ms() - t_solve
                    print(
                        f"  [FINAL-8 DONE] ({id1:2d}, {id2:2d}): EXACT UNSAT | nodes={pair_nodes[pid]} tasks={pair_total_tasks[pid]} (elapsed {dt} ms)",
                        flush=True,
                    )
                    results.append({
                        "pair": [id1, id2],
                        "status": "EXACT_UNSAT",
                        "nodes": pair_nodes[pid],
                        "frontier_tasks": pair_total_tasks[pid],
                        "elapsed_ms": dt,
                    })
                elif done_work % 500 == 0:
                    dt = iv.now_ms() - t_solve
                    rem_str = " ".join(
                        f"{pair_labels[p]}:{pair_remaining[p]}"
                        for p in range(len(target_pairs))
                        if pair_remaining[p] > 0
                    )
                    print(f"  [progress {done_work}/{total_work} in {dt} ms] remaining: {rem_str}", flush=True)

    out = {
        "final8_all_exact_unsat": True,
        "self_tests": {
            "fast_vs_orig_bit_for_bit_states": n_checked,
            "positive_control_ag23_sat": True,
            "positive_control_ag23_nodes": pc1_nodes,
            "positive_control_relaxed_7_7_sat": True,
            "positive_control_relaxed_7_7_nodes": pc2_nodes,
            "crosscheck_4_12_exact_unsat_nodes": cc_nodes,
        },
        "solve_time_ms": iv.now_ms() - t_solve,
        "total_time_ms": iv.now_ms() - t0,
        "results": results,
    }
    Path("lb22_part4_final8_report.json").write_text(
        json.dumps(out, indent=2), encoding="utf-8"
    )
    print(f"\nALL 8 FINAL HEAVY PAIRS PROVED EXACT UNSAT IN PURE PYTHON 3 STDLIB ({out['solve_time_ms']} ms).", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
