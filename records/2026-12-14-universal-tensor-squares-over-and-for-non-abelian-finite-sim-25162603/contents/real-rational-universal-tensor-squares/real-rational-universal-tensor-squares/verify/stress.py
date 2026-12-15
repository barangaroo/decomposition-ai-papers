#!/usr/bin/env python3
"""Adversarial stress, independent recomputation, boundary, and mutation suite
for verify.py (scope: unconditional outside A_n; alternating groups A_n, n >= 5,
conditional on [Pul26, Theorem 1] and, for n >= 46, [OAI26b]).

Exact integer, rational, and cyclotomic arithmetic (zero floating-point
operations in any mathematical computation). Refuses Python -O.
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import math
import subprocess
import sys
import tempfile
import time
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
if str(BASE_DIR) not in sys.path:
    sys.path.insert(0, str(BASE_DIR))

import verify as V

DATA_DIR = BASE_DIR.parent / "data" / "ctbllib"


# ===========================================================================
# S1: Independent from-scratch matrix construction of SU_3(3) = PSU_3(3)
#     (order 6048, ZERO dependence on CTblLib!)
# ===========================================================================

def stress_s1_su3_3_from_scratch():
    # F_9 = F_3[i]/(i^2 + 1), conjugation (a + b*i)^3 = a - b*i
    F9 = [(a, b) for a in range(3) for b in range(3)]
    Z0, ONE = (0, 0), (1, 0)
    def add(x, y): return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)
    def sub(x, y): return ((x[0] - y[0]) % 3, (x[1] - y[1]) % 3)
    def mul(x, y): return ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)
    def conj(x): return (x[0], (-x[1]) % 3)
    INV = {x: y for x in F9 if x != Z0 for y in F9 if mul(x, y) == ONE}

    def mm(A, B):
        return tuple(
            tuple(
                add(add(mul(A[r][0], B[0][c]), mul(A[r][1], B[1][c])), mul(A[r][2], B[2][c]))
                for c in range(3)
            )
            for r in range(3)
        )
    def mdet(A):
        t0 = mul(A[0][0], sub(mul(A[1][1], A[2][2]), mul(A[1][2], A[2][1])))
        t1 = mul(A[0][1], sub(mul(A[1][0], A[2][2]), mul(A[1][2], A[2][0])))
        t2 = mul(A[0][2], sub(mul(A[1][0], A[2][1]), mul(A[1][1], A[2][0])))
        return add(sub(t0, t1), t2)
    def minv(A):
        return tuple(tuple(conj(A[c][r]) for c in range(3)) for r in range(3))
    def hdot(u, v):
        s = Z0
        for a, b in zip(u, v):
            s = add(s, mul(a, conj(b)))
        return s

    unit_vecs = [
        (v0, v1, v2)
        for v0 in F9 for v1 in F9 for v2 in F9
        if (v0[0]**2 + v0[1]**2 + v1[0]**2 + v1[1]**2 + v2[0]**2 + v2[1]**2) % 3 == 1
    ]
    ortho = {u: [v for v in unit_vecs if hdot(u, v) == Z0] for u in unit_vecs}
    G = []
    for r0 in unit_vecs:
        o0 = ortho[r0]
        o0s = set(o0)
        for r1 in o0:
            for r2 in ortho[r1]:
                if r2 in o0s and mdet((r0, r1, r2)) == ONE:
                    G.append((r0, r1, r2))
    assert len(G) == 6048

    I3 = ((ONE, Z0, Z0), (Z0, ONE, Z0), (Z0, Z0, ONE))
    gens = []
    closure = {I3}
    for g in G:
        if len(closure) == 6048:
            break
        if g not in closure:
            gens.append(g)
            frontier = list(closure)
            while frontier:
                x = frontier.pop()
                for h in gens:
                    y = mm(x, h)
                    if y not in closure:
                        closure.add(y)
                        frontier.append(y)
    ginvs = [minv(h) for h in gens]

    visited = set()
    classes = []
    for g in G:
        if g in visited:
            continue
        cls = {g}
        stack = [g]
        while stack:
            x = stack.pop()
            for h, hi in zip(gens, ginvs):
                y = mm(mm(h, x), hi)
                if y not in cls:
                    cls.add(y)
                    stack.append(y)
        visited |= cls
        classes.append((g, len(cls), cls))

    def mord(g):
        cur, k = g, 1
        while cur != I3:
            cur = mm(cur, g)
            k += 1
        return k

    classes.sort(key=lambda x: (mord(x[0]), x[1]))
    assert len(classes) == 14
    csizes = [sz for _, sz, _ in classes]
    cls_by_el = {x: idx for idx, (_, _, s) in enumerate(classes) for x in s}
    pm2 = [cls_by_el[mm(g, g)] for g, _, _ in classes]

    def ip_cyc(r1, r2):
        val = V.exact_weighted_inner_binf(csizes, r1, [V.cyc_conj(x) for x in r2])
        assert isinstance(val, int) and val % 6048 == 0
        return val // 6048

    def mul_rows(a, b):
        return [V.cyc_mul(a[c], b[c]) for c in range(14)]

    def div_int(v, d):
        if isinstance(v, int):
            assert v % d == 0
            return v // d
        out = {}
        for k, val in v.terms.items():
            assert val % d == 0
            out[k] = val // d
        return V.cyc_from_dict(out)

    def ker_dim_minus_I(A):
        M = [[sub(A[r][c], ONE if r == c else Z0) for c in range(3)] for r in range(3)]
        rank = 0
        for col in range(3):
            piv = next((r for r in range(rank, 3) if M[r][col] != Z0), None)
            if piv is None:
                continue
            M[rank], M[piv] = M[piv], M[rank]
            inv = INV[M[rank][col]]
            M[rank] = [mul(x, inv) for x in M[rank]]
            for r in range(3):
                if r != rank and M[r][col] != Z0:
                    fac = M[r][col]
                    M[r] = [sub(M[r][k], mul(fac, M[rank][k])) for k in range(3)]
            rank += 1
        return 3 - rank

    Z4 = [(1, 0), (0, 1), (2, 0), (0, 2)]
    IPOW = [1, V.cyc_root(1, 4), -1, V.cyc_root(3, 4)]
    weils = []
    for k in range(4):
        row = []
        for g, _, _ in classes:
            s = 0
            for a in range(4):
                d = ker_dim_minus_I(tuple(tuple(mul(Z4[a], g[r][c]) for c in range(3)) for r in range(3)))
                s = V.cyc_add(s, V.cyc_mul(IPOW[(-k * a) % 4], -((-3) ** d)))
            row.append(div_int(s, 4))
        weils.append(row)

    # Steinberg character from action on 28 isotropic lines
    iso_lines = []
    seen_iso = set()
    for v0 in F9:
        for v1 in F9:
            for v2 in F9:
                if (v0, v1, v2) == (Z0, Z0, Z0):
                    continue
                if (v0[0]**2 + v0[1]**2 + v1[0]**2 + v1[1]**2 + v2[0]**2 + v2[1]**2) % 3 == 0:
                    v = (v0, v1, v2)
                    for x in v:
                        if x != Z0:
                            inv = INV[x]
                            v = tuple(mul(inv, c) for c in v)
                            break
                    if v not in seen_iso:
                        seen_iso.add(v)
                        iso_lines.append(v)
    assert len(iso_lines) == 28

    def fixed_iso(g):
        cnt = 0
        for v in iso_lines:
            gv = tuple(add(add(mul(g[r][0], v[0]), mul(g[r][1], v[1])), mul(g[r][2], v[2])) for r in range(3))
            for x in gv:
                if x != Z0:
                    inv = INV[x]
                    gv = tuple(mul(inv, c) for c in gv)
                    break
            if gv == v:
                cnt += 1
        return cnt

    St = [fixed_iso(g) - 1 for g, _, _ in classes]
    known = {"1": [1]*14, "6": weils[0], "7b": weils[1], "7a": weils[2], "7c": weils[3], "27": St}

    def sub_known(vec):
        rem = list(vec)
        for ch in known.values():
            m = ip_cyc(rem, ch)
            if m:
                rem = [V.cyc_sub(rem[c], V.cyc_mul(m, ch[c])) for c in range(14)]
        return rem

    def sym_alt(row):
        return (
            [div_int(V.cyc_add(V.cyc_mul(row[c], row[c]), row[pm2[c]]), 2) for c in range(14)],
            [div_int(V.cyc_sub(V.cyc_mul(row[c], row[c]), row[pm2[c]]), 2) for c in range(14)],
        )

    sy6, al6 = sym_alt(weils[0])
    known["14"] = sub_known(al6)
    known["21a"] = sub_known(sy6)
    _, al7b = sym_alt(weils[1]); known["21b"] = sub_known(al7b)
    _, al7c = sym_alt(weils[3]); known["21c"] = sub_known(al7c)
    known["28a"] = sub_known(mul_rows(weils[0], weils[1]))
    known["28b"] = [V.cyc_conj(x) for x in known["28a"]]

    s32 = None
    for r1 in list(known.values()):
        for r2 in list(known.values()):
            rem = sub_known(mul_rows(r1, r2))
            if rem[0] == 64 and ip_cyc(rem, rem) == 2:
                s32 = rem
                break
        if s32:
            break
    assert s32 is not None
    idx7 = [i for i, (g, _, _) in enumerate(classes) if mord(g) == 7]
    assert len(idx7) == 2
    isqrt7 = V.parse_expr_binf("E(7)+E(7)^2+E(7)^4-E(7)^3-E(7)^5-E(7)^6")
    assert V.cyc_mul(isqrt7, isqrt7) == -7
    c32a, c32b = [], []
    for c in range(14):
        if c == idx7[0]:
            c32a.append(div_int(V.cyc_add(s32[c], isqrt7), 2))
            c32b.append(div_int(V.cyc_sub(s32[c], isqrt7), 2))
        elif c == idx7[1]:
            c32a.append(div_int(V.cyc_sub(s32[c], isqrt7), 2))
            c32b.append(div_int(V.cyc_add(s32[c], isqrt7), 2))
        else:
            c32a.append(div_int(s32[c], 2))
            c32b.append(div_int(s32[c], 2))
    known["32a"] = c32a
    known["32b"] = c32b

    # Full 14x14 exact orthonormality
    names = list(known.keys())
    assert len(names) == 14
    for i, n1 in enumerate(names):
        for j, n2 in enumerate(names):
            assert ip_cyc(known[n1], known[n2]) == (1 if i == j else 0)

    # Every complex irrep fails; St^2 misses only 6; BOTH 28a+28b (HC) and 32a+32b (Singer) cover 14/14!
    for nm, ch in known.items():
        sq = mul_rows(ch, ch)
        assert not all(ip_cyc(sq, v) > 0 for v in known.values())
    st2 = mul_rows(St, St)
    assert [nm for nm, v in known.items() if ip_cyc(st2, v) == 0] == ["6"]

    for a_nm, b_nm in [("28a", "28b"), ("32a", "32b")]:
        vsum = [V.cyc_add(known[a_nm][c], known[b_nm][c]) for c in range(14)]
        assert all(isinstance(x, int) for x in vsum)
        vsq = mul_rows(vsum, vsum)
        mults = [ip_cyc(vsq, known[nm]) for nm in names]
        assert min(mults) == 2
        assert sum(m * known[nm][0] for m, nm in zip(mults, names)) == vsum[0] ** 2
        # Check exact <tau^2, phi_min> == 1
        t2 = mul_rows(known[a_nm], known[a_nm])
        assert ip_cyc(t2, known["6"]) == 1


# ===========================================================================
# S2: Independent from-scratch matrix verification of GL_2(4), A_2, w_0, Phi_t
# ===========================================================================

def stress_s2_gl2_4_and_a2_from_scratch():
    # F_4 = {0, 1, w, w^2} encoded as integers 0, 1, 2, 3 with w^2 = w + 1
    # Addition is XOR! Multiplication table:
    F4_MUL = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    F4_CONJ = [0, 1, 3, 2]  # x -> x^2
    F4_INV = [None, 1, 3, 2]

    def f4_add(a, b): return a ^ b
    def f4_mul(a, b): return F4_MUL[a][b]
    def f4_conj(a): return F4_CONJ[a]

    def m2_mul(A, B):
        return (
            (f4_add(f4_mul(A[0][0], B[0][0]), f4_mul(A[0][1], B[1][0])),
             f4_add(f4_mul(A[0][0], B[0][1]), f4_mul(A[0][1], B[1][1]))),
            (f4_add(f4_mul(A[1][0], B[0][0]), f4_mul(A[1][1], B[1][0])),
             f4_add(f4_mul(A[1][0], B[0][1]), f4_mul(A[1][1], B[1][1]))),
        )
    def m2_det(A):
        return f4_add(f4_mul(A[0][0], A[1][1]), f4_mul(A[0][1], A[1][0]))
    def m2_inv(A):
        d = m2_det(A)
        assert d != 0
        di = F4_INV[d]
        return ((f4_mul(A[1][1], di), f4_mul(A[0][1], di)),
                (f4_mul(A[1][0], di), f4_mul(A[0][0], di)))
    def m2_star(A):
        return ((f4_conj(A[0][0]), f4_conj(A[1][0])),
                (f4_conj(A[0][1]), f4_conj(A[1][1])))
    def m2_w0(A):
        # g -> (g^*)^{-1}
        return m2_inv(m2_star(A))
    def m2_ord(A):
        I2 = ((1, 0), (0, 1))
        cur, k = A, 1
        while cur != I2:
            cur = m2_mul(cur, A)
            k += 1
        return k

    GL2 = [
        ((a, b), (c, d))
        for a in range(4) for b in range(4) for c in range(4) for d in range(4)
        if m2_det(((a, b), (c, d))) != 0
    ]
    assert len(GL2) == 180
    SL2 = [g for g in GL2 if m2_det(g) == 1]
    assert len(SL2) == 60
    D2 = [((z, 0), (0, z)) for z in (1, 2, 3)]

    # 1. Verify w_0 fixes D_2 pointwise!
    for zmat in D2:
        assert m2_w0(zmat) == zmat, f"w_0 did not fix D_2 element {zmat}"

    # 2. Verify conjugacy classes of SL_2(4) and that w_0 SWAPS the two order-5 classes!
    SL2_set = set(SL2)
    sl2_classes = []
    seen = set()
    for g in SL2:
        if g in seen:
            continue
        cls = {m2_mul(m2_mul(h, g), m2_inv(h)) for h in SL2}
        seen |= cls
        sl2_classes.append((m2_ord(g), len(cls), cls))
    sl2_classes.sort(key=lambda x: (x[0], x[1]))
    assert [(o, sz) for o, sz, _ in sl2_classes] == [(1, 1), (2, 15), (3, 20), (5, 12), (5, 12)]
    cls5a, cls5b = sl2_classes[3][2], sl2_classes[4][2]
    assert {m2_w0(g) for g in cls5a} == cls5b
    assert {m2_w0(g) for g in cls5b} == cls5a

    # 3. Verify exact action of SL_2(4) on A_2 (16 Hermitian 2x2 matrices over F_4):
    #    C -> (g^*)^{-1} C g^{-1}
    A2 = [
        ((a, b), (f4_conj(b), d))
        for a in (0, 1) for d in (0, 1) for b in range(4)
    ]
    assert len(A2) == 16
    rk0 = [C for C in A2 if C == ((0, 0), (0, 0))]
    rk1 = [C for C in A2 if C != ((0, 0), (0, 0)) and m2_det(C) == 0]
    rk2 = [C for C in A2 if m2_det(C) != 0]
    assert len(rk0) == 1 and len(rk1) == 5 and len(rk2) == 10

    # Verify SL_2(4) acts transitively on rk1 (stab order 12 ~= A_4) and rk2 (stab order 6 ~= S_3)
    def act_a2(g, C):
        return m2_mul(m2_mul(m2_w0(g), C), m2_inv(g))
    orb1 = {act_a2(g, rk1[0]) for g in SL2}
    orb2 = {act_a2(g, rk2[0]) for g in SL2}
    assert orb1 == set(rk1) and orb2 == set(rk2)
    stab1 = [g for g in SL2 if act_a2(g, rk1[0]) == rk1[0]]
    stab2 = [g for g in SL2 if act_a2(g, rk2[0]) == rk2[0]]
    assert len(stab1) == 12 and len(stab2) == 6
    # Verify stabilizer element-order profiles match A_4 and S_3
    ord_prof1 = sorted(m2_ord(g) for g in stab1)
    ord_prof2 = sorted(m2_ord(g) for g in stab2)
    assert ord_prof1 == [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3]  # A_4
    assert ord_prof2 == [1, 2, 2, 2, 3, 3]                    # S_3

    # 4. Verify exact non-degenerate F_2 pairing Tr(M C) on A_2 and rank-2 character sum:
    #    16 * <psi|_{A_2}, alpha_{I_2}> = psi(0) + 1*psi(rk1) - 2*psi(rk2)
    def tr_mc(M, C):
        P = m2_mul(M, C)
        t = f4_add(P[0][0], P[1][1])
        assert t in (0, 1), f"Trace not in F_2: {t}"
        return t
    # Check non-degeneracy: only M = 0 pairs trivially with all C in A_2
    for M in A2:
        all_zero = all(tr_mc(M, C) == 0 for C in A2)
        assert all_zero == (M == ((0, 0), (0, 0)))
    # Check character alpha_{I_2}(C) = (-1)^{Tr(I_2 C)} sums on rk0, rk1, rk2:
    I2 = ((1, 0), (0, 1))
    s_rk0 = sum(1 if tr_mc(I2, C) == 0 else -1 for C in rk0)
    s_rk1 = sum(1 if tr_mc(I2, C) == 0 else -1 for C in rk1)
    s_rk2 = sum(1 if tr_mc(I2, C) == 0 else -1 for C in rk2)
    assert (s_rk0, s_rk1, s_rk2) == (1, 1, -2)

    # Verify exact dual action M -> g M g^* on Irr(A_2): Tr(M, g^{-1}.C) == Tr(g M g^*, C)
    # across ALL 60 x 16 x 16 = 15,360 (g, M, C) triples and both dual orbits (stab A_4 and stab S_3),
    # and verify all 7 exact induced-character decompositions directly from matrix subgroups stab1, stab2!
    def dual_act(g, M):
        return m2_mul(m2_mul(g, M), m2_star(g))
    dual_triples = 0
    for g in SL2:
        gi = m2_inv(g)
        for M in A2:
            dM = dual_act(g, M)
            for C in A2:
                assert tr_mc(M, act_a2(gi, C)) == tr_mc(dM, C)
                dual_triples += 1
    assert dual_triples == 15360
    assert {dual_act(g, rk1[0]) for g in SL2} == set(rk1)
    assert {dual_act(g, I2) for g in SL2} == set(rk2)
    dual_stab1 = [g for g in SL2 if dual_act(g, rk1[0]) == rk1[0]]
    dual_stab2 = [g for g in SL2 if dual_act(g, I2) == I2]
    assert len(dual_stab1) == 12 and len(dual_stab2) == 6
    assert sorted(m2_ord(g) for g in dual_stab1) == [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3]
    assert sorted(m2_ord(g) for g in dual_stab2) == [1, 2, 2, 2, 3, 3]
    # Direct Frobenius-reciprocity check of all 7 exact decompositions of Lemma 8(2)
    # using the actual matrix stabilizers dual_stab1 (~= A_4) and dual_stab2 (~= S_3) inside SL_2(4):
    phi_p = V.parse_expr_binf("-E(5)^2-E(5)^3")
    phi_m = V.parse_expr_binf("-E(5)-E(5)^4")
    a5_by_cls = {
        "1":  [1, 1, 1, 1, 1],
        "3a": [3, -1, 0, phi_p, phi_m],
        "3b": [3, -1, 0, phi_m, phi_p],
        "4":  [4, 0, 1, -1, -1],
        "5":  [5, 1, -1, 0, 0],
    }
    cls_of_sl2 = {}
    for ci, (_, _, cset) in enumerate(sl2_classes):
        for g in cset:
            cls_of_sl2[g] = ci
    # Conjugacy classes of dual_stab1 (order 12 ~= A_4): 1(1), 2(3), 3A(4), 3B(4)
    st1_classes = []
    seen1 = set()
    for g in dual_stab1:
        if g in seen1:
            continue
        c = {m2_mul(m2_mul(h, g), m2_inv(h)) for h in dual_stab1}
        seen1 |= c
        st1_classes.append((m2_ord(g), len(c), c))
    st1_classes.sort(key=lambda x: (x[0], x[1]))
    assert [(o, sz) for o, sz, _ in st1_classes] == [(1, 1), (2, 3), (3, 4), (3, 4)]
    w3, w3b = V.cyc_root(1, 3), V.cyc_root(2, 3)
    a4_irrs = {"1": [1, 1, 1, 1], "w": [1, 1, w3, w3b], "w2": [1, 1, w3b, w3], "3": [3, -1, 0, 0]}
    exp_a4_mat = {
        "1":  {"1": 1, "3a": 0, "3b": 0, "4": 1, "5": 0},
        "w":  {"1": 0, "3a": 0, "3b": 0, "4": 0, "5": 1},
        "w2": {"1": 0, "3a": 0, "3b": 0, "4": 0, "5": 1},
        "3":  {"1": 0, "3a": 1, "3b": 1, "4": 1, "5": 1},
    }
    for rnm, rvals in a4_irrs.items():
        got = {}
        for cnm, cvals in a5_by_cls.items():
            ip = 0
            for ci_k, (_, _, cset) in enumerate(st1_classes):
                rv_c = V.cyc_conj(rvals[ci_k])
                for g in cset:
                    ip = V.cyc_add(ip, V.cyc_mul(cvals[cls_of_sl2[g]], rv_c))
            assert isinstance(ip, int) and ip % 12 == 0
            got[cnm] = ip // 12
        assert got == exp_a4_mat[rnm], f"Matrix Ind_A4^A5({rnm}) mismatch: {got}"
    # Conjugacy classes of dual_stab2 (order 6 ~= S_3): 1(1), 2(3), 3(2)
    st2_classes = []
    seen2 = set()
    for g in dual_stab2:
        if g in seen2:
            continue
        c = {m2_mul(m2_mul(h, g), m2_inv(h)) for h in dual_stab2}
        seen2 |= c
        st2_classes.append((m2_ord(g), len(c), c))
    st2_classes.sort(key=lambda x: (x[0], x[1]))
    assert [(o, sz) for o, sz, _ in st2_classes] == [(1, 1), (2, 3), (3, 2)]
    s3_irrs = {"1": [1, 1, 1], "sgn": [1, -1, 1], "2": [2, 0, -1]}
    exp_s3_mat = {
        "1":   {"1": 1, "3a": 0, "3b": 0, "4": 1, "5": 1},
        "sgn": {"1": 0, "3a": 1, "3b": 1, "4": 1, "5": 0},
        "2":   {"1": 0, "3a": 1, "3b": 1, "4": 1, "5": 2},
    }
    for rnm, rvals in s3_irrs.items():
        got = {}
        for cnm, cvals in a5_by_cls.items():
            ip = 0
            for ci_k, (_, _, cset) in enumerate(st2_classes):
                rv = rvals[ci_k]
                for g in cset:
                    ip = V.cyc_add(ip, V.cyc_mul(cvals[cls_of_sl2[g]], rv))
            assert isinstance(ip, int) and ip % 6 == 0
            got[cnm] = ip // 6
        assert got == exp_s3_mat[rnm], f"Matrix Ind_S3^A5({rnm}) mismatch: {got}"

    # 5. Verify Phi_t(g_0) = (1/3) sum_{u in mu_3} 4^{dim ker(g_0 - u I_2)} zeta^t(u)
    #    directly on ALL 60 matrices of SL_2(4)!
    def ker_dim_2(M):
        if M == ((0, 0), (0, 0)):
            return 2
        if m2_det(M) == 0:
            return 1
        return 0
    w3, w3b = V.cyc_root(1, 3), V.cyc_root(2, 3)
    z_pows = [[1, 1, 1], [1, w3, w3b], [1, w3b, w3]]
    mu3 = [1, 2, 3]
    for t in (0, 1, 2):
        vals_by_cls = []
        for o, sz, cls in sl2_classes:
            cls_vals = set()
            for g in cls:
                acc = 0
                for iu, u in enumerate(mu3):
                    M = ((f4_add(g[0][0], u), g[0][1]), (g[1][0], f4_add(g[1][1], u)))
                    acc = V.cyc_add(acc, V.cyc_mul(4 ** ker_dim_2(M), z_pows[t][iu]))
                assert isinstance(acc, int) and acc % 3 == 0
                cls_vals.add(acc // 3)
            assert len(cls_vals) == 1
            vals_by_cls.append(next(iter(cls_vals)))
        if t == 0:
            assert vals_by_cls == [6, 2, 3, 1, 1]  # 2*1 + 4
        else:
            assert vals_by_cls == [5, 1, -1, 0, 0]  # 5

    # 6. Independent from-scratch check of GU_3(2) (648 matrices over F_4, k=1 base case of Case 2 Step 3c):
    #    Verify omega_{3,2}^0 is an irreducible character of degree 2 and its z_0=-1 eigenspace W_1
    #    satisfies chi_{W_1}(z, y) = -(-2)^{dim ker(y - z)} on all 9 elements of D_1 x GU_1(2).
    def m3_mul(A, B):
        return tuple(
            tuple(
                f4_add(f4_add(f4_mul(A[r][0], B[0][c]), f4_mul(A[r][1], B[1][c])), f4_mul(A[r][2], B[2][c]))
                for c in range(3)
            )
            for r in range(3)
        )
    def m3_star(A):
        return tuple(tuple(f4_conj(A[c][r]) for c in range(3)) for r in range(3))
    def ker_dim_3(M):
        A = [list(row) for row in M]
        rank = 0
        for col in range(3):
            piv = next((r for r in range(rank, 3) if A[r][col] != 0), None)
            if piv is None:
                continue
            A[rank], A[piv] = A[piv], A[rank]
            inv = F4_INV[A[rank][col]]
            A[rank] = [f4_mul(x, inv) for x in A[rank]]
            for r in range(3):
                if r != rank and A[r][col] != 0:
                    fac = A[r][col]
                    A[r] = [f4_add(A[r][k], f4_mul(fac, A[rank][k])) for k in range(3)]
            rank += 1
        return 3 - rank

    # Build GU_3(2) in the orthonormal basis (order 2^3*(2+1)*(4-1)*(8+1) = 648)
    def hdot3(u, v):
        s = 0
        for a, b in zip(u, v):
            s = f4_add(s, f4_mul(a, f4_conj(b)))
        return s
    u3 = [(a, b, c) for a in range(4) for b in range(4) for c in range(4) if hdot3((a, b, c), (a, b, c)) == 1]
    o3 = {u: [v for v in u3 if hdot3(u, v) == 0] for u in u3}
    GU3 = []
    for r0 in u3:
        o0s = set(o3[r0])
        for r1 in o3[r0]:
            for r2 in o3[r1]:
                if r2 in o0s:
                    GU3.append((r0, r1, r2))
    assert len(GU3) == 648

    def omega_3_2_0(M):
        s = 0
        for u in mu3:
            Mu = tuple(tuple(f4_add(M[r][c], u if r == c else 0) for c in range(3)) for r in range(3))
            s += (-2) ** ker_dim_3(Mu)
        assert s % 3 == 0
        return -s // 3

    # Verify <omega_{3,2}^0, omega_{3,2}^0>_{GU_3(2)} == 1 and degree == 2
    assert omega_3_2_0(((1, 0, 0), (0, 1, 0), (0, 0, 1))) == 2
    norm_sq = sum(omega_3_2_0(g) ** 2 for g in GU3)
    assert norm_sq == 648, f"GU_3(2) omega_3_2^0 norm^2={norm_sq} != 648"

    # Verify h = diag(z, y, z) and z_0 preserve J_1 = [[0,0,1],[0,1,0],[1,0,0]],
    # and chi_{W_1}(z, y) = (1/2)(omega(h) - omega(h*z_0)) = -(-2)^{dim ker(y - z)} on D_1 x GU_1(2)
    J1_mat = ((0, 0, 1), (0, 1, 0), (1, 0, 0))
    z0_mat = ((1, 0, 1), (0, 1, 0), (0, 0, 1))
    assert m3_mul(m3_mul(m3_star(z0_mat), J1_mat), z0_mat) == J1_mat
    for z in mu3:
        for y in mu3:
            h = ((z, 0, 0), (0, y, 0), (0, 0, z))
            assert m3_mul(m3_mul(m3_star(h), J1_mat), h) == J1_mat
            hz0 = m3_mul(h, z0_mat)
            diff = omega_3_2_0(h) - omega_3_2_0(hz0)
            assert diff % 2 == 0
            chi_w1 = diff // 2
            d_z = 1 if y == z else 0
            assert chi_w1 == -((-2) ** d_z), f"chi_W1({z},{y})={chi_w1} != {-((-2)**d_z)}"

    # 7. Explicit k=1 (m=5) matrix verification of Proposition 9 Step 3c:
    #    (a) E_1 (8 matrices in GU_3(2)), U_2 (256 matrices in GU_5(2)), K_alpha (8 matrices in Z(U_2));
    #    (b) explicit map Phi_tilde: E_1 x E_1 -> U_2/K_alpha is a surjective group homomorphism
    #        with kernel {(1,1), (z_0, z_0)} and is (D_2 x GU_1(2))-equivariant;
    #    (c) exact 2x2 matrix representation rho_1: (D_1 x GU_1(2)) ltimes E_1 -> GL_2(Q(i))
    #        matches the z_0=-1 projection of omega_{3,2}^0 on all 72 elements of P_1', and
    #        (rho_1 boxtimes rho_1) o Delta descends via Phi to a genuine 4x4 matrix homomorphism
    #        on (D_2 x GU_1(2)) ltimes E_alpha (order 288) with trace 4^{dim ker(y - z)} on H_2.
    def m5_mul(A, B):
        return tuple(
            tuple(
                f4_add(
                    f4_add(f4_mul(A[r][0], B[0][c]), f4_mul(A[r][1], B[1][c])),
                    f4_add(
                        f4_add(f4_mul(A[r][2], B[2][c]), f4_mul(A[r][3], B[3][c])),
                        f4_mul(A[r][4], B[4][c]),
                    ),
                )
                for c in range(5)
            )
            for r in range(5)
        )
    def m5_star(A):
        return tuple(tuple(f4_conj(A[c][r]) for c in range(5)) for r in range(5))
    J2_5 = (
        (0, 0, 0, 1, 0),
        (0, 0, 0, 0, 1),
        (0, 0, 1, 0, 0),
        (1, 0, 0, 0, 0),
        (0, 1, 0, 0, 0),
    )

    def make_e1(v, c):
        return ((1, f4_conj(v), c), (0, 1, v), (0, 0, 1))
    E1_elems = []
    for v in range(4):
        vv = f4_mul(f4_conj(v), v)
        for c in range(4):
            if f4_add(f4_add(c, f4_conj(c)), vv) == 0:
                M = make_e1(v, c)
                assert m3_mul(m3_mul(m3_star(M), J1_mat), M) == J1_mat
                E1_elems.append(((v, c), M))
    assert len(E1_elems) == 8
    E1_set = {M for _, M in E1_elems}
    E1_id = make_e1(0, 0)
    for _, A in E1_elems:
        for _, B in E1_elems:
            assert m3_mul(A, B) in E1_set
    E1_center = {M for _, M in E1_elems if all(m3_mul(M, B) == m3_mul(B, M) for _, B in E1_elems)}
    assert E1_center == {E1_id, z0_mat}

    def make_u2(v1, v2, c11, c12, c21, c22):
        return (
            (1, 0, f4_conj(v1), c11, c12),
            (0, 1, f4_conj(v2), c21, c22),
            (0, 0, 1, v1, v2),
            (0, 0, 0, 1, 0),
            (0, 0, 0, 0, 1),
        )
    U2_set = set()
    for v1 in range(4):
        v11 = f4_mul(f4_conj(v1), v1)
        for v2 in range(4):
            v22 = f4_mul(f4_conj(v2), v2)
            v21 = f4_mul(f4_conj(v2), v1)
            for c11 in range(4):
                if f4_add(f4_add(c11, f4_conj(c11)), v11) != 0:
                    continue
                for c22 in range(4):
                    if f4_add(f4_add(c22, f4_conj(c22)), v22) != 0:
                        continue
                    for c12 in range(4):
                        c21 = f4_add(f4_conj(c12), v21)
                        M = make_u2(v1, v2, c11, c12, c21, c22)
                        assert m5_mul(m5_mul(m5_star(M), J2_5), M) == J2_5
                        U2_set.add(M)
    assert len(U2_set) == 256
    K_alpha = {
        make_u2(0, 0, a, b, f4_conj(b), a)
        for a in (0, 1)
        for b in range(4)
    }
    assert len(K_alpha) == 8 and K_alpha.issubset(U2_set)
    # Verify K_alpha <= Z(U_2) and partition U_2 into 32 cosets of K_alpha
    for kmat in K_alpha:
        for umat in U2_set:
            assert m5_mul(kmat, umat) == m5_mul(umat, kmat)
    coset_of = {}
    cosets = []
    for umat in U2_set:
        if umat in coset_of:
            continue
        c = frozenset(m5_mul(umat, kmat) for kmat in K_alpha)
        assert len(c) == 8
        cosets.append(c)
        for x in c:
            coset_of[x] = c
    assert len(cosets) == 32

    def phi_tilde(e1_vc, e2_vc):
        (v1, c1), (v2, c2) = e1_vc, e2_vc
        v21 = f4_mul(f4_conj(v2), v1)
        return coset_of[make_u2(v1, v2, c1, 0, v21, c2)]

    # Verify Phi_tilde: E_1 x E_1 -> U_2/K_alpha is a surjective homomorphism with ker = {(1,1),(z0,z0)}
    E1_by_mat = {M: vc for vc, M in E1_elems}
    coset_id = coset_of[make_u2(0, 0, 0, 0, 0, 0)]
    phi_images = {}
    phi_ker = set()
    for vc1, M1 in E1_elems:
        for vc2, M2 in E1_elems:
            img = phi_tilde(vc1, vc2)
            phi_images[(M1, M2)] = img
            if img == coset_id:
                phi_ker.add((M1, M2))
    assert len(set(phi_images.values())) == 32
    assert phi_ker == {(E1_id, E1_id), (z0_mat, z0_mat)}
    for _, A1 in E1_elems:
        for _, A2 in E1_elems:
            repA = next(iter(phi_images[(A1, A2)]))
            for _, B1 in E1_elems:
                for _, B2 in E1_elems:
                    repB = next(iter(phi_images[(B1, B2)]))
                    prod_lhs = coset_of[m5_mul(repA, repB)]
                    prod_rhs = phi_images[(m3_mul(A1, B1), m3_mul(A2, B2))]
                    assert prod_lhs == prod_rhs

    # Verify (D_2 x GU_1(2))-equivariance across all 9 x 64 = 576 triples
    def make_h1(z, y):
        return ((z, 0, 0), (0, y, 0), (0, 0, z))
    def make_h2(z, y):
        return (
            (z, 0, 0, 0, 0),
            (0, z, 0, 0, 0),
            (0, 0, y, 0, 0),
            (0, 0, 0, z, 0),
            (0, 0, 0, 0, z),
        )
    for z in mu3:
        z_inv = F4_INV[z]
        for y in mu3:
            y_inv = F4_INV[y]
            h1, h1_inv = make_h1(z, y), make_h1(z_inv, y_inv)
            h2, h2_inv = make_h2(z, y), make_h2(z_inv, y_inv)
            assert m5_mul(m5_mul(m5_star(h2), J2_5), h2) == J2_5
            for _, M1 in E1_elems:
                cM1 = m3_mul(m3_mul(h1, M1), h1_inv)
                for _, M2 in E1_elems:
                    cM2 = m3_mul(m3_mul(h1, M2), h1_inv)
                    rep = next(iter(phi_images[(M1, M2)]))
                    lhs = coset_of[m5_mul(m5_mul(h2, rep), h2_inv)]
                    rhs = phi_images[(cM1, cM2)]
                    assert lhs == rhs

    # Construct exact 2x2 matrix rep rho_1: (D_1 x GU_1(2)) ltimes E_1 -> GL_2(Q(i)) (Fraction pairs)
    from fractions import Fraction as Fr
    def qi_add(a, b): return (a[0] + b[0], a[1] + b[1])
    def qi_mul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    def qm_mul(A, B):
        n = len(A)
        return tuple(
            tuple(
                (
                    sum(qi_mul(A[r][k], B[k][c])[0] for k in range(n)),
                    sum(qi_mul(A[r][k], B[k][c])[1] for k in range(n)),
                )
                for c in range(n)
            )
            for r in range(n)
        )
    def qm_tr(A):
        return (sum(A[i][i][0] for i in range(len(A))), sum(A[i][i][1] for i in range(len(A))))
    def qm_kron(A, B):
        na, nb = len(A), len(B)
        return tuple(
            tuple(
                qi_mul(A[r // nb][c // nb], B[r % nb][c % nb])
                for c in range(na * nb)
            )
            for r in range(na * nb)
        )
    Z0, ONE, MONE = (Fr(0), Fr(0)), (Fr(1), Fr(0)), (Fr(-1), Fr(0))
    II, MII = (Fr(0), Fr(1)), (Fr(0), Fr(-1))
    I2_q = ((ONE, Z0), (Z0, ONE))
    mI2_q = ((MONE, Z0), (Z0, MONE))
    Q_I = ((II, Z0), (Z0, MII))
    Q_J = ((Z0, ONE), (MONE, Z0))
    Q_K = ((Z0, II), (II, Z0))
    # Map E_1 ~= Q_8 explicitly: e(0,0)->I2, e(0,1)->-I2, and e(1,w), e(w,w), e(w^2,w) -> Q_I, Q_J, Q_K
    # Check w (=2) satisfies w + w^2 + 1 = 0, so (v, w) for v in {1, 2, 3} are the three pairs {+-I, +-J, +-K}.
    # Check conjugation by h1(z, y) sends e(v, c) -> e(z^{-1} y v, c): multiplying v by w (=2) cycles 1 -> 2 -> 3 -> 1,
    # while (-C) = -1/2(I2 + I + J + K) satisfies (-C) Q_I (-C)^{-1} = Q_J, Q_J -> Q_K, Q_K -> Q_I and (-C)^3 = I2, Tr(-C) = -1!
    mh = Fr(-1, 2)
    ph = Fr(1, 2)
    negC = (
        ((mh, mh), (mh, mh)),
        ((ph, mh), (mh, ph)),
    )
    negC2 = qm_mul(negC, negC)
    assert qm_mul(negC2, negC) == I2_q and qm_tr(negC) == (Fr(-1), Fr(0))
    # Verify e(1,2) * e(2,2) in E_1 to match sign of Q_I * Q_J = Q_K!
    # In E_1: e(1,2) * e(2,2) = e(1+2, 2+2+(1,2)) = e(3, 1*2 = 2) -> e(3,2)! So e(1,2)->I, e(2,2)->J, e(3,2)->K!
    rho_E1 = {
        make_e1(0, 0): I2_q,
        make_e1(0, 1): mI2_q,
        make_e1(1, 2): Q_I,
        make_e1(1, 3): qm_mul(mI2_q, Q_I),
        make_e1(2, 2): Q_J,
        make_e1(2, 3): qm_mul(mI2_q, Q_J),
        make_e1(3, 2): Q_K,
        make_e1(3, 3): qm_mul(mI2_q, Q_K),
    }
    assert set(rho_E1.keys()) == E1_set
    rho_H1_map = {1: I2_q, 2: negC, 3: negC2}  # keyed by z^{-1} * y in {1, w=2, w^2=3}
    P1_elems = []
    rho_P1 = {}
    for z in mu3:
        for y in mu3:
            h1 = make_h1(z, y)
            rh = rho_H1_map[f4_mul(F4_INV[z], y)]
            for _, em in E1_elems:
                g = m3_mul(h1, em)
                rg = qm_mul(rh, rho_E1[em])
                P1_elems.append(g)
                rho_P1[g] = rg
                # Verify trace equals (1/2)(omega_{3,2}^0(g) - omega_{3,2}^0(g*z_0)) on ALL 72 elements!
                w_proj = omega_3_2_0(g) - omega_3_2_0(m3_mul(g, z0_mat))
                assert w_proj % 2 == 0 and qm_tr(rg) == (Fr(w_proj // 2), Fr(0))
    assert len(rho_P1) == 72
    # Verify rho_1 is an exact group homomorphism on all 72 x 72 = 5,184 pairs!
    for g1 in P1_elems:
        r1 = rho_P1[g1]
        for g2 in P1_elems:
            assert qm_mul(r1, rho_P1[g2]) == rho_P1[m3_mul(g1, g2)]

    # Descend (rho_1 boxtimes rho_1) o Delta via Phi to a genuine 4x4 rep rho_alpha on H_2 ltimes E_alpha (order 288)
    I4_q = qm_kron(I2_q, I2_q)
    mI4_q = qm_kron(mI2_q, I2_q)
    assert qm_kron(rho_E1[z0_mat], rho_E1[z0_mat]) == I4_q
    rho_Ealpha = {}
    for (_, M1) in E1_elems:
        for (_, M2) in E1_elems:
            c = phi_images[(M1, M2)]
            mat4 = qm_kron(rho_E1[M1], rho_E1[M2])
            if c in rho_Ealpha:
                assert rho_Ealpha[c] == mat4  # well-defined on E_1 * E_1 = E_alpha
            else:
                rho_Ealpha[c] = mat4
    assert len(rho_Ealpha) == 32
    z_alpha = coset_of[make_u2(0, 0, 1, 0, 0, 0)]
    assert rho_Ealpha[z_alpha] == mI4_q
    rho_H2 = {}
    for z in mu3:
        for y in mu3:
            rh1 = rho_H1_map[f4_mul(F4_INV[z], y)]
            rh2 = qm_kron(rh1, rh1)
            rho_H2[(z, y)] = rh2
            d_z = 1 if y == z else 0
            assert qm_tr(rh2) == (Fr(4 ** d_z), Fr(0))
    # Verify exact semidirect-product homomorphism on all 9 x 32 = 288 elements of H_2 ltimes E_alpha
    # Check both E_alpha x E_alpha (1024 pairs) and H_2-conjugation on E_alpha (9 x 32 = 288 pairs)
    for c1 in cosets:
        rep1 = next(iter(c1))
        for c2 in cosets:
            rep2 = next(iter(c2))
            assert qm_mul(rho_Ealpha[c1], rho_Ealpha[c2]) == rho_Ealpha[coset_of[m5_mul(rep1, rep2)]]
    for z in mu3:
        z_inv = F4_INV[z]
        for y in mu3:
            y_inv = F4_INV[y]
            h2, h2_inv = make_h2(z, y), make_h2(z_inv, y_inv)
            rh2 = rho_H2[(z, y)]
            rh2_inv = rho_H2[(z_inv, y_inv)]
            assert qm_mul(rh2, rh2_inv) == I4_q
            for c in cosets:
                rep = next(iter(c))
                c_conj = coset_of[m5_mul(m5_mul(h2, rep), h2_inv)]
                assert qm_mul(qm_mul(rh2, rho_Ealpha[c]), rh2_inv) == rho_Ealpha[c_conj]


# ===========================================================================
# S3: Finite-field & Singer-torus checks for ALL (m, q) families
# ===========================================================================

def stress_s3_algebraic_identities():
    # 1. Singer torus gcd, parity, and proper-subfield exclusion for odd m in [3,25], q in [2,25]
    for m in range(3, 27, 2):
        for q in range(2, 26):
            if math.gcd(m, q + 1) != 1 or (m, q) == (3, 2):
                continue
            T_ord = (q ** m + 1) // (q + 1)
            assert (q ** m + 1) % (q + 1) == 0
            assert T_ord % 2 == 1, f"Singer torus order even at m={m}, q={q}"
            assert math.gcd(T_ord, q + 1) == 1, f"gcd(|T|, q+1) != 1 at m={m}, q={q}"
            # Generator s of T_ord cannot lie in any proper subfield F_{q^{2d}} (d | m, d < m)
            for d in range(1, m):
                if m % d == 0:
                    assert T_ord > (q ** d + 1), f"T_ord <= q^d+1 at m={m}, q={q}, d={d}"

    # 2. Case 2 (q = 2, m >= 5 odd, gcd(m, 3) = 1):
    #    Check exact torus arithmetic in T_k = {x in F_{2^{2k}}^* : x^{2^k+1} = 1}
    #    for k = m - 4 in {1, 3, 7, 9, 13, 15} (both 3 | k and 3 nmid k, including composite k=9, 15!)
    for m in [5, 7, 11, 13, 17, 19]:
        assert m % 2 == 1 and math.gcd(m, 3) == 1
        k = m - 4
        # T_k is cyclic of order N = 2^k + 1; Z = unique subgroup of order 3 (elements i * (N // 3))
        N = 2 ** k + 1
        assert N % 3 == 0
        # Eigenvalues of x^j (0 <= j < N) are {x^{j * (-2)^t mod N} : 0 <= t < k}
        # Verify x^j has an eigenvalue in Z (= {0, N//3, 2*N//3} mod N) IFF j itself is in Z!
        Z_set = {0, N // 3, 2 * (N // 3)}
        for j in range(N):
            eigs = {(j * pow(-2, t, N)) % N for t in range(k)}
            has_z_eig = bool(eigs & Z_set)
            assert has_z_eig == (j in Z_set), f"Failed Z-eig check at m={m}, k={k}, j={j}"
        # Determinant on T_k is norm x -> x^{(2^k+1)/3} = x^{N//3}
        norm_exp = sum((-2) ** t for t in range(k))
        assert norm_exp == N // 3
        # Check sum_{j in T_k \ Z} zeta^r(det(x^j)) for r in {1, 2}
        w3, w3b = V.cyc_root(1, 3), V.cyc_root(2, 3)
        z_vals = [1, w3, w3b]
        for r in (1, 2):
            tot = 0
            z_sum = 0
            for j in range(N):
                # det(x^j) = (x^{N//3})^j -> discrete log in Z/3Z is j mod 3!
                v = z_vals[(r * j) % 3]
                tot = V.cyc_add(tot, v)
                if j in Z_set:
                    z_sum = V.cyc_add(z_sum, v)
            assert tot == 0
            if k % 3 == 0:
                assert z_sum == 3
                assert V.cyc_sub(tot, z_sum) == -3
            else:
                assert z_sum == 0


# ===========================================================================
# B1-B5: Boundary & negative tests on exact CTblLib tables
# ===========================================================================

def stress_boundary_and_negative_tests():
    cache = {}
    def get_tbl(fn, gid):
        if fn not in cache:
            cache[fn] = (DATA_DIR / fn).read_text(encoding="utf-8", errors="replace")
        cent, pm2, raw = V.parse_mot_raw(cache[fn], gid)
        order, csizes, chars = V.decode_table_binf(cent, raw, gid)
        conj_chars = [[V.cyc_conj(x) for x in r] for r in chars]
        return order, csizes, chars, conj_chars, pm2

    # B1: ALL real HC characters fail (miss phi_min)
    real_hc_fails = [
        ("ctounit2.tbl", "U3(4)", [14], 2),
        ("ctounit2.tbl", "U3(7)", [25, 26], 2),
        ("ctounit2.tbl", "U3(9)", [34, 35, 36], 2),
        ("ctounit3.tbl", "U5(2)", [40], 2),
        ("ctounit6.tbl", "U7(2)", [223], 2),
    ]
    for fn, gid, bad_idxs, phi_1 in real_hc_fails:
        order, csizes, chars, conj_chars, _ = get_tbl(fn, gid)
        for idx1 in bad_idxs:
            ch = chars[idx1 - 1]
            assert ch == conj_chars[idx1 - 1], f"{gid} chi_{idx1} expected real"
            sq = [V.cyc_mul(x, x) for x in ch]
            assert V.exact_weighted_inner_binf(csizes, sq, conj_chars[phi_1 - 1]) == 0

    # B2: Bad-residue non-real HC characters in U3(7) (chi_27,28) & U3(9) (chi_41..44) fail <tau^2, phi_min> == 0,
    #     while ALL generator-order P_1-HC witnesses in U3(7) (chi_37..44, cond=48) and U3(9) (chi_53..68, cond=80) succeed!
    for gid, bad_idxs, gen_idxs, exp_cond in [
        ("U3(7)", [27, 28], list(range(37, 45)), 48),
        ("U3(9)", [41, 42, 43, 44], list(range(53, 69)), 80),
    ]:
        order, csizes, chars, conj_chars, _ = get_tbl("ctounit2.tbl", gid)
        k = len(chars)
        for idx1 in bad_idxs:
            ch = chars[idx1 - 1]
            assert ch != conj_chars[idx1 - 1]
            t2 = [V.cyc_mul(x, x) for x in ch]
            assert V.exact_weighted_inner_binf(csizes, t2, conj_chars[1]) == 0
            vr = [V.cyc_add(ch[c], conj_chars[idx1 - 1][c]) for c in range(k)]
            vr2 = [V.cyc_mul(x, x) for x in vr]
            assert V.exact_weighted_inner_binf(csizes, vr2, conj_chars[1]) == 0
        for idx1 in gen_idxs:
            ch = chars[idx1 - 1]
            assert ch != conj_chars[idx1 - 1]
            cond, _ = V.galois_orbit_binf(ch)
            assert cond == exp_cond, f"{gid} chi_{idx1}: cond={cond} != {exp_cond}"
            t2 = [V.cyc_mul(x, x) for x in ch]
            assert V.exact_weighted_inner_binf(csizes, t2, conj_chars[1]) == order
            vr = [V.cyc_add(ch[c], conj_chars[idx1 - 1][c]) for c in range(k)]
            V.check_square_universal_binf(order, csizes, chars, conj_chars, vr, gid, f"gen-HC chi_{idx1}")

    # B2b: Exhaustive check of EVERY non-real character of the Harish-Chandra witness degree
    #      across all 7 exceptional PSU_m(q) tables: the failing set is literally the bad-residue
    #      classes (q+1) | 2d excluded by Proposition 7 (PSU_3(7) chi_27..28 and PSU_3(9) chi_41..44).
    expected_hc_deg_fails = {
        "U3(3)": [],
        "U3(4)": [],
        "U3(7)": [27, 28],
        "U3(9)": [41, 42, 43, 44],
        "U5(2)": [],
        "U5(3)": [],
        "U7(2)": [],
    }
    failed_by_gid = {}
    for disp, gid, fn, m, q, is_exc, hc_idx, _ in V.UNITARY_SPECS:
        if not is_exc:
            continue
        order, csizes, chars, conj_chars, _ = get_tbl(fn, gid)
        k = len(chars)
        hc_deg = chars[hc_idx - 1][0]
        failed = []
        nonreal_of_deg = 0
        for i in range(k):
            if chars[i][0] != hc_deg or chars[i] == conj_chars[i]:
                continue
            nonreal_of_deg += 1
            vr = [V.cyc_add(chars[i][c], conj_chars[i][c]) for c in range(k)]
            vr2 = [V.cyc_mul(x, x) for x in vr]
            if any(V.exact_weighted_inner_binf(csizes, vr2, conj_chars[j]) == 0 for j in range(k)):
                failed.append(i + 1)
        assert nonreal_of_deg >= 2, f"{gid}: expected >=2 non-real chars of HC degree {hc_deg}"
        assert failed == expected_hc_deg_fails[gid], (
            f"{gid}: HC-degree failures {failed} != {expected_hc_deg_fails[gid]}"
        )
        failed_by_gid[gid] = set(failed)

    # B2c: Explicit parameter identification d (mod q^2-1) for ALL 62 Harish-Chandra
    #      characters across U3(3), U3(4), U3(7), U3(9) via exact involution value
    #      (q+1)*(-1)^d (odd q; 1 for q=4) and regular semisimple class multiset (|C_G(g)| = q^2-1).
    def _canon_cyc(x):
        return (0, x) if isinstance(x, int) else (1, tuple(sorted(x.terms.items())))

    txt_u2 = (DATA_DIR / "ctounit2.tbl").read_text(encoding="utf-8", errors="replace")
    expected_d_min = {
        "U3(3)": {11: 1, 12: 1},
        "U3(4)": {14: 5, 15: 1},
        "U3(7)": {27: 4, 28: 4, 29: 2, 33: 3, 37: 1},
        "U3(9)": {37: 4, 41: 5, 45: 2, 53: 1},
    }
    total_hc_param_checked = 0
    real_hc_param_checked = 0
    nonreal_hc_param_checked = 0
    for gid, q in [("U3(3)", 3), ("U3(4)", 4), ("U3(7)", 7), ("U3(9)", 9)]:
        cent, pm2, raw = V.parse_mot_raw(txt_u2, gid)
        order, csizes, chars = V.decode_table_binf(cent, raw, gid)
        _, _, _, conj_chars, _ = get_tbl("ctounit2.tbl", gid)
        N = q * q - 1
        reg_cls = [i for i, c in enumerate(cent) if c == N]
        inv_idx = next(i for i in range(1, len(pm2)) if pm2[i] == 1)
        hc_deg = q ** 3 + 1
        valid_ks = [k_i for k_i in range(N) if len({k_i % N, (-q * k_i) % N, ((q - 1) * k_i) % N}) == 3]
        seen_k = set()
        rep_ks = []
        for k_i in valid_ks:
            pair = (min(k_i, (-q * k_i) % N), max(k_i, (-q * k_i) % N))
            if pair not in seen_k:
                seen_k.add(pair)
                rep_ks.append(k_i)
        assert len(rep_ks) == len(reg_cls)
        pred_by_d = {}
        for d_val in range(1, N):
            if (d_val * (q + 1)) % N == 0:
                continue
            pair = (min(d_val, (-q * d_val) % N), max(d_val, (-q * d_val) % N))
            if pair in pred_by_d:
                continue
            mset = tuple(sorted(
                _canon_cyc(V.cyc_add(V.cyc_root((d_val * k_i) % N, N), V.cyc_root(((-q * d_val) * k_i) % N, N)))
                for k_i in rep_ks
            ))
            iv = (q + 1) * ((-1) ** d_val) if q % 2 == 1 else 1
            pred_by_d[pair] = (iv, mset)
        hc_rows = [(idx + 1, ch) for idx, ch in enumerate(chars) if ch[0] == hc_deg]
        assert len(hc_rows) == len(pred_by_d)
        for idx1, ch in hc_rows:
            obs_mset = tuple(sorted(_canon_cyc(ch[c]) for c in reg_cls))
            obs_iv = ch[inv_idx]
            hits = [pair for pair, (iv, mset) in pred_by_d.items() if iv == obs_iv and mset == obs_mset]
            assert len(hits) >= 1, f"{gid} chi_{idx1}: no HC parameter d matched"
            # Assert generator-equivalence uniqueness: all matching {d, -qd} pairs lie in ONE gcd(d, N) class,
            # share the same (q+1)|2d residue status, and match the exact Galois-orbit size of the character row!
            _, g_orb = V.galois_orbit_binf(ch)
            assert len(hits) == len(g_orb), (
                f"{gid} chi_{idx1}: {len(hits)} matching pairs != |Gal|={len(g_orb)}"
            )
            gcds = {math.gcd(p[0], N) for p in hits}
            assert len(gcds) == 1, f"{gid} chi_{idx1}: multiple gcd classes {gcds} in {hits}"
            bad_res_flags = {((2 * p[0]) % (q + 1) == 0) for p in hits}
            assert len(bad_res_flags) == 1, f"{gid} chi_{idx1}: mixed bad-residue status in {hits}"
            is_real = (ch == conj_chars[idx1 - 1])
            real_flags = {(((2 * p[0]) % N == 0) or (((q - 1) * p[0]) % N == 0)) for p in hits}
            assert real_flags == {is_real}, (
                f"{gid} chi_{idx1}: reality mismatch real={is_real} vs param flags={real_flags}"
            )
            is_bad_res = next(iter(bad_res_flags))
            if is_real:
                assert is_bad_res, f"{gid} chi_{idx1}: real HC char expected (q+1)|2d"
                real_hc_param_checked += 1
            else:
                assert is_bad_res == (idx1 in failed_by_gid[gid]), (
                    f"{gid} chi_{idx1}: bad_res={is_bad_res} != failed={idx1 in failed_by_gid[gid]}"
                )
                nonreal_hc_param_checked += 1
            if idx1 in expected_d_min[gid]:
                got_min_d = min(p[0] for p in hits)
                assert got_min_d == expected_d_min[gid][idx1], (
                    f"{gid} chi_{idx1}: min d={got_min_d} != {expected_d_min[gid][idx1]}"
                )
            total_hc_param_checked += 1
    assert total_hc_param_checked == 62 and real_hc_param_checked == 6 and nonreal_hc_param_checked == 56

    # B3: J3 chi_9 (deg 816) has ONLY EVEN multiplicities in the square of EVERY
    #     rational-valued character (verified across all 14 distinct Galois-orbit sums of J3;
    #     cross terms 2*a*b are automatically even).
    order, csizes, chars, conj_chars, _ = get_tbl("ctoconja.tbl", "J3")
    c9 = chars[8]
    assert c9[0] == 816 and all(isinstance(x, int) for x in c9)
    seen_orbs = set()
    j3_orbit_sums = []
    for r in chars:
        _, orb = V.galois_orbit_binf(r)
        s_vec = [0] * len(chars)
        for o_row in orb:
            s_vec = [V.cyc_add(s_vec[c], o_row[c]) for c in range(len(chars))]
        assert all(isinstance(x, int) for x in s_vec)
        key = tuple(s_vec)
        if key not in seen_orbs:
            seen_orbs.add(key)
            j3_orbit_sums.append(s_vec)
    assert len(j3_orbit_sums) == 14, f"Expected 14 rational Galois-orbit sums in J3, got {len(j3_orbit_sums)}"
    for s_vec in j3_orbit_sums:
        ip = sum(csizes[c] * (s_vec[c] * s_vec[c]) * c9[c] for c in range(len(chars)))
        assert ip % order == 0 and (ip // order) % 2 == 0

    # B4: ALL 64 Singer-torus cuspidal characters across ALL 7 exceptional unitary groups work,
    #     including all 776 exact Singer/non-unipotent Weil pairings (<tb, omega^k> = <t2, omega^k> = 1)!
    total_singer = 0
    total_singer_weil_pairings = 0
    for disp, gid, fn, m, q, is_exc, _, _ in V.UNITARY_SPECS:
        if not is_exc:
            continue
        order, csizes, chars, conj_chars, _ = get_tbl(fn, gid)
        k = len(chars)
        d_sing = V.expected_singer_degree(m, q)
        d_phi = (q ** m - q) // (q + 1)
        d_weil_nu = (q ** m + 1) // (q + 1)
        phi_idx = next(i for i in range(k) if chars[i][0] == d_phi)
        weil_nu_idxs = [i for i in range(k) if chars[i][0] == d_weil_nu]
        assert len(weil_nu_idxs) == q
        st_deg = q ** (m * (m - 1) // 2)
        st_idx = next(i for i in range(k) if chars[i][0] == st_deg)
        st2 = [chars[st_idx][c] ** 2 for c in range(k)]
        st2_m = []
        for j in range(k):
            ip_st = V.exact_weighted_inner_binf(csizes, st2, conj_chars[j])
            assert ip_st % order == 0
            st2_m.append(ip_st // order)

        sing_idxs = [i for i in range(k) if chars[i][0] == d_sing]
        assert len(sing_idxs) >= 2
        for si in sing_idxs:
            tau = chars[si]
            tc = conj_chars[si]
            assert tau != tc
            t2 = [V.cyc_mul(x, x) for x in tau]
            tb = [V.cyc_mul(tau[c], tc[c]) for c in range(k)]
            assert V.exact_weighted_inner_binf(csizes, t2, conj_chars[phi_idx]) == order
            for wi in weil_nu_idxs:
                assert V.exact_weighted_inner_binf(csizes, tb, conj_chars[wi]) == order
                assert V.exact_weighted_inner_binf(csizes, t2, conj_chars[wi]) == order
                total_singer_weil_pairings += 2
            # B5: Verify tau*bar >= St^2 on every single irrep!
            for j in range(k):
                ip_tb = V.exact_weighted_inner_binf(csizes, tb, conj_chars[j])
                assert ip_tb % order == 0
                mtb = ip_tb // order
                assert mtb >= st2_m[j], f"{gid} chi_{si+1}: <tb, chi_{j+1}>={mtb} < <St^2>={st2_m[j]}"
            vr = [V.cyc_add(tau[c], tc[c]) for c in range(k)]
            V.check_square_universal_binf(order, csizes, chars, conj_chars, vr, gid, f"all-Sing chi_{si+1}")
            total_singer += 1
    assert total_singer == 64, f"Expected 64 Singer chars, checked {total_singer}"
    assert total_singer_weil_pairings == 776, (
        f"Expected 776 Singer-Weil pairings, checked {total_singer_weil_pairings}"
    )


# ===========================================================================
# M1-M13: 13 Adversarial Mutation Tests (EVERY ONE MUST FAIL WITH EXPECTED REASON!)
# ===========================================================================

def _expect_fail(name: str, fn, expected_substr: str, expected_exc=AssertionError):
    try:
        fn()
    except expected_exc as e:
        msg = str(e)
        assert expected_substr in msg, (
            f"MUTATION {name} failed with unexpected message {msg!r} (expected {expected_substr!r})"
        )
        print(f"  [MUTATION OK] {name}: caught {type(e).__name__}: {msg[:90]}")
        return
    raise AssertionError(f"MUTATION FAILED TO TRIGGER: {name} unexpectedly succeeded!")


def stress_mutations():
    rejected = 0

    def load_one(fn, gid):
        txt = (DATA_DIR / fn).read_text(encoding="utf-8", errors="replace")
        cent, pm2, raw = V.parse_mot_raw(txt, gid)
        order, csizes, chars = V.decode_table_binf(cent, raw, gid)
        conj_chars = [[V.cyc_conj(x) for x in r] for r in chars]
        return cent, pm2, raw, order, csizes, chars, conj_chars

    # M1: Corrupted .tbl SHA-256 hash
    def m1():
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            for fn in V.EXPECTED_TBL_SHA256:
                raw_b = (DATA_DIR / fn).read_bytes()
                if fn == "ctounit2.tbl":
                    raw_b = raw_b + b" "
                (tdp / fn).write_bytes(raw_b)
            V.verify_tbl_hashes(tdp)
    _expect_fail("M1 corrupted CTblLib SHA-256", m1, "SHA-256 mismatch for ctounit2.tbl")
    rejected += 1

    # M2: Corrupted centralizer / class size
    def m2():
        cent, pm2, raw, order, csizes, chars, conj_chars = load_one("ctounit2.tbl", "U3(3)")
        bad_csizes = list(csizes)
        bad_csizes[1] += 1
        V.verify_character_table_axioms("U3(3)", cent, order, bad_csizes, chars, conj_chars, order)
    _expect_fail("M2 corrupted class size", m2, "class sizes sum != order")
    rejected += 1

    # M3: Corrupted single character entry (breaks row orthogonality)
    def m3():
        cent, pm2, raw, order, csizes, chars, conj_chars = load_one("ctounit2.tbl", "U3(3)")
        bad_chars = [list(r) for r in chars]
        bad_chars[1][1] = V.cyc_add(bad_chars[1][1], 1)
        bad_conj = [[V.cyc_conj(x) for x in r] for r in bad_chars]
        V.verify_character_table_axioms("U3(3)", cent, order, csizes, bad_chars, bad_conj, order)
    _expect_fail("M3 corrupted character entry", m3, "row orth fail (1,2)")
    rejected += 1

    # M4: Substituting a real HC witness (U3(4) chi_14) for a non-real witness
    def m4():
        cent, pm2, raw, order, csizes, chars, conj_chars = load_one("ctounit2.tbl", "U3(4)")
        vr = [V.cyc_add(chars[13][c], conj_chars[13][c]) for c in range(len(chars))]
        V.check_square_universal_binf(order, csizes, chars, conj_chars, vr, "U3(4)", "real chi_14")
    _expect_fail("M4 real HC witness U3(4) chi_14", m4, "missed irrep chi_2 (deg 12)")
    rejected += 1

    # M5: Substituting a bad-residue non-real HC witness (U3(7) chi_27)
    def m5():
        cent, pm2, raw, order, csizes, chars, conj_chars = load_one("ctounit2.tbl", "U3(7)")
        vr = [V.cyc_add(chars[26][c], conj_chars[26][c]) for c in range(len(chars))]
        V.check_square_universal_binf(order, csizes, chars, conj_chars, vr, "U3(7)", "bad-res chi_27")
    _expect_fail("M5 bad-residue non-real HC U3(7) chi_27", m5, "missed irrep chi_2 (deg 42)")
    rejected += 1

    # M6: Substituting U3(3) Steinberg (chi_10) as complex universal
    def m6():
        cent, pm2, raw, order, csizes, chars, conj_chars = load_one("ctounit2.tbl", "U3(3)")
        V.check_square_universal_binf(order, csizes, chars, conj_chars, chars[9], "U3(3)", "St chi_10")
    _expect_fail("M6 U3(3) Steinberg complex universality", m6, "missed irrep chi_2 (deg 6)")
    rejected += 1

    # M7: Substituting J3 chi_9 (deg 816) into secondary Lemma 6 m_Q=1 checker with chi_6 helper
    def m7():
        cent, pm2, raw, order, csizes, chars, conj_chars = load_one("ctoconja.tbl", "J3")
        V.check_mQ1_secondary(order, csizes, chars, conj_chars, pm2, 8, 5, "J3")
    _expect_fail("M7 J3 chi_9 (deg 816) even mult in rat^2", m7, "<chi_6^2, chi_9> = 2 is even")
    rejected += 1

    # M8: Substituting even-degree M11 chi_8 (deg 44) into odd-degree elementary m_Q=1 checker
    def m8():
        cent, pm2, raw, order, csizes, chars, conj_chars = load_one("ctomathi.tbl", "M11")
        V.check_mQ1_elementary(order, csizes, chars, conj_chars, pm2, 7, None, "M11")
    _expect_fail("M8 M11 even-deg chi_8 in odd-deg checker", m8, "expected odd degree for chi_8, got 44")
    rejected += 1

    # M9: Substituting non-rational universal witness J1 chi_2 (deg 56) into rational m_Q=1 checker
    def m9():
        cent, pm2, raw, order, csizes, chars, conj_chars = load_one("ctoconja.tbl", "J1")
        V.check_mQ1_elementary(order, csizes, chars, conj_chars, pm2, 1, None, "J1")
    _expect_fail("M9 J1 non-rational chi_2 in rational checker", m9, "chi_2 is not rational-valued")
    rejected += 1

    # M10: Substituting even-multiplicity helper (chi_8, deg 325) for 2F4(2)' chi_18
    def m10():
        cent, pm2, raw, order, csizes, chars, conj_chars = load_one("ctotwis1.tbl", "2F4(2)'")
        V.check_mQ1_elementary(order, csizes, chars, conj_chars, pm2, 17, 7, "2F4(2)'")
    _expect_fail("M10 2F4(2)' even-mult helper chi_8", m10, "<chi_8^2, chi_18> = 6 is even")
    rejected += 1

    # M11: Corrupted expected multiplicity caught by Route B cross-check
    def m11():
        cent, pm2, raw, order, csizes, chars, conj_chars = load_one("ctomathi.tbl", "M11")
        chars_p = V.decode_table_poly(cent, raw, "M11")
        conj_p = [
            [(p, 1) if n == 1 else (V._poly_galois(p, n, n - 1), n) for (p, n) in r]
            for r in chars_p
        ]
        mults = V.check_square_universal_binf(order, csizes, chars, conj_chars, chars[8], "M11", "chi_9")
        bad_mults = list(mults)
        bad_mults[0] += 1
        V.check_square_universal_poly(order, csizes, chars_p, conj_p, chars_p[8], bad_mults, "M11", "mut")
    _expect_fail("M11 Route B multiplicity mismatch", m11, "Route B mismatch at chi_1")
    rejected += 1

    # M12: Swapping chars[0] and chars[1] caught by verify_character_table_axioms
    def m12_swap():
        cent, pm2, raw, order, csizes, chars, conj_chars = load_one("ctounit2.tbl", "U3(3)")
        sw_chars = [chars[1], chars[0]] + chars[2:]
        sw_conj = [conj_chars[1], conj_chars[0]] + conj_chars[2:]
        V.verify_character_table_axioms("U3(3)", cent, order, csizes, sw_chars, sw_conj, order)
    _expect_fail("M12 swapped row 1 (trivial char not chars[0])", m12_swap, "not the trivial character 1_G")
    rejected += 1

    # M13: Subprocess python -O refusal on BOTH verify.py and stress.py
    for script in ("verify.py", "stress.py"):
        proc = subprocess.run(
            [sys.executable, "-O", str(BASE_DIR / script)],
            capture_output=True,
            text=True,
        )
        stderr_lines = [ln.strip() for ln in proc.stderr.splitlines() if ln.strip()]
        assert (
            proc.returncode != 0
            and stderr_lines
            and stderr_lines[-1].startswith("RuntimeError:")
            and "Verification requires assertions" in stderr_lines[-1]
        ), f"python -O {script} failed to refuse with RuntimeError! rc={proc.returncode}, last={stderr_lines[-1] if stderr_lines else ''!r}"
        print(f"  [MUTATION OK] M13 python -O {script}: refused with rc={proc.returncode}")
    rejected += 1

    assert rejected == 13, f"Expected 13 mutations rejected, got {rejected}"
    return rejected


def main():
    t0 = time.monotonic()
    print("[S1] Independent from-scratch matrix construction of SU_3(3) (6048 matrices over F_9)...")
    stress_s1_su3_3_from_scratch()
    print("  S1 OK (all 14 irreps orthonormal, 28a+28b & 32a+32b universal, all C-irreps fail).")

    print("[S2] Independent from-scratch matrix verification of GL_2(4), A_2, dual action, 7/7 Lemma 8(2) decompositions, w_0, Phi_t, GU_3(2), and k=1 E_1*E_1 ~= E_alpha / W_alpha^(2)...")
    stress_s2_gl2_4_and_a2_from_scratch()
    print("  S2 OK (180 GL_2(4), 60 SL_2(4), 16 A_2, 15360 dual triples, 7/7 exact A_4/S_3 decomp, Phi_t, 648 GU_3(2), 8 E_1, 256 U_2, equivariant Phi, 72-elem rho_1, 288-elem rho_alpha).")

    print("[S3] Finite-field & Singer-torus checks (odd m in [3,25], Case 2 T_k incl. composite k=9,15)...")
    stress_s3_algebraic_identities()
    print("  S3 OK (all gcds, oddness, subfield bounds, Z-eigenvalue avoidance, norm sums exact).")

    print("[B1-B5] Boundary & negative tests (real HC, exhaustive HC-degree & 62-char d-param scan, J3 chi_9, 64 Singer chars & 776 Singer-Weil pairings, tau*bar >= St^2)...")
    stress_boundary_and_negative_tests()
    print("  B1-B5 OK (exhaustive HC-degree & 62-char d-param scan OK, 64/64 Singer chars & 776/776 Singer-Weil pairings verified, tau*bar >= St^2 on all 7 exceptional tables).")

    print("[M1-M13] Running 13 adversarial mutation tests + python -O refusal...")
    n_mut = stress_mutations()
    assert n_mut == 13
    elapsed = time.monotonic() - t0
    print(f"all stress checks completed: 64 Singer chars, 776 Singer-Weil pairings, {n_mut} mutations rejected, 0 failures")
    print(f"Elapsed: {elapsed:.2f} s")


if __name__ == "__main__":
    main()
