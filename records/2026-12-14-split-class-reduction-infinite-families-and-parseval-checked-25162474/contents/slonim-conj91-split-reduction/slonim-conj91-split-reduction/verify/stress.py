#!/usr/bin/env python3
"""
Independent exact stress and adversarial mutation suite for verify.py
(Conjecture 9.1 of Slonim, arXiv:2612.02906v2, Section 9.2).

Refuses -O optimization. Works under both -B -I and standard execution on Python 3.9+.
Exact integer and rational arithmetic (zero floating-point operations in any mathematical computation).
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import importlib.util
import itertools
import math
import os
import subprocess
import sys
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache

_HERE = os.path.dirname(os.path.abspath(__file__))
_VERIFY_PATH = os.path.join(_HERE, "verify.py")
_SPEC = importlib.util.spec_from_file_location("verify_mod", _VERIFY_PATH)
V = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(V)


# ============================================================================
# 1. Independent from-scratch recomputations (separate primitives compared against verify.py)
# ============================================================================

def perm_compose(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def perm_inv(p):
    inv = [0] * len(p)
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def perm_cycle_type(p):
    n = len(p)
    vis = [False] * n
    cyc = []
    for i in range(n):
        if not vis[i]:
            c = 0
            j = i
            while not vis[j]:
                vis[j] = True
                j = p[j]
                c += 1
            cyc.append(c)
    cyc.sort(reverse=True)
    return tuple(cyc)


def perm_is_even(p):
    return sum(c - 1 for c in perm_cycle_type(p)) % 2 == 0


def test_independent_a6_group_and_polytabloids():
    """Construct A_6 (360 permutations) from scratch and verify split classes + S^{(3,2,1)} traces."""
    a6 = [p for p in itertools.permutations(range(6)) if perm_is_even(p)]
    assert len(a6) == 360

    # Partition A_6 into exact conjugacy classes via g x g^{-1}
    unseen = set(a6)
    classes_a6 = []
    while unseen:
        rep = next(iter(unseen))
        cl = set()
        for g in a6:
            cl.add(perm_compose(perm_compose(g, rep), perm_inv(g)))
        unseen -= cl
        classes_a6.append((perm_cycle_type(rep), len(cl), rep))

    assert len(classes_a6) == 7
    sizes_by_type = defaultdict(list)
    for ct, sz, _ in classes_a6:
        sizes_by_type[ct].append(sz)
    for ct in sizes_by_type:
        sizes_by_type[ct].sort()

    # Compare against verify.py's A_6 class table
    an_order, classes_v, class_sizes_v, irreps_v, an_tbl_v, _, _, tbl_v = V.build_an_char_table(6)
    assert an_order == 360 and len(classes_v) == 7 and len(irreps_v) == 7
    v_by_type = defaultdict(list)
    for (ct, _tag), sz in class_sizes_v.items():
        v_by_type[ct].append(sz)
    for ct in v_by_type:
        v_by_type[ct].sort()
    assert dict(sizes_by_type) == dict(v_by_type)
    assert sizes_by_type[(5, 1)] == [72, 72]

    # Independently construct the 16-dim Specht module S^{(3,2,1)} via polytabloids on SYT basis
    # and compute exact integer trace of each class rep, matching tbl_v[(3,2,1)][ct]!
    def gen_syts_321():
        res = []
        for p in itertools.permutations(range(6)):
            r1 = p[0:3]
            r2 = p[3:5]
            r3 = (p[5],)
            if r1[0] < r1[1] < r1[2] and r2[0] < r2[1] and r1[0] < r2[0] < r3[0] and r1[1] < r2[1]:
                res.append((r1, r2, r3))
        return res

    syts = gen_syts_321()
    assert len(syts) == 16

    def poly_of(T):
        c1 = [T[0][0], T[1][0], T[2][0]]
        c2 = [T[0][1], T[1][1]]
        c3 = T[0][2]
        out = defaultdict(int)
        for p1, s1 in [((0, 1, 2), 1), ((0, 2, 1), -1), ((1, 0, 2), -1),
                       ((1, 2, 0), 1), ((2, 0, 1), 1), ((2, 1, 0), -1)]:
            for p2, s2 in [((0, 1), 1), ((1, 0), -1)]:
                key = (frozenset((c1[p1[0]], c2[p2[0]], c3)),
                       frozenset((c1[p1[1]], c2[p2[1]])),
                       frozenset((c1[p1[2]],)))
                out[key] += s1 * s2
        return {k: v for k, v in out.items() if v != 0}

    basis = [poly_of(T) for T in syts]
    # Build exact coordinate extraction over Q via row-reduced basis matrix
    all_keys = sorted({k for b in basis for k in b}, key=lambda x: tuple(sorted(tuple(sorted(s)) for s in x)))
    key_idx = {k: i for i, k in enumerate(all_keys)}
    # Solve B * coords = vec using Fraction Gaussian elimination on B^T (find 16 pivot rows)
    nrows = len(all_keys)
    B = [[Fraction(b.get(all_keys[r], 0)) for b in basis] for r in range(nrows)]
    piv_rows = []
    # Find 16 linearly independent rows of B
    mat = []
    for r in range(nrows):
        row = list(B[r])
        # reduce against existing pivot rows
        for pr_col, pr_vec in mat:
            fac = row[pr_col]
            if fac != 0:
                row = [row[c] - fac * pr_vec[c] for c in range(16)]
        nz = next((c for c in range(16) if row[c] != 0), None)
        if nz is not None:
            inv_v = Fraction(1, row[nz])
            mat.append((nz, [x * inv_v for x in row]))
            piv_rows.append(r)
            if len(piv_rows) == 16:
                break
    assert len(piv_rows) == 16
    # Invert 16x16 submatrix B[piv_rows, :]
    sub = [list(B[r]) + [Fraction(1 if i == j else 0) for j in range(16)] for i, r in enumerate(piv_rows)]
    for col in range(16):
        piv = next(i for i in range(col, 16) if sub[i][col] != 0)
        sub[col], sub[piv] = sub[piv], sub[col]
        inv_p = Fraction(1, sub[col][col])
        sub[col] = [x * inv_p for x in sub[col]]
        for i in range(16):
            if i != col and sub[i][col] != 0:
                fac = sub[i][col]
                sub[i] = [sub[i][j] - fac * sub[col][j] for j in range(32)]
    Binv = [row[16:] for row in sub]

    def apply_perm_poly(g, bdict):
        return {(frozenset(g[x] for x in r1), frozenset(g[x] for x in r2), frozenset(g[x] for x in r3)): v
                for (r1, r2, r3), v in bdict.items()}

    for ct, _sz, rep in classes_a6:
        tr = Fraction(0)
        for j in range(16):
            img = apply_perm_poly(rep, basis[j])
            vec = [Fraction(img.get(all_keys[r], 0)) for r in piv_rows]
            # j-th coordinate = dot(Binv[j], vec)
            coord_j = sum(Binv[j][k] * vec[k] for k in range(16))
            tr += coord_j
        assert tr.denominator == 1
        assert int(tr.numerator) == tbl_v[(3, 2, 1)][ct]


def test_independent_pieri_col4_and_mn():
    """Independently cross-check count_horiz_strips, count_s2_col4_1step, and generate_mn_h_rhom."""
    # 1) Brute-force horizontal strips vs V.count_horiz_strips for m=3,4,5
    for m in (3, 4, 5):
        n = m * (m + 1) // 2
        n_prev = (m - 1) * m // 2
        prev_parts = list(V.partitions(n_prev))
        for nu in V.partitions(n):
            brute = 0
            for mu in prev_parts:
                # nu / mu is a horizontal strip iff nu_{i+1} <= mu_i <= nu_i for all i
                L = len(nu)
                if len(mu) > L:
                    continue
                ok = True
                for i in range(L):
                    mi = mu[i] if i < len(mu) else 0
                    lo = nu[i + 1] if i + 1 < L else 0
                    if not (lo <= mi <= nu[i]):
                        ok = False
                        break
                if ok:
                    brute += 1
            assert brute == V.count_horiz_strips(nu, m), "Horiz strip mismatch m=%d nu=%r" % (m, nu)

    # 2) Brute-force col<=4 strips + explicit {1,2,3,4}-SSYT witness for m=3,4
    for m in (3, 4):
        n = m * (m + 1) // 2
        n2 = (m - 2) * (m - 1) // 2
        prev2 = list(V.partitions(n2))
        for nu in V.partitions(n):
            brute = 0
            for mu in prev2:
                L = len(nu)
                if len(mu) > L:
                    continue
                ok = True
                for i in range(L):
                    mi = mu[i] if i < len(mu) else 0
                    lo = nu[i + 4] if i + 4 < L else 0
                    if not (lo <= mi <= nu[i]):
                        ok = False
                        break
                if ok:
                    brute += 1
                    # Verify canonical column-wise {1,2,3,4}-SSYT filling of skew nu / mu!
                    nu_c = V.conj(nu)
                    mu_c = V.conj(mu)
                    grid = {}
                    for j in range(len(nu_c)):
                        top = mu_c[j] if j < len(mu_c) else 0
                        bot = nu_c[j]
                        assert 0 <= bot - top <= 4
                        for r in range(top, bot):
                            grid[(r, j)] = (r - top) + 1
                    # Verify row-weak and col-strict and entries in {1,2,3,4}
                    for (r, c), val in grid.items():
                        assert 1 <= val <= 4
                        if (r, c + 1) in grid:
                            assert val <= grid[(r, c + 1)]
                        if (r + 1, c) in grid:
                            assert val < grid[(r + 1, c)]
            assert brute == V.count_s2_col4_1step(nu, 2 * m - 1, brute + 5)

    # 3) Cross-check V.generate_mn_h_rhom against V.chi_sn over ALL partitions of N_m for m=3..6
    for m in (3, 4, 5, 6):
        n = m * (m + 1) // 2
        hrho = V.staircase_hooks(m)
        cur, z = V.generate_mn_h_rhom(m)
        maya_map = {V.bits_to_part_int(mask): val for mask, val in cur.items()}
        sq_sum = 0
        for nu in V.partitions(n):
            v_mn = V.chi_sn(nu, hrho)
            v_maya = maya_map.get(nu, 0)
            assert v_mn == v_maya, "MN vs Maya mismatch m=%d nu=%r: %d != %d" % (m, nu, v_mn, v_maya)
            sq_sum += v_mn * v_mn
        assert sq_sum == z


# ============================================================================
# 2. Boundary, parity-residue, and negative-case checks
# ============================================================================

def test_boundaries_and_negative_cases():
    # 1) m = 2 (A_3) exact failure check
    ir2, pos2, triv2 = V.check_theorem1_at_m(2)
    assert ir2 == 3 and not pos2 and triv2 == (0, 1)

    # 2) All 4 residues m == 0, 1, 2, 3 mod 4: exact chi^{rho_m}(h(rho_m)) == eps_m for m = 3..12
    seen_res = set()
    for m in range(3, 13):
        seen_res.add(m % 4)
        cur, _ = V.generate_mn_h_rhom(m)
        rho = V.staircase(m)
        em = V.eps_staircase(m)
        # Find rho in cur
        found = None
        for mask, val in cur.items():
            if V.bits_to_part_int(mask) == rho:
                found = val
                break
        assert found == em, "Sign mismatch at m=%d: %r != %d" % (m, found, em)
    assert seen_res == {0, 1, 2, 3}

    # 3) Interior boundary (nu_1 + ell(nu) <= 2m - 1) and High-Durfee (d(nu) > ceil(m/2)) vanish identically
    int_checked = 0
    hd_checked = 0
    for m in (3, 4, 5, 6):
        n = m * (m + 1) // 2
        dm = (m + 1) // 2
        hrho = V.staircase_hooks(m)
        for nu in V.partitions(n):
            if nu[0] + len(nu) <= 2 * m - 1:
                assert V.chi_sn(nu, hrho) == 0
                int_checked += 1
            if V.durfee(nu) > dm:
                assert V.chi_sn(nu, hrho) == 0
                hd_checked += 1
    assert int_checked > 0 and hd_checked > 0

    # 4) Non-strict counterexamples to (C) at (2, 2) (n=4) and (3, 2) (n=5)
    for mu, bad_nu, expected_diff in [((2, 2), (3, 1), -2), ((3, 2), (4, 1), -1)]:
        n = sum(mu)
        a, b = mu[0], len(mu)
        L = a + b - 1
        n1 = n - L
        bar = tuple(x - 1 for x in mu[1:] if x > 1)
        hk = (a,) + (1,) * (b - 1)
        pn, zn, tn = V.sn_char_table(n)
        p1, z1, t1 = V.sn_char_table(n1)
        p2, z2, t2 = V.sn_char_table(L)
        nfact = math.factorial(n)
        ind_cls = defaultdict(int)
        for r1 in p1:
            for r2 in p2:
                rho = tuple(sorted(r1 + r2, reverse=True))
                assert zn[rho] % (z1[r1] * z2[r2]) == 0
                ind_cls[rho] += (zn[rho] // (z1[r1] * z2[r2])) * (t1[bar][r1] ** 2) * (t2[hk][r2] ** 2)
        acc = 0
        for p in pn:
            assert nfact % zn[p] == 0
            acc += (nfact // zn[p]) * (tn[mu][p] ** 2 - ind_cls[p]) * tn[bad_nu][p]
        assert acc % nfact == 0
        assert acc // nfact == expected_diff

    # 5) Squarefree reduction in V.alg_quad on perfect-square and non-squarefree discriminants
    assert V.alg_as_int(V.alg_quad(Fraction(1, 2), Fraction(1, 2), 9)) == 2
    assert V.alg_as_int(V.alg_quad(Fraction(1, 2), Fraction(-1, 2), 9)) == -1
    q_neg9 = V.alg_quad(Fraction(-1, 2), Fraction(1, 2), -9)
    assert q_neg9 == {1: Fraction(-1, 2), -1: Fraction(3, 2)}
    assert V.alg_mul(q_neg9, V.alg_conj(q_neg9)) == {1: Fraction(5, 2)}
    q_12 = V.alg_quad(Fraction(1, 2), Fraction(1, 2), 12)
    assert q_12 == {1: Fraction(1, 2), 3: Fraction(1, 1)}


def test_theorem1_eps_minus_one_m6():
    """Exact Q(sqrt(-231), sqrt(-35)) verification of Theorem 1 for ALL 408 irreps of A_21 (m=6, eps_6=-1)."""
    m = 6
    n = 21
    rho = V.staircase(m)
    hrho = V.staircase_hooks(m)
    em = V.eps_staircase(m)
    assert em == -1 and hrho == (11, 7, 3)

    nfact = math.factorial(n)
    an_order = nfact // 2
    parts = list(V.partitions(n))
    even_parts = [mu for mu in parts if V.is_even_perm_type(mu)]
    assert len(parts) == 792 and len(even_parts) == 400

    # Restrict to the support of U^+ and U^-: classes where chi^{rho_6}(mu) != 0.
    # Because chi^{rho_6}(h(rho_6)) = -1 != 0, the split class h(rho_6) lies in this support,
    # and on every other class U^+ = U^- = (1/2) chi^{rho_6} = 0, so inner products against
    # U^a or U^a * U^b summed over this support are exact over all of A_21.
    nz_even = []
    nz_classes = []
    nz_sizes = {}
    u_plus = {}
    u_minus = {}
    split_types = []
    for mu in even_parts:
        v = V.chi_sn(rho, mu)
        if v == 0:
            assert mu != hrho
            continue
        z_mu = V.z_centralizer(mu)
        assert nfact % z_mu == 0
        sz = nfact // z_mu
        nz_even.append((mu, v, sz))
        if V.is_split_class_type(mu):
            assert sz % 2 == 0
            split_types.append(mu)
            nz_classes.append((mu, "+"))
            nz_classes.append((mu, "-"))
            nz_sizes[(mu, "+")] = sz // 2
            nz_sizes[(mu, "-")] = sz // 2
            if mu == hrho:
                D = em * z_mu  # -231 (squarefree negative discriminant)
                assert D == -231
                u_plus[(mu, "+")] = V.alg_quad(Fraction(em, 2), Fraction(1, 2), D)
                u_plus[(mu, "-")] = V.alg_quad(Fraction(em, 2), Fraction(-1, 2), D)
                u_minus[(mu, "+")] = V.alg_quad(Fraction(em, 2), Fraction(-1, 2), D)
                u_minus[(mu, "-")] = V.alg_quad(Fraction(em, 2), Fraction(1, 2), D)
            else:
                assert v % 2 == 0
                val = V.alg_rat(v // 2)
                u_plus[(mu, "+")] = val
                u_plus[(mu, "-")] = val
                u_minus[(mu, "+")] = val
                u_minus[(mu, "-")] = val
        else:
            assert v % 2 == 0
            nz_classes.append((mu, "0"))
            nz_sizes[(mu, "0")] = sz
            val = V.alg_rat(v // 2)
            u_plus[(mu, "0")] = val
            u_minus[(mu, "0")] = val

    assert len(nz_even) == 59 and len(nz_classes) == 61 and sorted(split_types) == [(9, 7, 5), (11, 7, 3)]
    # Verify exact complex-conjugate orthogonality <U^a, U^b>_{A_21} = delta_{ab} over Q(sqrt(-231))
    assert V.an_inner_product(u_plus, u_plus, nz_classes, nz_sizes, an_order) == 1
    assert V.an_inner_product(u_minus, u_minus, nz_classes, nz_sizes, an_order) == 1
    assert V.an_inner_product(u_plus, u_minus, nz_classes, nz_sizes, an_order) == 0

    pp = {cl: V.alg_mul(u_plus[cl], u_plus[cl]) for cl in nz_classes}
    mm = {cl: V.alg_mul(u_minus[cl], u_minus[cl]) for cl in nz_classes}
    pm = {cl: V.alg_mul(u_plus[cl], u_minus[cl]) for cl in nz_classes}

    checked_irreps = 0
    seen_unsplit = set()
    rho6_g = None
    used_sqfree = set()
    for nu in parts:
        nu_p = V.conj(nu)
        # Exact Kronecker coefficient g(rho_6, rho_6, nu) over S_21 (chi^{rho_6} vanishes on odd perms)
        s = 0
        for mu, v, sz in nz_even:
            s += sz * v * v * V.chi_sn(nu, mu)
        assert s % nfact == 0
        g = s // nfact
        c_val = V.chi_sn(nu, hrho)
        if nu != nu_p:
            rep = nu if nu > nu_p else nu_p
            if rep in seen_unsplit:
                continue
            seen_unsplit.add(rep)
            row = {cl: V.alg_rat(V.chi_sn(nu, cl[0])) for cl in nz_classes}
            m_pp = V.an_inner_product(pp, row, nz_classes, nz_sizes, an_order)
            m_mm = V.an_inner_product(mm, row, nz_classes, nz_sizes, an_order)
            m_pm = V.an_inner_product(pm, row, nz_classes, nz_sizes, an_order)
            assert (g + em * c_val) % 2 == 0 and (g - em * c_val) % 2 == 0
            assert m_pp == (g + em * c_val) // 2
            assert m_mm == (g + em * c_val) // 2
            assert m_pm == (g - em * c_val) // 2
            if nu in ((n,), (1,) * n):
                assert m_pp == 0 and m_mm == 0 and m_pm == 1
            else:
                assert m_pp > 0 and m_mm > 0 and m_pm > 0
            checked_irreps += 1
        else:
            h_nu = V.principal_hooks(nu)
            d_nu = V.durfee(nu)
            assert (n - d_nu) % 2 == 0
            e_nu = -1 if (((n - d_nu) // 2) % 2 == 1) else 1
            D_nu = e_nu * V.z_centralizer(h_nu)
            row_p = {}
            row_m = {}
            for cl in nz_classes:
                mu, ctag = cl
                if ctag != "0" and mu == h_nu:
                    sgn = 1 if ctag == "+" else -1
                    _, sqf = V.squarefree_decompose(D_nu)
                    used_sqfree.add(sqf)
                    row_p[cl] = V.alg_quad(Fraction(e_nu, 2), Fraction(sgn, 2), D_nu)
                    row_m[cl] = V.alg_quad(Fraction(e_nu, 2), Fraction(-sgn, 2), D_nu)
                else:
                    v_nu = V.chi_sn(nu, mu)
                    assert v_nu % 2 == 0
                    val = V.alg_rat(v_nu // 2)
                    row_p[cl] = val
                    row_m[cl] = val
            m_pp_p = V.an_inner_product(pp, row_p, nz_classes, nz_sizes, an_order)
            m_pp_m = V.an_inner_product(pp, row_m, nz_classes, nz_sizes, an_order)
            m_mm_p = V.an_inner_product(mm, row_p, nz_classes, nz_sizes, an_order)
            m_mm_m = V.an_inner_product(mm, row_m, nz_classes, nz_sizes, an_order)
            m_pm_p = V.an_inner_product(pm, row_p, nz_classes, nz_sizes, an_order)
            m_pm_m = V.an_inner_product(pm, row_m, nz_classes, nz_sizes, an_order)
            if nu != rho:
                assert (g + em * c_val) % 4 == 0 and (g - em * c_val) % 4 == 0
                assert m_pp_p == m_pp_m == m_mm_p == m_mm_m == (g + em * c_val) // 4
                assert m_pm_p == m_pm_m == (g - em * c_val) // 4
            else:
                assert (g - 1) % 4 == 0 and g >= 5
                assert m_pp_p == (g + 2 * em + 1) // 4
                assert m_pp_m == (g - 2 * em + 1) // 4
                assert m_mm_p == (g - 2 * em + 1) // 4
                assert m_mm_m == (g + 2 * em + 1) // 4
                assert m_pm_p == (g - 1) // 4
                assert m_pm_m == (g - 1) // 4
                assert m_pp_p + 1 == m_pp_m  # explicitly exercises eps_6 = -1 sign flip
                rho6_g = g
            assert m_pp_p > 0 and m_pp_m > 0 and m_mm_p > 0 and m_mm_m > 0 and m_pm_p > 0 and m_pm_m > 0
            checked_irreps += 2

    assert checked_irreps == 408 and rho6_g == 24891165 and used_sqfree == {-231, -35}
    return checked_irreps, rho6_g


def _indep_rim_additions(lam, r):
    """Independent border-strip addition directly on row lengths (no bitmasks / no Maya diagrams)."""
    k = len(lam)
    out = []
    for a in range(k + 1):
        la = lam[a] if a < k else 0
        for b in range(a, a + r):
            lb = lam[b] if b < k else 0
            rem = r - ((la - lb) + (b - a))
            if rem <= 0:
                break
            new_a = la + rem
            if a == 0 or new_a <= lam[a - 1]:
                new_len = max(k, b + 1)
                sub = [lam[i] if i < k else 0 for i in range(new_len)]
                sub[a] = new_a
                for i in range(a + 1, b + 1):
                    sub[i] = (lam[i - 1] if i - 1 < k else 0) + 1
                out.append((tuple(sub), -1 if ((b - a) & 1) else 1))
    return out


def indep_generate_h_rhom(m):
    """Independently generate all signed nonzero chi^nu(h(rho_m)) via row-length rim-hook addition."""
    hooks = list(range(2 * m - 1, 0, -4))
    hooks.reverse()
    cur = {(): 1}
    for L in hooks:
        nxt = {}
        for lam, val in cur.items():
            for nlam, sgn in _indep_rim_additions(lam, L):
                nv = nxt.get(nlam, 0) + val * sgn
                if nv:
                    nxt[nlam] = nv
                elif nlam in nxt:
                    del nxt[nlam]
        cur = nxt
    z_exp = 1
    for h in hooks:
        z_exp *= h
    assert sum(v * v for v in cur.values()) == z_exp, "Independent Parseval mismatch at m=%d" % (m,)
    return cur


def verify_signed_entries_match(m, maya_raw, indep_map):
    """Verify exact 1-to-1 entry-by-entry signed bijection between Maya-bitmask map and independent row-length map."""
    assert len(maya_raw) == len(indep_map), (
        "Signed entry count mismatch at m=%d: %d != %d" % (m, len(maya_raw), len(indep_map))
    )
    remaining = dict(indep_map)
    for mask, val in maya_raw.items():
        nu = V.bits_to_part_int(mask)
        iv = remaining.pop(nu, None)
        assert iv == val, (
            "Signed entry mismatch at m=%d nu=%r: maya=%r indep=%r" % (m, nu, val, iv)
        )
    assert not remaining, "Unmatched independent signed entries at m=%d: %d remaining" % (m, len(remaining))


def test_independent_signed_entries_all_m3_to_13():
    """Independently reproduce and match ALL 5,748,577 signed nonzero entries across 3 <= m <= 13."""
    total_signed = 0
    m11_pair = None
    m13_pair = None
    for m in range(3, 14):
        ind = indep_generate_h_rhom(m)
        maya_raw, _ = V.generate_mn_h_rhom(m)
        verify_signed_entries_match(m, maya_raw, ind)
        total_signed += len(ind)
        if m == 11:
            m11_pair = (maya_raw, ind)
        if m == 13:
            m13_pair = (maya_raw, ind)
    assert total_signed == 5748577
    return total_signed, m11_pair, m13_pair


def _indep_rim_removals(lam, r):
    """Independent border-strip removal directly on row lengths (no beta-numbers)."""
    k = len(lam)
    out = []
    # A rim hook starting in row a (top) and ending in row b >= a (bottom) removes:
    # row i (a <= i < b) reduced to lam[i+1] - 1, and row b reduced so total removed is r.
    for a in range(k):
        acc = 0
        for b in range(a, k):
            if b > a:
                # Cells removed from row b-1: lam[b-1] - (lam[b] - 1)
                acc += lam[b - 1] - lam[b] + 1
            rem = r - acc
            if rem <= 0:
                break
            new_b = lam[b] - rem
            lo = lam[b + 1] if b + 1 < k else 0
            if new_b >= lo:
                sub = list(lam)
                for i in range(a, b):
                    sub[i] = lam[i + 1] - 1
                sub[b] = new_b
                while sub and sub[-1] == 0:
                    sub.pop()
                sgn = -1 if ((b - a) & 1) else 1
                out.append((tuple(sub), sgn))
    return out


@lru_cache(maxsize=None)
def indep_chi_sn(lam, mu):
    """Independent Murnaghan-Nakayama evaluator (shares zero MN code with verify.py)."""
    if not mu:
        return 1 if not lam else 0
    r = mu[0]
    rest = mu[1:]
    return sum(sgn * indep_chi_sn(sub, rest) for sub, sgn in _indep_rim_removals(lam, r))


def test_independent_exact_g_m7_m8():
    """Independently compute exact g(rho_m, rho_m, nu) for all |chi|>=2 shapes and rho_m at m=7,8."""
    min_margins = {}
    counts = {}
    for m, exp_cnt, exp_margin in [(7, 4, 2892648), (8, 48, 1875920)]:
        n = m * (m + 1) // 2
        rho = V.staircase(m)
        hrho = V.staircase_hooks(m)
        nfact = math.factorial(n)
        nz_even = []
        for mu in V.partitions(n):
            if not V.is_even_perm_type(mu):
                continue
            v = indep_chi_sn(rho, mu)
            if v != 0:
                z_mu = V.z_centralizer(mu)
                assert nfact % z_mu == 0
                nz_even.append((mu, v, nfact // z_mu))
        # Check exact g(rho_m, rho_m, rho_m) == 1 (mod 4) and >= 5
        s_self = sum(sz * v * v * v for _mu, v, sz in nz_even)
        assert s_self % nfact == 0
        g_self = s_self // nfact
        assert g_self % 4 == 1 and g_self >= 5

        # Generate candidate |chi| >= 2 shapes independently (ZERO calls to V.generate_mn_h_rhom)
        ind_map = indep_generate_h_rhom(m)
        ge2 = [(nu, c) for nu, c in ind_map.items() if abs(c) >= 2]
        assert len(ge2) == exp_cnt
        min_margin = None
        for nu, c_bot in ge2:
            c_indep = indep_chi_sn(nu, hrho)
            assert c_indep == c_bot
            s_nu = sum(sz * v * v * indep_chi_sn(nu, mu) for mu, v, sz in nz_even)
            assert s_nu % nfact == 0
            g_exact = s_nu // nfact
            meth = V.certify_single_partition_ge2(nu, m, abs(c_indep))
            nuc = V.conj(nu)
            if meth == "s1":
                lb = max(V.count_horiz_strips(nu, m), V.count_horiz_strips(nuc, m))
            elif meth == "col4":
                lb = max(
                    V.count_s2_col4_1step(nu, 2 * m - 1, abs(c_indep) + 1),
                    V.count_s2_col4_1step(nuc, 2 * m - 1, abs(c_indep) + 1),
                )
            else:
                raise AssertionError("Unexpected certification method: %r" % (meth,))
            assert abs(c_indep) < lb <= g_exact, (
                "Bound mismatch m=%d nu=%r: |chi|=%d, lb=%d, exact g=%d"
                % (m, nu, abs(c_indep), lb, g_exact)
            )
            margin = g_exact - abs(c_indep)
            if min_margin is None or margin < min_margin:
                min_margin = margin
        assert min_margin == exp_margin
        min_margins[m] = min_margin
        counts[m] = len(ge2)
    return counts, min_margins


# ============================================================================
# 3. Nineteen Live Adversarial Mutation Tests
# ============================================================================

def expect_failure(fn, expected_substr, exc_types=(AssertionError, RuntimeError, ValueError), label=""):
    try:
        fn()
    except exc_types as exc:
        msg = str(exc)
        assert expected_substr in msg, (
            "Mutation test %s failed with unexpected reason: %r (expected substring %r)"
            % (label, msg, expected_substr)
        )
        return
    raise AssertionError("Mutation test %s unexpectedly succeeded!" % (label,))


def test_19_live_mutations(m11_pair, m13_pair):
    rejected = 0
    # M1: Flip eps_staircase sign -> V.check_theorem1_at_m(3) rejects
    def m1():
        orig = V.eps_staircase
        V.eps_staircase = lambda m: -orig(m)
        try:
            V.check_theorem1_at_m(3)
        finally:
            V.eps_staircase = orig
    expect_failure(m1, "Trivial parity mismatch", label="M1 (live flipped eps_staircase in check_theorem1_at_m)")
    rejected += 1

    # M2: Duplicate/swap rows in A_6 character table -> V.verify_an_orthogonality rejects
    def m2():
        an_order, classes, class_sizes, irreps, an_tbl, _, _, _ = V.build_an_char_table(6)
        bad_tbl = dict(an_tbl)
        r0, r1 = irreps[0], irreps[1]
        bad_tbl[r0] = an_tbl[r1]
        V.verify_an_orthogonality(an_order, classes, class_sizes, irreps, bad_tbl)
    expect_failure(m2, "Row ortho fail", label="M2 (duplicate/swapped row in A_6 table)")
    rejected += 1

    # M3: Flip sqrt(5) sign on a single split class in A_6 -> V.verify_an_orthogonality rejects
    def m3():
        an_order, classes, class_sizes, irreps, an_tbl, _, _, _ = V.build_an_char_table(6)
        bad_tbl = {k: dict(v) for k, v in an_tbl.items()}
        bad_tbl[((3, 2, 1), "+")][((5, 1), "+")] = bad_tbl[((3, 2, 1), "-")][((5, 1), "+")]
        V.verify_an_orthogonality(an_order, classes, class_sizes, irreps, bad_tbl)
    expect_failure(m3, "Non-rational algebraic remainder", label="M3 (flipped split-class sqrt(5) sign)")
    rejected += 1

    # M4: Corrupt principal_hook_bound -> live V.verify_comp9_range(7) rejects
    def m4():
        orig = V.principal_hook_bound
        V.principal_hook_bound = lambda nu, m: 0 if m == 7 else orig(nu, m)
        try:
            V.verify_comp9_range(7)
        finally:
            V.principal_hook_bound = orig
    expect_failure(m4, "Principal-hook bound violated", label="M4 (live corrupted principal_hook_bound in verify_comp9_range)")
    rejected += 1

    # M5: Corrupt hook_packing_bound at m=7 -> live V.verify_comp9_range(7) rejects
    def m5():
        orig = V.hook_packing_bound
        V.hook_packing_bound = lambda m: 1 if m == 7 else orig(m)
        try:
            V.verify_comp9_range(7)
        finally:
            V.hook_packing_bound = orig
    expect_failure(m5, "Hook-packing bound violated", label="M5 (live corrupted hook_packing_bound in verify_comp9_range)")
    rejected += 1

    # M6: Pass forged |chi|=500 for (15, 2, 1^11) at m=7 into live V.certify_single_partition_ge2
    def m6():
        V.certify_single_partition_ge2((15, 2) + (1,) * 11, 7, 500)
    expect_failure(m6, "Failed to certify", label="M6 (forged |chi|=500 into certify_single_partition_ge2)")
    rejected += 1

    # M7: Pass forged |chi|=999999 for m=12 col4 shape into live V.certify_single_partition_ge2
    def m7():
        V.certify_single_partition_ge2((12, 11, 11, 10, 7, 6, 5, 4, 4, 4, 3, 1), 12, 999999)
    expect_failure(m7, "Failed to certify", label="M7 (forged |chi|=999999 on m=12 col4 shape)")
    rejected += 1

    # M8: Call V.verify_yamanouchi_staircase_cut on excluded m=2 -> live rejection
    def m8():
        V.verify_yamanouchi_staircase_cut(2)
    expect_failure(m8, "Requires m >= 3", label="M8 (excluded m=2 into verify_yamanouchi_staircase_cut)")
    rejected += 1

    # M9: Pass excluded staircase rho_5 into live V.verify_thm5_square_case_betas
    def m9():
        V.verify_thm5_square_case_betas((5, 4, 3, 2, 1), 5)
    expect_failure(m9, "Invalid square-case input", label="M9 (rho_5 into verify_thm5_square_case_betas)")
    rejected += 1

    # M10: Inflate schur_ones inside live V.verify_hook_identity_and_factorization -> rejects
    def m10():
        orig = V.schur_ones
        V.schur_ones = lambda lam, n: orig(lam, n) + 1000
        try:
            V.verify_hook_identity_and_factorization()
        finally:
            V.schur_ones = orig
    expect_failure(m10, "Factorization fail", label="M10 (live inflated schur_ones in verify_hook_identity_and_factorization)")
    rejected += 1

    # M11: Subprocess -O refusal on verify.py
    p1 = subprocess.run([sys.executable, "-O", _VERIFY_PATH], capture_output=True, text=True)
    assert p1.returncode != 0 and "Verification requires assertions" in (p1.stderr + p1.stdout), "M11 failed"
    rejected += 1

    # M12: Subprocess -O refusal on stress.py
    p2 = subprocess.run([sys.executable, "-O", os.path.abspath(__file__)], capture_output=True, text=True)
    assert p2.returncode != 0 and "Verification requires assertions" in (p2.stderr + p2.stdout), "M12 failed"
    rejected += 1

    # M13: Drop one partition in V.maya_mn_step -> live V.generate_mn_h_rhom(6) Parseval check rejects
    def m13():
        orig = V.maya_mn_step
        def dropped_step(cur, L):
            res = orig(cur, L)
            if L == 11 and res:
                res = dict(res)
                res.pop(next(iter(res)))
            return res
        V.maya_mn_step = dropped_step
        try:
            V.generate_mn_h_rhom(6)
        finally:
            V.maya_mn_step = orig
    expect_failure(m13, "Parseval completeness check failed", label="M13 (dropped partition in live generate_mn_h_rhom Parseval check)")
    rejected += 1

    # M14: Unsigned Maya MN (ignore (-1)^leg sign) -> live V.generate_mn_h_rhom(7) Parseval check rejects
    def m14():
        orig = V.maya_mn_step
        def unsigned_step(cur, L):
            nxt = {}
            for mask, val in cur.items():
                if val == 0:
                    continue
                lo0 = ((~mask) & (mask + 1)).bit_length() - 1
                movable = mask & (~(mask >> L))
                if lo0 > L:
                    shift = lo0 - L
                    movable >>= shift
                else:
                    shift = 0
                while movable:
                    lsb = movable & -movable
                    p = lsb.bit_length() - 1 + shift
                    movable ^= lsb
                    nmask = mask ^ (1 << p) ^ (1 << (p + L))
                    nxt[nmask] = nxt.get(nmask, 0) + val
            return {k: v for k, v in nxt.items() if v != 0}
        V.maya_mn_step = unsigned_step
        try:
            V.generate_mn_h_rhom(7)
        finally:
            V.maya_mn_step = orig
    expect_failure(m14, "Parseval completeness check failed", label="M14 (unsigned Maya MN in live generate_mn_h_rhom Parseval check)")
    rejected += 1

    # M15: Substitute non-strict (3, 3) for staircase(3) -> live V.verify_hook_wrapping_B(3) rejects
    def m15():
        orig = V.staircase
        V.staircase = lambda m: (3, 3) if m == 3 else orig(m)
        try:
            V.verify_hook_wrapping_B(3)
        finally:
            V.staircase = orig
    expect_failure(m15, "Hook-wrapping (B) Sym/Alt failed", label="M15 (non-strict (3,3) substituted into live verify_hook_wrapping_B)")
    rejected += 1

    # M16: Corrupt exact_hook_chi_table at m=5 -> live V.verify_all_hooks() rejects
    def m16():
        orig = V.exact_hook_chi_table
        def bad_hook_chi(m):
            dp = orig(m)
            if m == 5:
                dp = dict(dp)
                dp[1] = 999
            return dp
        V.exact_hook_chi_table = bad_hook_chi
        try:
            V.verify_all_hooks()
        finally:
            V.exact_hook_chi_table = orig
    expect_failure(m16, "Hook fail", label="M16 (corrupted exact_hook_chi_table in live verify_all_hooks)")
    rejected += 1

    # M17: Scale V.count_horiz_strips by 1000 -> independent Pieri check catches it
    def m17():
        orig = V.count_horiz_strips
        V.count_horiz_strips = lambda lam, m: 1000 * orig(lam, m)
        try:
            test_independent_pieri_col4_and_mn()
        finally:
            V.count_horiz_strips = orig
    expect_failure(m17, "Horiz strip mismatch", label="M17 (1000x inflated count_horiz_strips)")
    rejected += 1

    # M18: Parseval-preserving signed-entry swap on m=13: swap (89,2) and (78,2,1^11) + conjugates
    def m18():
        maya_raw_13, ind_13 = m13_pair
        p1 = (89, 2)
        p2 = (78, 2) + (1,) * 11
        p1c = V.conj(p1)
        p2c = V.conj(p2)
        assert ind_13[p1] == -1 and ind_13[p2] == -2
        assert ind_13[p1c] == -1 and ind_13[p2c] == -2
        # Locate bitmasks in maya_raw_13 for these four partitions
        mask_of = {}
        for mask in maya_raw_13:
            nu = V.bits_to_part_int(mask)
            if nu in (p1, p2, p1c, p2c):
                mask_of[nu] = mask
                if len(mask_of) == 4:
                    break
        assert len(mask_of) == 4
        swapped = dict(maya_raw_13)
        swapped[mask_of[p1]], swapped[mask_of[p2]] = swapped[mask_of[p2]], swapped[mask_of[p1]]
        swapped[mask_of[p1c]], swapped[mask_of[p2c]] = swapped[mask_of[p2c]], swapped[mask_of[p1c]]
        # Confirm Parseval sum is unchanged by this swap, yet independent signed-entry verification rejects it
        assert sum(v * v for v in swapped.values()) == 5221125
        verify_signed_entries_match(13, swapped, ind_13)
    expect_failure(m18, "Signed entry mismatch", label="M18 (Parseval-preserving m=13 signed-entry swap)")
    rejected += 1

    # M19: Colliding V.bits_to_part_int at m=11 (transposing ell > nu_1) -> 1-to-1 signed bijection rejects it
    def m19():
        maya_raw_11, ind_11 = m11_pair
        orig = V.bits_to_part_int
        def colliding_decode(mask):
            p = orig(mask)
            return V.conj(p) if len(p) > p[0] else p
        V.bits_to_part_int = colliding_decode
        try:
            verify_signed_entries_match(11, maya_raw_11, ind_11)
        finally:
            V.bits_to_part_int = orig
    expect_failure(m19, "Signed entry mismatch", label="M19 (colliding bits_to_part_int at m=11)")
    rejected += 1

    assert rejected == 19
    return rejected


def main():
    print("=== Conjecture 9.1 (Slonim 2026) Independent Stress & Mutation Suite ===")
    test_independent_a6_group_and_polytabloids()
    print("verified independent A_6 (360 perms) conjugacy classes & 16-dim polytabloid trace check")
    test_independent_pieri_col4_and_mn()
    print("verified independent brute-force Pieri (m=3..5), col<=4 SSYT witnesses (m=3,4), and MN vs Maya (m=3..6)")
    ir21, g_rho6 = test_theorem1_eps_minus_one_m6()
    print("verified Theorem 1 over Q(sqrt(-231), sqrt(-35)) across 61 A_21 classes (59 S_21 types) for ALL %d irreps of A_21 (m=6, eps_6=-1, g(rho_6^3)=%d)" % (ir21, g_rho6))
    cnts, margins = test_independent_exact_g_m7_m8()
    print("verified independent exact g(rho_m, rho_m, nu) >= lb > |chi| on all %d (m=7, min margin %d) and %d (m=8, min margin %d) |chi|>=2 shapes" % (cnts[7], margins[7], cnts[8], margins[8]))
    total_signed, m11_pair, m13_pair = test_independent_signed_entries_all_m3_to_13()
    print("verified independent row-length rim-hook generator matches all %d signed nonzero entries across 3 <= m <= 13 (1-to-1 bijection)" % (total_signed,))
    test_boundaries_and_negative_cases()
    print("verified boundaries (m=2 fail, all 4 residues mod 4, interior/high-Durfee vanishing, non-strict (C) counterexamples, alg_quad)")
    rejected = test_19_live_mutations(m11_pair, m13_pair)
    assert rejected == 19
    print("verified %d/19 adversarial mutation tests caught (M1..M19, exact intended failure reasons, incl. -O refusal, Parseval, swap, decoder collision, (B), hooks, and Pieri)" % (rejected,))
    print("all stress checks completed: %d mutations rejected, 0 failures (exact integer/rational arithmetic, zero floats)." % (rejected,))


if __name__ == "__main__":
    main()
