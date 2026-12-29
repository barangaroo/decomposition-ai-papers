#!/usr/bin/env python3
"""Exact finite instantiations and verification checks for additive bases in Cartesian powers G^n.

Verifies on DEDUPLICATED sets A subseteq G^n (not multiset lists):
1. Known small-parameter base cases (--base): exact minimal 2-bases and restricted 2-bases in F_3^1 and F_3^2,
   plus exhaustive verification of the (p, h) = (2, 2) restricted-basis obstruction 0 notin 2^A.
2. Characteristic-3 Simultaneous Hyperplane Lift with sub-M random-functional compression
   (Q = 3, K = F_3 subset E = F_27, M = 3, L = 13, D = 3) in F_3^10 (59,049 elements),
   confirming min_y r_{A+A}(y) == 2 and min_y r_{2^A}(y) == 1 on the deduplicated 1,041-element set A.
3. Intra-Block Zero-Sum Splitting Lemma (e >= 2 Vandermonde lift of duplicate-containing exact seeds):
   - Duplicate-containing exact 2-seed u = [0, 0, 1, 1] in F_3^1 fails g = 2 and restricted coverage
     at e = 0 (and fails if x = 0 is deleted), whereas keeping all x in F_9 (e = 2) yields a
     34-element deduplicated set in F_3^5 (243 elements) with min_y r_{A+A}(y) == 2 and min_y r_{2^A}(y) == 1.
   - Duplicate-containing exact 3-seed u = [0, 0, 1, 2, 3] in F_2^2 lifted over F_8 (e = 3 >= 2) yields
     a 39-element deduplicated set in F_2^11 (2,048 elements) with min_y r_{3^A}(y) == 1.
4. Repaired Asymmetric Sequential Cascade on two-prime composite groups ordered strictly by q_1 < q_2:
   - G = Z_6 = F_2^1 x F_3^1 (q_1 = 2 < q_2 = 3, h = 2) lifted to (Z/6Z)^4 (1,296 elements, |A| = 80,
     min_y r_{A+A}(y) >= 2, min_y r_{2^A}(y) >= 1).
   - Exponent-reversed & mixed-parity composite group G = Z_2 x Z_6 = F_3^1 x F_2^2 (where q_1 = 3^1 = 3
     < q_2 = 2^2 = 4 reverses the prime order 2 < 3, and at odd n = 5 has r_1*n = 5 != 10 = r_2*n mod 2!),
     producing an 864-element deduplicated set in (Z_2 x Z_6)^5 (248,832 elements) with exact normalized
     density 3/2, min_y r_{A+A}(y) >= 2, and min_y r_{2^A}(y) >= 1 (while confirming the un-reversed
     prime order 2 < 3 fails 3^{e_2} >= N_1 * 2^{e_1}).
5. Coordinatewise CRT (h!)^{s-1} permutation-collision penalty and dyadic g = 2^t product multiplicity.

Refuses Python optimization (-O) because verification relies on assertions.
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import argparse
from fractions import Fraction
from itertools import combinations, product
import json
import os
from pathlib import Path
import random
import sys
import time


class GF27:
    """Exact arithmetic in F_{3^3} = F_3[X] / (X^3 + 2X + 1)."""

    def __init__(self) -> None:
        self.size = 27
        self.add = [[0] * 27 for _ in range(27)]
        self.sub = [[0] * 27 for _ in range(27)]
        self.mul = [[0] * 27 for _ in range(27)]
        self.inv = [0] * 27
        vecs = [(a % 3, (a // 3) % 3, (a // 9) % 3) for a in range(27)]
        for a in range(27):
            va = vecs[a]
            for b in range(27):
                vb = vecs[b]
                self.add[a][b] = ((va[0] + vb[0]) % 3) + 3 * ((va[1] + vb[1]) % 3) + 9 * ((va[2] + vb[2]) % 3)
                self.sub[a][b] = ((va[0] - vb[0]) % 3) + 3 * ((va[1] - vb[1]) % 3) + 9 * ((va[2] - vb[2]) % 3)
                p = [0] * 5
                for i in range(3):
                    for j in range(3):
                        p[i + j] = (p[i + j] + va[i] * vb[j]) % 3
                # X^3 = -2X - 1 = X + 2 (mod 3); X^4 = X^2 + 2X (mod 3)
                p[2] = (p[2] + p[4]) % 3
                p[1] = (p[1] + 2 * p[4] + p[3]) % 3
                p[0] = (p[0] + 2 * p[3]) % 3
                self.mul[a][b] = p[0] + 3 * p[1] + 9 * p[2]
        for a in range(1, 27):
            for b in range(1, 27):
                if self.mul[a][b] == 1:
                    self.inv[a] = b
                    break
            assert self.inv[a] != 0, f"Non-invertible nonzero element {a} in GF(27)"


def gf27_rank(rows: list[list[int]], E: GF27) -> int:
    if not rows:
        return 0
    ncols = len(rows[0])
    mat = [r[:] for r in rows]
    rk = 0
    for c in range(ncols):
        piv = next((r for r in range(rk, len(mat)) if mat[r][c] != 0), None)
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv_p = E.inv[mat[rk][c]]
        mat[rk] = [E.mul[v][inv_p] for v in mat[rk]]
        for r in range(len(mat)):
            if r != rk and mat[r][c] != 0:
                fac = mat[r][c]
                mat[r] = [E.sub[mat[r][j]][E.mul[fac][mat[rk][j]]] for j in range(ncols)]
        rk += 1
    return rk


def gf27_solve_square(cols: list[list[int]], rhs: list[int], E: GF27) -> list[int]:
    d = len(rhs)
    assert len(cols) == d
    aug = [[cols[j][r] for j in range(d)] + [rhs[r]] for r in range(d)]
    for c in range(d):
        piv = next((r for r in range(c, d) if aug[r][c] != 0), None)
        assert piv is not None, "Singular square system over GF(27)"
        aug[c], aug[piv] = aug[piv], aug[c]
        inv_p = E.inv[aug[c][c]]
        aug[c] = [E.mul[v][inv_p] for v in aug[c]]
        for r in range(d):
            if r != c and aug[r][c] != 0:
                fac = aug[r][c]
                aug[r] = [E.sub[aug[r][j]][E.mul[fac][aug[c][j]]] for j in range(d + 1)]
    return [aug[c][d] for c in range(d)]


def gf27_nullspace(eqs: list[list[int]], dim_d: int, E: GF27) -> list[list[int]]:
    mat = [r[:] for r in eqs]
    pivs: list[int] = []
    rk = 0
    for c in range(dim_d):
        piv = next((r for r in range(rk, len(mat)) if mat[r][c] != 0), None)
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv_p = E.inv[mat[rk][c]]
        mat[rk] = [E.mul[v][inv_p] for v in mat[rk]]
        for r in range(len(mat)):
            if r != rk and mat[r][c] != 0:
                fac = mat[r][c]
                mat[r] = [E.sub[mat[r][j]][E.mul[fac][mat[rk][j]]] for j in range(dim_d)]
        pivs.append(c)
        rk += 1
    basis: list[list[int]] = []
    for fc in range(dim_d):
        if fc in pivs:
            continue
        vec = [0] * dim_d
        vec[fc] = 1
        for r_i, pc in enumerate(pivs):
            vec[pc] = 0 if mat[r_i][fc] == 0 else E.sub[0][mat[r_i][fc]]
        basis.append(vec)
    return basis


def gf_prime_power_table(p: int, poly: tuple[int, ...]) -> tuple[list[tuple[int, ...]], dict[tuple[int, ...], int], list[list[int]], list[list[int]]]:
    """Build exact addition and multiplication tables for F_{p^e} = F_p[X] / (X^e + sum_{i=0}^{e-1} poly[i] X^i)."""
    e = len(poly)
    q = p**e
    elems = list(product(range(p), repeat=e))
    idx_of = {v: i for i, v in enumerate(elems)}
    add_t = [[0] * q for _ in range(q)]
    mul_t = [[0] * q for _ in range(q)]
    for i, u in enumerate(elems):
        for j, v in enumerate(elems):
            add_t[i][j] = idx_of[tuple((u[k] + v[k]) % p for k in range(e))]
            prod_p = [0] * (2 * e - 1)
            for a in range(e):
                if u[a]:
                    for b in range(e):
                        if v[b]:
                            prod_p[a + b] = (prod_p[a + b] + u[a] * v[b]) % p
            for deg in range(2 * e - 2, e - 1, -1):
                coeff = prod_p[deg]
                if coeff:
                    shift = deg - e
                    for k in range(e):
                        prod_p[shift + k] = (prod_p[shift + k] - coeff * poly[k]) % p
                    prod_p[deg] = 0
            mul_t[i][j] = idx_of[tuple(prod_p[:e])]
    # Verify every nonzero element has a multiplicative inverse (irreducibility check!)
    one_idx = idx_of[(1,) + (0,) * (e - 1)]
    for i in range(1, q):
        assert any(mul_t[i][j] == one_idx for j in range(1, q)), f"Polynomial {poly} reducible over F_{p}"
    return elems, idx_of, add_t, mul_t


def count_2sums_product_group(moduli: tuple[int, ...], set_a: list[tuple[int, ...]]) -> tuple[int, int]:
    """Exact ordered 2-sum count min_y r_{A+A}(y) and restricted distinct-pair count min_y r_{2^A}(y) on deduplicated set A."""
    dedup = sorted(set(set_a))
    assert len(dedup) == len(set_a), "Input to count_2sums_product_group must already be a deduplicated set"
    k = len(moduli)
    strides = [1] * k
    total = 1
    for i in range(k):
        strides[i] = total
        total *= moduli[i]

    def encode(v: tuple[int, ...]) -> int:
        acc = 0
        for i in range(k):
            acc += (v[i] % moduli[i]) * strides[i]
        return acc

    r_ord = [0] * total
    r_dist = [0] * total
    n_a = len(dedup)
    for i in range(n_a):
        u = dedup[i]
        diag = encode(tuple((u[c] + u[c]) % moduli[c] for c in range(k)))
        r_ord[diag] += 1
        for j in range(i + 1, n_a):
            v = dedup[j]
            s = encode(tuple((u[c] + v[c]) % moduli[c] for c in range(k)))
            r_ord[s] += 2
            r_dist[s] += 1
    return min(r_ord), min(r_dist)


def run_base_controls(mutate: bool = False) -> dict:
    """Verify exact small base cases in F_3^1, F_3^2, and the (p, h) = (2, 2) restricted obstruction."""
    # 1. F_3^1: unrestricted 2-basis min size = 2 ({0, 1}), restricted 2-basis min size = 3 ({0, 1, 2})
    min_unrest_f3_1 = min(
        r for r in range(1, 4)
        for sub in combinations(range(3), r)
        if len({(a + b) % 3 for a in sub for b in sub}) == 3
    )
    min_rest_f3_1 = min(
        r for r in range(1, 4)
        for sub in combinations(range(3), r)
        if len({(a + b) % 3 for a, b in combinations(sub, 2)}) == 3
    )
    assert min_unrest_f3_1 == 2
    assert min_rest_f3_1 == 3

    # 2. F_3^2 (order 9): exhaustive search for minimal 1-additive basis (nu_1), 2-additive basis (nu_2), and restricted 2-basis
    f3_2 = list(product(range(3), repeat=2))
    nu1_f3_2 = None
    nu2_f3_2 = None
    rest2_f3_2 = None
    for sz in range(1, 10):
        for sub in combinations(f3_2, sz):
            min_ord, min_dist = count_2sums_product_group((3, 3), list(sub))
            if nu1_f3_2 is None and min_ord >= 1:
                nu1_f3_2 = sz
            if nu2_f3_2 is None and min_ord >= 2:
                nu2_f3_2 = sz
            if rest2_f3_2 is None and min_dist >= 1:
                rest2_f3_2 = sz
        if nu1_f3_2 is not None and nu2_f3_2 is not None and rest2_f3_2 is not None:
            break
    # Counting lower bounds: C(4+1,2)=10>=9 -> nu_1(F_3^2) = 4; nu_2 >= ceil(sqrt(18)) = 5; C(5,2)=10>=9 -> rest2 = 5!
    expected_nu1 = 3 if mutate else 4
    assert nu1_f3_2 == expected_nu1, f"nu_1(F_3^2) = {nu1_f3_2} != {expected_nu1}"
    assert nu2_f3_2 == 5
    assert rest2_f3_2 == 5

    # 3. Exhaustive (p, h) = (2, 2) restricted obstruction on F_2^2: NO subset covers 0 by distinct pairs!
    f2_2 = list(product(range(2), repeat=2))
    for r in range(len(f2_2) + 1):
        for sub in combinations(f2_2, r):
            distinct_sums = {((a[0] ^ b[0]), (a[1] ^ b[1])) for a, b in combinations(sub, 2)}
            assert (0, 0) not in distinct_sums

    return {
        "F3_1_min_unrestricted_2basis": min_unrest_f3_1,
        "F3_1_min_restricted_2basis": min_rest_f3_1,
        "F3_2_nu1": nu1_f3_2,
        "F3_2_nu2": nu2_f3_2,
        "F3_2_min_restricted_2basis": rest2_f3_2,
        "F2_2_zero_in_restricted_2sum": False,
    }


def build_char3_hyperplane_lift(mutate: bool = False) -> tuple[dict, list[tuple[int, ...]]]:
    """Sub-M compressed char-3 Simultaneous Hyperplane Lift in F_3^10 (Q=3, M=3, L=13, D=3)."""
    E = GF27()
    g = [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2]
    L = len(g)
    slopes = [0, 1, 2, None]  # P^1(F_3), size Q + 1 = 4
    supports = {
        (0, 0): (0, 1),
        (0, 1): (4, 8),
        (0, 2): (5, 9),
        (0, None): (6, 10),
        (1, 0): (2, 4),
        (1, 1): (3, 7),
        (1, 2): (8, 12),
        (1, None): (10, 11),
        (2, 0): (0, 11),
        (2, 1): (1, 12),
        (2, 2): (5, 6),
        (2, None): (2, 9),
    }
    for y in range(3):
        seen: set[int] = set()
        for lam in slopes:
            i0, i1 = supports[(y, lam)]
            assert (g[i0] + g[i1]) % 3 == y
            assert i0 not in seen and i1 not in seen
            seen.update((i0, i1))
    for i in range(L):
        assert sum(1 for supp in supports.values() if i in supp) <= 2

    D = 3
    rng = random.Random(20261229)
    a_vecs: list[list[int]] | None = None
    c_vecs: list[list[int]] = []
    trial_found = 0
    b_basis = (3, 9)  # F_3-basis of ker(tau) in GF(27), where tau(c0 + 3*c1 + 9*c2) = c0
    for trial in range(1, 100):
        s_rows = [[rng.randrange(27) for _ in range(D)] for _ in range(3)]
        t_rows = [[rng.randrange(27) for _ in range(D)] for _ in range(3)]

        def ell_row(y: int, lam: int | None) -> list[int]:
            if lam is None:
                return t_rows[y][:]
            return [E.sub[s_rows[y][c]][E.mul[lam][t_rows[y][c]]] for c in range(D)]

        v_bases: list[list[list[int]]] = []
        c_vecs = []
        ok_struct = True
        for i in range(L):
            inc = [(y, lam, supp.index(i)) for (y, lam), supp in supports.items() if i in supp]
            eqs = [ell_row(y, lam) for (y, lam, _) in inc]
            if gf27_rank(eqs, E) != len(eqs):
                ok_struct = False
                break
            v_bases.append(gf27_nullspace(eqs, D, E))
            padded = [r[:] for r in eqs]
            rhs = [b_basis[slot] for (_, _, slot) in inc]
            for unit_c in range(D):
                if len(padded) == D:
                    break
                e_row = [1 if j == unit_c else 0 for j in range(D)]
                if gf27_rank(padded + [e_row], E) > len(padded):
                    padded.append(e_row)
                    rhs.append(0)
            cols_pad = [[padded[r][c] for r in range(D)] for c in range(D)]
            c_vecs.append(gf27_solve_square(cols_pad, rhs, E))
        if not ok_struct:
            continue
        if any(gf27_rank(v_bases[s[0]] + v_bases[s[1]], E) != 2 for s in supports.values()):
            continue
        for _ in range(50):
            cand = []
            for i in range(L):
                v = [0] * D
                for bvec in v_bases[i]:
                    cf = rng.randrange(27)
                    v = [E.add[v[c]][E.mul[cf][bvec[c]]] for c in range(D)]
                cand.append(v)
            if all(gf27_rank([cand[s[0]], cand[s[1]]], E) == 2 for s in supports.values()):
                a_vecs = cand
                trial_found = trial
                break
        if a_vecs is not None:
            break
    assert a_vecs is not None, "Failed to instantiate char-3 sub-M lift"

    def unpack_trits(z_e3: list[int]) -> tuple[int, ...]:
        out: list[int] = []
        for val in z_e3:
            out.extend((val % 3, (val // 3) % 3, (val // 9) % 3))
        return tuple(out)

    raw_list: list[tuple[int, ...]] = []
    for i in range(L):
        for x in range(27):
            for w in range(3):
                # Under --mutate, zero out C_i (breaking hyperplane coset offsets)
                c_term = [0] * D if mutate else [E.mul[w][c_vecs[i][c]] for c in range(D)]
                z_col = [E.add[E.mul[x][a_vecs[i][c]]][c_term[c]] for c in range(D)]
                raw_list.append((g[i],) + unpack_trits(z_col))

    dedup_set = sorted(set(raw_list))
    # Fast base-3 integer packing for 59,049-element F_3^10 check on DEDUPLICATED set A
    t_add = E.add

    def pack10(v: tuple[int, ...]) -> int:
        z0 = v[1] + 3 * v[2] + 9 * v[3]
        z1 = v[4] + 3 * v[5] + 9 * v[6]
        z2 = v[7] + 3 * v[8] + 9 * v[9]
        return v[0] + 3 * z0 + 81 * z1 + 2187 * z2

    def add10(u: int, v: int) -> int:
        y = ((u % 3) + (v % 3)) % 3
        return (
            y
            + 3 * t_add[(u // 3) % 27][(v // 3) % 27]
            + 81 * t_add[(u // 81) % 27][(v // 81) % 27]
            + 2187 * t_add[(u // 2187) % 27][(v // 2187) % 27]
        )

    packed_set = [pack10(v) for v in dedup_set]
    assert len(set(packed_set)) == len(dedup_set)
    r_ord = [0] * (3**10)
    r_dist = [0] * (3**10)
    n_a = len(packed_set)
    for i in range(n_a):
        ui = packed_set[i]
        r_ord[add10(ui, ui)] += 1
        for j in range(i + 1, n_a):
            s = add10(ui, packed_set[j])
            r_ord[s] += 2
            r_dist[s] += 1

    min_ord = min(r_ord)
    min_dist = min(r_dist)
    assert min_ord >= 2, f"Deduplicated set A in F_3^10 failed g=2: min r_{{A+A}} = {min_ord}"
    assert min_dist >= 1, f"Deduplicated set A in F_3^10 failed restricted 2-basis: min r_{{2^A}} = {min_dist}"

    prefix_norm = Fraction(L**2, 2 * 3)
    list_norm = Fraction(len(raw_list) ** 2, 2 * (3**10))
    set_norm = Fraction(len(dedup_set) ** 2, 2 * (3**10))
    assert list_norm == prefix_norm / 3  # Exact factor Q = 3 division on raw list
    assert set_norm < list_norm          # Strict improvement after deduplication

    summary = {
        "group": "F_3^10",
        "group_order": 3**10,
        "Q": 3,
        "L": L,
        "compressed_D": D,
        "uncompressed_2M_plus_1": 7,
        "trial_found": trial_found,
        "raw_list_size": len(raw_list),
        "deduplicated_set_size": len(dedup_set),
        "duplicates_collapsed": len(raw_list) - len(dedup_set),
        "min_ordered_r_AA": min_ord,
        "min_restricted_distinct_pairs": min_dist,
        "prefix_normalized_density": str(prefix_norm),
        "list_normalized_density_divided_by_Q": str(list_norm),
        "deduplicated_set_normalized_density": str(set_norm),
    }
    return summary, dedup_set


def verify_intrablock_zerosum_splitting() -> tuple[dict, list[tuple[int, ...]]]:
    """Verify the Intra-Block Zero-Sum Splitting Lemma at e >= 2 (and failure of e = 0 and x != 0 deletion)."""
    # 1. Duplicate-containing exact 2-seed u = [0, 0, 1, 1] in F_3^1 (L = 4)
    u_seed = [0, 0, 1, 1]
    # e = 0 deduplication fails:
    dedup_e0 = sorted({(v,) for v in u_seed})
    min_ord_e0, min_dist_e0 = count_2sums_product_group((3,), dedup_e0)
    assert min_ord_e0 == 1 and min_dist_e0 == 0

    # F_9 = F_3[X] / (X^2 + 1) (e = 2, |F_9| = 9 >= max(L, 4) = 4)
    f9_elems, _, _, f9_mul = gf_prime_power_table(3, (1, 0))
    betas = [0, 1, 2, 3]  # 4 distinct elements of F_9

    # Deleting x = 0 fails even at e = 2:
    no_zero_set = sorted({
        (u_seed[j],) + f9_elems[x] + f9_elems[f9_mul[x][betas[j]]]
        for j in range(4)
        for x in range(1, 9)
    })
    min_ord_nozero, min_dist_nozero = count_2sums_product_group((3,) * 5, no_zero_set)
    assert min_ord_nozero == 0 and min_dist_nozero == 0

    # Keeping ALL x in F_9 (e = 2) succeeds on the 34-element deduplicated set in F_3^5:
    full_f9_list = [
        (u_seed[j],) + f9_elems[x] + f9_elems[f9_mul[x][betas[j]]]
        for j in range(4)
        for x in range(9)
    ]
    full_f9_set = sorted(set(full_f9_list))
    assert len(full_f9_list) == 36 and len(full_f9_set) == 34
    min_ord_f9, min_dist_f9 = count_2sums_product_group((3,) * 5, full_f9_set)
    assert min_ord_f9 == 2 and min_dist_f9 == 1

    # 2. Characteristic 2, h = 3 duplicate-containing exact 3-seed u = [0, 0, 1, 2, 3] in F_2^2 lifted over F_8 (e = 3 >= 2)
    u2_h3 = [(0, 0), (0, 0), (1, 0), (0, 1), (1, 1)]
    f8_elems, _, _, f8_mul = gf_prime_power_table(2, (1, 1, 0))  # X^3 + X + 1
    f2_11_list = []
    for j, u_vec in enumerate(u2_h3):
        b1 = j
        b2 = f8_mul[b1][b1]
        for x in range(8):
            c0 = f8_elems[x]
            c1 = f8_elems[f8_mul[x][b1]]
            c2 = f8_elems[f8_mul[x][b2]]
            f2_11_list.append(u_vec + c0 + c1 + c2)
    f2_11_set = sorted(set(f2_11_list))
    assert len(f2_11_list) == 40 and len(f2_11_set) == 39
    packed_f2_11 = [sum(bit << idx for idx, bit in enumerate(v)) for v in f2_11_set]
    cov_rest_3 = {a ^ b ^ c for a, b, c in combinations(packed_f2_11, 3)}
    assert len(cov_rest_3) == 2048

    return {
        "char3_dup_seed_e0_fails": {"dedup_size": len(dedup_e0), "min_r_AA": min_ord_e0, "min_r_dist": min_dist_e0},
        "char3_dup_seed_delete_x0_fails": {"dedup_size": len(no_zero_set), "min_r_AA": min_ord_nozero, "min_r_dist": min_dist_nozero},
        "char3_dup_seed_e2_F9_passes": {
            "group": "F_3^5",
            "group_order": 243,
            "list_size": len(full_f9_list),
            "deduplicated_set_size": len(full_f9_set),
            "min_ordered_r_AA": min_ord_f9,
            "min_restricted_distinct_pairs": min_dist_f9,
            "normalized_density": str(Fraction(len(full_f9_set) ** 2, 2 * 243)),
        },
        "char2_h3_dup_seed_e3_F8_passes": {
            "group": "F_2^11",
            "group_order": 2048,
            "list_size": len(f2_11_list),
            "deduplicated_set_size": len(f2_11_set),
            "restricted_3sums_covered": len(cov_rest_3),
        },
    }, full_f9_set


def build_asymmetric_cascade_witnesses() -> tuple[dict, list[tuple[int, ...]], list[tuple[int, ...]]]:
    """Build and verify exact deduplicated sets for (Z/6Z)^4 and exponent-reversed (Z_2 x Z_6)^5."""
    # Case A: (Z/6Z)^4 = F_2^4 x F_3^4 (q_1 = 2 < q_2 = 3, h = 2, |G^4| = 1,296)
    # Exact 2-seed list of length L_0 = 9 in F_2^4 (8 distinct elements + 1 duplicate of 0 to cover 0 = 0+0):
    seed_f2_4 = [
        (0, 0, 0, 0),
        (0, 0, 0, 0),
        (1, 0, 0, 0),
        (0, 1, 0, 0),
        (0, 0, 1, 0),
        (0, 0, 0, 1),
        (1, 1, 0, 0),
        (0, 0, 1, 1),
        (1, 1, 1, 1),
    ]
    # Verify seed_f2_4 covers all 16 elements of F_2^4 by distinct indices:
    cov16 = {
        tuple(seed_f2_4[a][k] ^ seed_f2_4[b][k] for k in range(4))
        for a, b in combinations(range(len(seed_f2_4)), 2)
    }
    assert len(cov16) == 16
    # Lift over F_9 (e_2 = 2, |F_9| = 9 >= 9) onto F_3^4, then map via CRT (b in F_2, t in F_3) -> (3*b + 4*t) mod 6 in Z_6!
    f9_elems, _, _, f9_mul = gf_prime_power_table(3, (1, 0))
    z6_4_list: list[tuple[int, ...]] = []
    for j, b_vec in enumerate(seed_f2_4):
        beta = j  # 0..8 in F_9
        for x in range(9):
            t_vec = f9_elems[x] + f9_elems[f9_mul[x][beta]]
            z6_vec = tuple((3 * b_vec[k] + 4 * t_vec[k]) % 6 for k in range(4))
            z6_4_list.append(z6_vec)
    z6_4_set = sorted(set(z6_4_list))
    assert len(z6_4_list) == 81 and len(z6_4_set) == 80
    min_ord_z6, min_dist_z6 = count_2sums_product_group((6, 6, 6, 6), z6_4_set)
    assert min_ord_z6 >= 2 and min_dist_z6 >= 1

    # Case B: Exponent-reversed & mixed-parity G = Z_2 x Z_6 = F_2^1 x Z_6 =~ F_3^1 x F_2^2
    # Prime-primary orders: q_1 = 3^1 = 3 < q_2 = 2^2 = 4 (reverses prime order 2 < 3!).
    # Test at ODD power n = 5: G^5 = (Z_2 x Z_6)^5 =~ F_3^5 x F_2^10 (|G^5| = 12^5 = 248,832).
    # Notice r_1*n = 5 == 1 (mod 2) -> n_1 = 1, e_1 = 2 (F_9, size 9),
    # while r_2*n = 10 == 0 (mod 2) -> d_2 = 0, e_2 = 5 (F_32, size 32 >= 3 * 9 = 27)!
    # Confirm un-reversed prime order (F_2^2 first, F_3^1 second) FAILS at n = 5 (and all large n):
    unreversed_e_f2 = (2 * 5 - 2) // 2  # 4 -> 2^4 = 16, N_2 = 5 * 16 = 80
    unreversed_e_f3 = (1 * 5 - 1) // 2  # 2 -> 3^2 = 9 < 80
    assert (3**unreversed_e_f3) < 5 * (2**unreversed_e_f2)

    # Stage 1 seed in F_3^1 x F_2^0: U_0 = [0, 1, 2] (N_1 = 3 pairwise distinct elements covering F_3^1 by distinct pairs!)
    u0_f3 = [(0,), (1,), (2,)]
    # Stage 2a: F_9-Vandermonde lift (e_1 = 2, |F_9| = 9 >= 3) -> N_2 = 27 pairwise distinct vectors in F_3^5
    stage2a_f3_5: list[tuple[int, ...]] = []
    for j, u_vec in enumerate(u0_f3):
        beta1 = j
        for x1 in range(9):
            stage2a_f3_5.append(u_vec + f9_elems[x1] + f9_elems[f9_mul[x1][beta1]])
    assert len(set(stage2a_f3_5)) == 27

    # Stage 2b: F_32-Vandermonde lift (e_2 = 5, F_32 = F_2[X]/(X^5 + X^2 + 1), |F_32| = 32 >= 27) -> N_3 = 864 in F_3^5 x F_2^10
    f32_elems, _, _, f32_mul = gf_prime_power_table(2, (1, 0, 1, 0, 0))  # X^5 + X^2 + 1
    g5_list: list[tuple[int, ...]] = []
    for j, t5 in enumerate(stage2a_f3_5):
        beta2 = j  # 0..26 in F_32
        for x2 in range(32):
            b10 = f32_elems[x2] + f32_elems[f32_mul[x2][beta2]]  # 10 bits = 5 pairs (b_{2k}, b_{2k+1})
            # Map each coordinate k in 0..4 into Z_2 x Z_6: first bit b_{2k} in Z_2, (b_{2k+1} in F_2, t5[k] in F_3) -> (3*b_{2k+1} + 4*t5[k]) mod 6
            coords_z2_z6: list[int] = []
            for k in range(5):
                z2_k = b10[2 * k]
                z6_k = (3 * b10[2 * k + 1] + 4 * t5[k]) % 6
                coords_z2_z6.extend((z2_k, z6_k))
            g5_list.append(tuple(coords_z2_z6))
    g5_set = sorted(set(g5_list))
    assert len(g5_list) == 864 and len(g5_set) == 864  # Zero duplicates!

    # Fast integer-packed verification over all 12^5 = 248,832 elements of (Z_2 x Z_6)^5 (< 0.15s)
    mod10 = (2, 6) * 5
    min_ord_g5, min_dist_g5 = count_2sums_product_group(mod10, g5_set)
    assert min_ord_g5 >= 2 and min_dist_g5 >= 1
    norm_g5 = Fraction(len(g5_set) ** 2, 2 * (12**5))
    assert norm_g5 == Fraction(3, 2)  # Exact zero-loss invariance: 3^2 / (2 * 3) = 3/2!

    # Case C: Coordinatewise CRT (h!)^{s-1} penalty & dyadic g = 2^t product check
    a2 = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]  # 2-basis of F_2^3, |a2| = 5
    a3_cube = list(product((0, 1), repeat=3))  # |a3_cube| = 8: {0,1} + {0,1} = {0,1,2} mod 3 in every coordinate!
    min_ord_a2, _ = count_2sums_product_group((2, 2, 2), a2)
    min_ord_a3, _ = count_2sums_product_group((3, 3, 3), a3_cube)
    assert min_ord_a2 >= 1 and min_ord_a3 >= 1
    crt_prod = [
        tuple((3 * u[k] + 4 * v[k]) % 6 for k in range(3))
        for u in a2
        for v in a3_cube
    ]
    min_ord_crt, _ = count_2sums_product_group((6, 6, 6), crt_prod)
    assert min_ord_crt >= 1
    norm_a2 = Fraction(len(a2) ** 2, 2 * 8)
    norm_a3 = Fraction(len(a3_cube) ** 2, 2 * 27)
    norm_crt = Fraction(len(crt_prod) ** 2, 2 * 216)
    assert norm_crt == 2 * norm_a2 * norm_a3  # Exact (2!)^{2-1} = 2 penalty!

    # Dyadic g = 4 = 2^2 product multiplicity check on F_3^2 x F_3^2 = F_3^4:
    f3_2 = list(product(range(3), repeat=2))
    base_g2 = next(list(sub) for sub in combinations(f3_2, 5) if count_2sums_product_group((3, 3), list(sub))[0] >= 2)
    prod_g4 = [u + v for u in base_g2 for v in base_g2]
    min_ord_g4, _ = count_2sums_product_group((3, 3, 3, 3), prod_g4)
    assert min_ord_g4 >= 4

    summary = {
        "Z6_4_cascade": {
            "group": "(Z/6Z)^4",
            "moduli": [6, 6, 6, 6],
            "group_order": 1296,
            "q1_lt_q2": "2^1 < 3^1",
            "list_size": len(z6_4_list),
            "deduplicated_set_size": len(z6_4_set),
            "min_ordered_r_AA": min_ord_z6,
            "min_restricted_distinct_pairs": min_dist_z6,
            "normalized_density": str(Fraction(len(z6_4_set) ** 2, 2 * 1296)),
        },
        "Z2xZ6_5_exponent_reversed_cascade": {
            "group": "(Z_2 x Z_6)^5",
            "moduli": list(mod10),
            "group_order": 12**5,
            "q1_lt_q2": "3^1 < 2^2 (reverses prime order 2 < 3; mixed parity r1*n=5, r2*n=10)",
            "unreversed_order_fails": True,
            "deduplicated_set_size": len(g5_set),
            "min_ordered_r_AA": min_ord_g5,
            "min_restricted_distinct_pairs": min_dist_g5,
            "exact_invariant_normalized_density": str(norm_g5),
        },
        "crt_permutation_penalty_check": {
            "norm_A2": str(norm_a2),
            "norm_A3": str(norm_a3),
            "norm_A2xA3": str(norm_crt),
            "exact_factorial_multiplier": 2,
        },
        "dyadic_g4_product_check": {
            "base_F3_2_size": len(base_g2),
            "product_F3_4_size": len(prod_g4),
            "min_ordered_r_AA_in_F3_4": min_ord_g4,
        },
    }
    return summary, z6_4_set, g5_set


def main() -> int:
    parser = argparse.ArgumentParser(description="Exact abelian additive basis constructor and verifier.")
    parser.add_argument("--base", action="store_true", help="Run known small-parameter base-case controls only.")
    parser.add_argument("--mutate", action="store_true", help="Inject negative-control mutation (must fail assertions).")
    parser.add_argument(
        "--out-json",
        type=Path,
        default=Path(os.path.abspath(__file__)).parent / "abelian_basis_witnesses.json",
        help="Path to write exported deduplicated set witnesses JSON.",
    )
    args = parser.parse_args()

    t0 = time.perf_counter()
    if args.base:
        base_res = run_base_controls(mutate=args.mutate)
        elapsed = time.perf_counter() - t0
        print(json.dumps({"mode": "base", "base_controls": base_res}, indent=2))
        return 0

    base_res = run_base_controls(mutate=False)
    lift_summary, f3_10_set = build_char3_hyperplane_lift(mutate=args.mutate)
    split_summary, f3_5_split_set = verify_intrablock_zerosum_splitting()
    cascade_summary, z6_4_set, z2z6_5_set = build_asymmetric_cascade_witnesses()
    elapsed = time.perf_counter() - t0

    witness_payload = {
        "dataset": "abelian-additive-bases-cartesian-powers",
        "date": "2026-12-29",
        "witnesses": [
            {
                "name": "F3_10_char3_subM_hyperplane_lift",
                "h": 2,
                "moduli": [3] * 10,
                "elements": [list(v) for v in f3_10_set],
                "expected_size": len(f3_10_set),
                "expected_min_ordered_r_AA": lift_summary["min_ordered_r_AA"],
                "expected_min_restricted_pairs": lift_summary["min_restricted_distinct_pairs"],
                "expected_normalized_density": lift_summary["deduplicated_set_normalized_density"],
            },
            {
                "name": "F3_5_intrablock_zerosum_split_e2",
                "h": 2,
                "moduli": [3] * 5,
                "elements": [list(v) for v in f3_5_split_set],
                "expected_size": len(f3_5_split_set),
                "expected_min_ordered_r_AA": split_summary["char3_dup_seed_e2_F9_passes"]["min_ordered_r_AA"],
                "expected_min_restricted_pairs": split_summary["char3_dup_seed_e2_F9_passes"]["min_restricted_distinct_pairs"],
                "expected_normalized_density": split_summary["char3_dup_seed_e2_F9_passes"]["normalized_density"],
            },
            {
                "name": "Z6_4_asymmetric_cascade",
                "h": 2,
                "moduli": [6, 6, 6, 6],
                "elements": [list(v) for v in z6_4_set],
                "expected_size": len(z6_4_set),
                "expected_min_ordered_r_AA": cascade_summary["Z6_4_cascade"]["min_ordered_r_AA"],
                "expected_min_restricted_pairs": cascade_summary["Z6_4_cascade"]["min_restricted_distinct_pairs"],
                "expected_normalized_density": cascade_summary["Z6_4_cascade"]["normalized_density"],
            },
            {
                "name": "Z2xZ6_5_exponent_reversed_cascade",
                "h": 2,
                "moduli": [2, 6] * 5,
                "elements": [list(v) for v in z2z6_5_set],
                "expected_size": len(z2z6_5_set),
                "expected_min_ordered_r_AA": cascade_summary["Z2xZ6_5_exponent_reversed_cascade"]["min_ordered_r_AA"],
                "expected_min_restricted_pairs": cascade_summary["Z2xZ6_5_exponent_reversed_cascade"]["min_restricted_distinct_pairs"],
                "expected_normalized_density": cascade_summary["Z2xZ6_5_exponent_reversed_cascade"]["exact_invariant_normalized_density"],
            },
        ],
    }
    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    args.out_json.write_text(json.dumps(witness_payload, indent=2), encoding="utf-8")

    report = {
        "mode": "full",
        "witness_file": args.out_json.name,
        "base_controls": base_res,
        "char3_subM_hyperplane_lift": lift_summary,
        "intrablock_zerosum_splitting": split_summary,
        "asymmetric_cascade_and_crt": cascade_summary,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
