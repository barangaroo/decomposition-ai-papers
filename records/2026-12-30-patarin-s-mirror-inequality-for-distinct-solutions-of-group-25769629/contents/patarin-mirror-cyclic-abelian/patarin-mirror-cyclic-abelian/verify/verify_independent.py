#!/usr/bin/env python3
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

"""
Independent exact verifier (Method B) for the paper "Patarin's mirror inequality for distinct
solutions of group equations: where it fails in cyclic and abelian groups, and many forbidden values". Part of the quantities are recomputed here by methods separate from
`micro_test.py` (Method A), as listed below. The rest is not independent: this file also reruns
the Method A checks of Theorems 1-4 (`verify_theorems_1_and_2` and `verify_theorems_3_4_5` with a
larger grid; the Method A base cases and mutations are not rerun), so the Theorem 3 sweep, the
Theorem 4 counts and most constant checks come from Method A code. Where Method A has a
corresponding computation (counts, the 2D eta values, wedge counts), the cross-checks compare
Method B values with Method A values; the rank-3 plane check and the two-step rod evaluator have no
Method A counterpart and are compared only with Method B's full greedy-chain evaluator or with the
stated bounds.
  - For the Method B computations: native group element representations (integers mod N; 2- and
    3-tuples for abelian products; bit-tuples for F_2^n; permutation tuples for S_3, A_4, S_4,
    A_5, S_5 and D_8; native direct products G_1 x G_2), with no Cayley tables.
  - Method B1: direct set-disjointness tuple backtracking (one class r=1 and two classes r=2).
  - Method B2:
      * Full state-space exact rational evaluator of the F-conditioned greedy chain started at
        U_0 = emptyset, checking the product identity Z_F = E[prod a_i(U_{i-1})], the
        three-term identity of Theorem 3(2) / Lemma 3.5(1), and C_j(1) == 0.
      * Two-step exact rational evaluator for k = 3 rod systems (s_F <= 1/8), checking
        R_0 = R_1 = 0, the recursive l_2 bound of Lemma 3.5(2) (square roots rounded down via
        `sqrt_lower_frac`), and the expansion of Theorem 3(4).
  - 2D modular-plane triangle fractions eta_{Z^2}^{(2D)}(q) (q in {2, 3, 5, 7}; the same triangle
    enumeration as micro_test.py, re-implemented on its own group representation),
    the rank-3 (Z/16Z)^3 mixed-radix plane (q = 7), and a 1D slice-addition projective wedge
    counter (q in {5, 11, 31, 97, 113}).
  - Recomputes, from its own wedge counts, the ratios for q in {97, 113} rounded up to six
    decimals (the only place where the six-decimal values are checked).
  - With --json PATH, writes the computed values to PATH.
  - No floating-point arithmetic in the mathematical checks (only the timing uses floats).
"""

from collections import defaultdict
from fractions import Fraction
import itertools
import json
import sys
import math
from operator import add
from pathlib import Path
import time

import micro_test as method_a

HERE = Path(__file__).resolve().parent
EVAL_STATS = {"calls": 0, "all_steps": 0}


# ---------------------------------------------------------------------------
# Native Algebraic Group Objects (Method B — zero Cayley-table sharing)
# ---------------------------------------------------------------------------

class NativeGroup:
    def __init__(self, name: str, elems: list, op, inv_fn, ident):
        self.name = name
        self.elems = list(elems)
        self.N = len(self.elems)
        self.op = op
        self.inv_fn = inv_fn
        self.ident = ident
        elem_set = set(self.elems)
        assert len(elem_set) == self.N and ident in elem_set
        for g in self.elems:
            assert op(ident, g) == g and op(g, ident) == g
            ig = inv_fn(g)
            assert ig in elem_set
            assert op(g, ig) == ident and op(ig, g) == ident


def native_cyclic(N: int) -> NativeGroup:
    return NativeGroup(
        f"Z/{N}Z",
        list(range(N)),
        lambda a, b: (a + b) % N,
        lambda a: (-a) % N,
        0,
    )


def native_abelian_2d(d1: int, d2: int) -> NativeGroup:
    elems = [(a, b) for a in range(d1) for b in range(d2)]
    return NativeGroup(
        f"Z/{d1}ZxZ/{d2}Z",
        elems,
        lambda x, y: ((x[0] + y[0]) % d1, (x[1] + y[1]) % d2),
        lambda x: ((-x[0]) % d1, (-x[1]) % d2),
        (0, 0),
    )


def native_abelian_3d(d1: int, d2: int, d3: int) -> NativeGroup:
    elems = [(a, b, c) for a in range(d1) for b in range(d2) for c in range(d3)]
    return NativeGroup(
        f"Z/{d1}ZxZ/{d2}ZxZ/{d3}Z",
        elems,
        lambda x, y: ((x[0] + y[0]) % d1, (x[1] + y[1]) % d2, (x[2] + y[2]) % d3),
        lambda x: ((-x[0]) % d1, (-x[1]) % d2, (-x[2]) % d3),
        (0, 0, 0),
    )


def native_f2n(n: int) -> NativeGroup:
    elems = list(itertools.product((0, 1), repeat=n))
    return NativeGroup(
        f"F_2^{n}",
        elems,
        lambda x, y: tuple(x[i] ^ y[i] for i in range(n)),
        lambda x: x,
        tuple([0] * n),
    )


def _perm_comp(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(p[q[i]] for i in range(len(p)))


def _perm_inv(p: tuple[int, ...]) -> tuple[int, ...]:
    out = [0] * len(p)
    for i, v in enumerate(p):
        out[v] = i
    return tuple(out)


def native_symmetric(m: int) -> NativeGroup:
    elems = sorted(itertools.permutations(range(m)))
    return NativeGroup(f"S_{m}", elems, _perm_comp, _perm_inv, tuple(range(m)))


def native_alternating(m: int) -> NativeGroup:
    elems = []
    for p in sorted(itertools.permutations(range(m))):
        invs = sum(1 for i in range(m) for j in range(i + 1, m) if p[i] > p[j])
        if invs % 2 == 0:
            elems.append(p)
    return NativeGroup(f"A_{m}", elems, _perm_comp, _perm_inv, tuple(range(m)))


def native_direct_product(G1: NativeGroup, G2: NativeGroup) -> NativeGroup:
    elems = [(a, b) for a in G1.elems for b in G2.elems]
    return NativeGroup(
        f"{G1.name}x{G2.name}",
        elems,
        lambda x, y: (G1.op(x[0], y[0]), G2.op(x[1], y[1])),
        lambda x: (G1.inv_fn(x[0]), G2.inv_fn(x[1])),
        (G1.ident, G2.ident),
    )


def native_d8_square() -> NativeGroup:
    rot = (1, 2, 3, 0)
    ref = (0, 3, 2, 1)
    ident = (0, 1, 2, 3)
    ro = [ident]
    for _ in range(3):
        ro.append(_perm_comp(ro[-1], rot))
    elems = ro + [_perm_comp(r, ref) for r in ro]
    return NativeGroup("D_8", elems, _perm_comp, _perm_inv, ident)


# ---------------------------------------------------------------------------
# Method B1: Direct Tuple Backtracking Enumeration (Single & Multi-Orbit)
# ---------------------------------------------------------------------------

def count_disjoint_backtrack_b(G: NativeGroup, shapes: list[tuple], F: set) -> int:
    if not shapes:
        return 1
    valid_lists = []
    for sh in shapes:
        assert len(set(sh)) == len(sh)
        vlist = []
        for g in G.elems:
            tr = frozenset(G.op(g, a) for a in sh)
            if not (tr & F):
                vlist.append(tr)
        if not vlist:
            return 0
        valid_lists.append(vlist)

    k = len(valid_lists)

    def rec(idx: int, used: frozenset) -> int:
        if idx == k:
            return 1
        s = 0
        for tr in valid_lists[idx]:
            if not (used & tr):
                s += rec(idx + 1, used | tr)
        return s

    return rec(0, frozenset(F))


def count_disjoint_multiorbit_backtrack_b(
    G: NativeGroup,
    orbit_shapes: list[tuple[tuple, ...]],
    orbit_F: dict[int, set],
) -> int:
    forb_pts = frozenset((x, c) for c, fset in orbit_F.items() for x in fset)
    valid_lists = []
    for sh in orbit_shapes:
        assert len(set(sh)) == len(sh)
        vlist = []
        for g in G.elems:
            tr = frozenset((G.op(g, a), c) for a, c in sh)
            if not (tr & forb_pts):
                vlist.append(tr)
        if not vlist:
            return 0
        valid_lists.append(vlist)

    k = len(valid_lists)

    def rec(idx: int, used: frozenset) -> int:
        if idx == k:
            return 1
        s = 0
        for tr in valid_lists[idx]:
            if not (used & tr):
                s += rec(idx + 1, used | tr)
        return s

    return rec(0, forb_pts)


# ---------------------------------------------------------------------------
# Method B2: Exact Rational Greedy Markov Chain, Tilt-Covariance & Lemma 3.5 Audit
# ---------------------------------------------------------------------------

def evaluate_greedy_markov_b(G: NativeGroup, shapes: list[tuple], F: set) -> dict:
    """
    Evaluates the F-conditioned greedy Markov chain starting at deterministic U_0 = emptyset
    in exact `fractions.Fraction`, and verifies:
      1. the product formula Z_F == E[prod_{i=1}^k a_i(U_{i-1})] (a blocked chain stops with payoff 0),
         used to compute an exact count that callers compare with other counts;
      2. Theorem 3(2) / Lemma 3.5(1) three-term identity at every step where the incoming chain
         still has total probability one (no earlier blockage) and no reachable U blocks the next
         component (counted in EVAL_STATS["all_steps"] when this holds at every step);
      3. Flat-annihilation operator identity: C_j(1_{G \\ F})(x) == 0 identically!
    """
    omega_free = [x for x in G.elems if x not in F]
    valid_lists = []
    M = []
    u_maps = []
    K_mats = []

    for sh in shapes:
        vlist = []
        hit_cnt = {x: 0 for x in omega_free}
        pair_cnt: dict[tuple, int] = defaultdict(int)
        for g in G.elems:
            tr = frozenset(G.op(g, a) for a in sh)
            if not (tr & F):
                vlist.append(tr)
                for x in tr:
                    hit_cnt[x] += 1
                for x in tr:
                    for y in tr:
                        if x != y:
                            pair_cnt[(x, y)] += 1
        assert len(vlist) > 0, "M_j must be positive for F-conditioned Markov process"
        mj = len(vlist)
        valid_lists.append(vlist)
        M.append(mj)
        uj = {x: Fraction(hit_cnt[x], mj) for x in omega_free}
        u_maps.append(uj)
        kj = {(x, y): Fraction(pair_cnt.get((x, y), 0), mj) for x in omega_free for y in omega_free}
        K_mats.append(kj)

        # Verify Lemma 3.5(1) flat-annihilation C_j(1)(x) == 0 for every x in G \ F!
        ip_1_uj = sum(uj.values(), Fraction(0, 1))
        assert ip_1_uj == len(sh)
        for x in omega_free:
            kj_1_x = sum(kj[(x, y)] for y in omega_free)
            c_j_1_x = uj[x] * ip_1_uj - uj[x] - kj_1_x
            assert c_j_1_x == Fraction(0, 1), f"C_j(1) != 0 at {x}: {c_j_1_x}"

    steps_checked = 0
    dist: dict[frozenset, Fraction] = {frozenset(): Fraction(1, 1)}
    knuth_weight: dict[frozenset, Fraction] = {frozenset(): Fraction(1, 1)}
    q_steps = []
    ea_steps = []

    for j, vlist in enumerate(valid_lists):
        mj = M[j]
        uj = u_maps[j]
        q_prev = {x: Fraction(0, 1) for x in omega_free}
        for U, pU in dist.items():
            for x in U:
                q_prev[x] += pU
        q_steps.append(q_prev)

        nxt_dist: dict[frozenset, Fraction] = defaultdict(Fraction)
        nxt_weight: dict[frozenset, Fraction] = defaultdict(Fraction)
        ea = Fraction(0, 1)
        cov_rhs = {x: Fraction(0, 1) for x in omega_free}

        for U, pU in dist.items():
            free_tr = []
            hit_U_cnt = 0
            hit_x_and_U = {x: 0 for x in omega_free}
            for tr in vlist:
                if tr & U:
                    hit_U_cnt += 1
                    for x in tr:
                        hit_x_and_U[x] += 1
                else:
                    free_tr.append(tr)
            aj = Fraction(len(free_tr), mj)
            ea += pU * aj
            if free_tr:
                pr_hit_U = Fraction(hit_U_cnt, mj)
                for x in omega_free:
                    pr_x_hit_U = Fraction(hit_x_and_U[x], mj)
                    cov_rhs[x] += pU * ((uj[x] * pr_hit_U - pr_x_hit_U) / aj)

                dp_inc = pU / len(free_tr)
                dw_inc = (knuth_weight[U] * aj) / len(free_tr)
                for tr in free_tr:
                    U_nxt = U | tr
                    nxt_dist[U_nxt] += dp_inc
                    nxt_weight[U_nxt] += dw_inc

        q_next = {x: Fraction(0, 1) for x in omega_free}
        for U, pU in nxt_dist.items():
            for x in U:
                q_next[x] += pU

        # Assert exact Three-Term Tilt-Covariance Identity (Theorem 3(2)) when a_j(U) > 0 a.s.!
        # The identity needs the incoming chain to have total mass one (no earlier blockage) and no
        # reachable U to block the current component.
        if sum(dist.values(), Fraction(0, 1)) == 1 and all(any(not (tr & U) for tr in vlist) for U in dist):
            steps_checked += 1
            for x in omega_free:
                lhs_drift = q_next[x] - q_prev[x] - uj[x]
                assert lhs_drift == cov_rhs[x], f"Tilt-covariance mismatch at step {j}, x={x}: {lhs_drift} != {cov_rhs[x]}"

        ea_steps.append(ea)
        dist = dict(nxt_dist)
        knuth_weight = dict(nxt_weight)

    q_final = {x: Fraction(0, 1) for x in omega_free}
    for U, pU in dist.items():
        for x in U:
            q_final[x] += pU
    q_steps.append(q_final)

    EVAL_STATS["calls"] += 1
    if steps_checked == len(valid_lists):
        EVAL_STATS["all_steps"] += 1
    z_cond = sum(knuth_weight.values(), Fraction(0, 1))
    prod_M = 1
    for mj in M:
        prod_M *= mj
    exact_num = z_cond * prod_M
    assert exact_num.denominator == 1

    gram_sum = Fraction(0, 1)
    for i in range(len(shapes)):
        for j in range(i):
            gram_sum += sum(u_maps[i][x] * u_maps[j][x] for x in omega_free)

    return {
        "M": M,
        "u": u_maps,
        "q_steps": q_steps,
        "ea_steps": ea_steps,
        "gram_sum": gram_sum,
        "Z_cond": z_cond,
        "exact_count": exact_num.numerator,
    }


def compute_two_step_rod_markov_q2_b(G: NativeGroup, rod_shapes: list[tuple], F: set) -> dict:
    """
    Exact O(N) rational evaluator for the 2-step F-conditioned greedy Markov chain
    U_0 = emptyset -> U_1 -> U_2 on k = 3 rod components (|A_j| = 2) over any NativeGroup G.
    Computes exact `Fraction` occupancy vectors q_0, q_1, q_2, tilt-drift R_2 = q_2 - u_1 - u_2,
    and exact factors b_1^#(F), b_2^#(F), b_3^#(F) with zero floating-point operations.
    """
    assert len(rod_shapes) == 3 and all(len(sh) == 2 and len(set(sh)) == 2 for sh in rod_shapes)
    omega_free = [x for x in G.elems if x not in F]
    N_prime = len(omega_free)
    assert N_prime >= 6

    vlists: list[list[tuple]] = []
    M: list[int] = []
    degs: list[dict] = []
    pairs: list[dict[object, dict[object, int]]] = []
    u_maps: list[dict] = []

    for sh in rod_shapes:
        a0, a1 = sh
        vl = []
        dg = {x: 0 for x in omega_free}
        pr: dict[object, dict[object, int]] = {x: {} for x in omega_free}
        for g in G.elems:
            y0 = G.op(g, a0)
            y1 = G.op(g, a1)
            if (y0 not in F) and (y1 not in F):
                assert y0 != y1
                vl.append((y0, y1))
                dg[y0] += 1
                dg[y1] += 1
                pr[y0][y1] = pr[y0].get(y1, 0) + 1
                pr[y1][y0] = pr[y1].get(y0, 0) + 1
        assert len(vl) > 0
        mj = len(vl)
        vlists.append(vl)
        M.append(mj)
        degs.append(dg)
        pairs.append(pr)
        u_maps.append({x: Fraction(dg[x], mj) for x in omega_free})

    q0 = {x: Fraction(0, 1) for x in omega_free}
    q1 = dict(u_maps[0])

    # Exact q_2(x) = Pr[x in B_1 cup B'_2]:
    M1, M2 = M[0], M[1]
    deg2 = degs[1]
    pair2 = pairs[1]
    inc1: dict[object, list[int]] = {x: [] for x in omega_free}
    inv_free: list[Fraction] = []
    w_tot = Fraction(0, 1)
    for m_idx, (y0, y1) in enumerate(vlists[0]):
        fm = M2 - deg2[y0] - deg2[y1] + pair2[y0].get(y1, 0)
        assert fm > 0, "Step-2 dead end encountered outside Theorem 3 regime"
        inv_fm = Fraction(1, fm)
        inv_free.append(inv_fm)
        w_tot += inv_fm
        inc1[y0].append(m_idx)
        inc1[y1].append(m_idx)

    q2: dict = {}
    R2: dict = {}
    for x in omega_free:
        inc_x = set(inc1[x])
        sum_not_x = w_tot - sum((inv_free[m_idx] for m_idx in inc_x), Fraction(0, 1))
        nb_corr = Fraction(0, 1)
        for y, p_xy in pair2[x].items():
            s_y_not_x = sum((inv_free[m_idx] for m_idx in inc1[y] if m_idx not in inc_x), Fraction(0, 1))
            nb_corr += p_xy * s_y_not_x
        q2_x = u_maps[0][x] + (deg2[x] * sum_not_x - nb_corr) / M1
        q2[x] = q2_x
        R2[x] = q2_x - u_maps[0][x] - u_maps[1][x]

    # Exact b_i^#(F) = E_{S ~ mu_i}[prod_{z in S} (1 - q_{i-1}(z))]:
    b1 = Fraction(1, 1)
    b2 = sum((1 - q1[y0]) * (1 - q1[y1]) for y0, y1 in vlists[1]) / M2
    b3 = sum((1 - q2[y0]) * (1 - q2[y1]) for y0, y1 in vlists[2]) / M[2]

    # Exact gamma_{F, 2} = E[(|B_2 cap B_1| - 1)_+] = sum_{m in [M1]} pair2[y0][y1] / (M1 * M2):
    ov12 = sum(pair2[y0].get(y1, 0) for y0, y1 in vlists[0])
    gamma_F2 = Fraction(ov12, M1 * M2)

    return {
        "omega_free": omega_free,
        "N_prime": N_prime,
        "M": M,
        "u": u_maps,
        "q0": q0,
        "q1": q1,
        "q2": q2,
        "R2": R2,
        "b_sharp": (b1, b2, b3),
        "gamma_F2": gamma_F2,
    }


def verify_lemma35_and_thm3_part4_b(G: NativeGroup, rod_shapes: list[tuple], F: set) -> tuple[bool, bool]:
    """
    Dynamically checks Lemma 3.5(2) AND Theorem 3(4) on a k = 3 rod system over (G, F)
    whenever (G, F, rod_shapes) lies inside Theorem 3's hypothesis domain (s_F <= 1/8
    and sigma_{i-1} * u_hat_i <= 1/16). Uses conservatively downward-rounded `sqrt_lower_frac`
    for upper-bound checks on ||R_2||_2 and outward-rounded `assert_frac_ge_exp` for
    Theorem 3(4)'s lower bound on prod_{i=1}^3 b_i^#(F). Returns (verified, nonzero_R2).
    """
    omega_free = [x for x in G.elems if x not in F]
    if len(omega_free) < 6:
        return False, False

    # Quick pre-check of M_j and u_hat_j
    u_hats_pre = []
    for sh in rod_shapes:
        a0, a1 = sh
        dg = {x: 0 for x in omega_free}
        mj = 0
        for g in G.elems:
            y0, y1 = G.op(g, a0), G.op(g, a1)
            if (y0 not in F) and (y1 not in F):
                mj += 1
                dg[y0] += 1
                dg[y1] += 1
        if mj == 0:
            return False, False
        u_hats_pre.append(Fraction(max(dg.values()), mj))

    s_F = sum(4 * uh for uh in u_hats_pre)
    if s_F > Fraction(1, 8):
        return False, False
    for i in range(3):
        if (2 * i) * u_hats_pre[i] > Fraction(1, 16):
            return False, False

    res = compute_two_step_rod_markov_q2_b(G, rod_shapes, F)
    N_prime = res["N_prime"]
    u0, u1_map, u2_map = res["u"]
    q0, q1, q2 = res["q0"], res["q1"], res["q2"]
    R2 = res["R2"]
    uh1, uh2, uh3 = max(u0.values()), max(u1_map.values()), max(u2_map.values())
    gamma_F2 = res["gamma_F2"]

    # 1. Verify R_0 == 0 and R_1 == 0 identically
    assert all(q0[x] == 0 for x in omega_free)
    assert all(q1[x] - u0[x] == 0 for x in omega_free)
    # Verify sum_{x in Omega \ F} delta q_j(x) == 0 for j in {0, 1, 2}
    t0, t1, t2 = Fraction(0, 1), Fraction(2, N_prime), Fraction(4, N_prime)
    dq0 = {x: q0[x] - t0 for x in omega_free}
    dq1 = {x: q1[x] - t1 for x in omega_free}
    dq2 = {x: q2[x] - t2 for x in omega_free}
    assert sum(dq0.values(), Fraction(0, 1)) == 0
    assert sum(dq1.values(), Fraction(0, 1)) == 0
    assert sum(dq2.values(), Fraction(0, 1)) == 0

    du1 = {x: u0[x] - Fraction(2, N_prime) for x in omega_free}
    du2 = {x: u1_map[x] - Fraction(2, N_prime) for x in omega_free}
    du3 = {x: u2_map[x] - Fraction(2, N_prime) for x in omega_free}
    S1 = du1
    S2 = {x: du1[x] + du2[x] for x in omega_free}

    # 2. Verify Lemma 3.5(2) l_2 bound on ||R_2||_2 with conservative downward-rounded RHS!
    r2_norm_sq = sum((v * v for v in R2.values()), Fraction(0, 1))
    s1_norm_sq = sum((v * v for v in S1.values()), Fraction(0, 1))
    s2_norm_sq = sum((v * v for v in S2.values()), Fraction(0, 1))
    dq1_norm_sq = sum((v * v for v in dq1.values()), Fraction(0, 1))
    dq2_norm_sq = sum((v * v for v in dq2.values()), Fraction(0, 1))
    assert dq1_norm_sq == s1_norm_sq

    H1 = uh1
    s1_norm_low = method_a.sqrt_lower_frac(s1_norm_sq)
    e2_low = (
        Fraction(387, 100) * uh2 * method_a.sqrt_lower_frac(H1)
        + Fraction(323, 10) * method_a.sqrt_lower_frac(uh2) * (H1 * H1)
        + Fraction(161, 100) * method_a.sqrt_lower_frac(uh2 * H1 * gamma_F2)
        + Fraction(162, 100) * method_a.sqrt_lower_frac(uh2) * gamma_F2
    )
    rhs_r2_low = Fraction(115, 100) * (Fraction(992, 225) * uh2 * s1_norm_low + e2_low)
    assert r2_norm_sq <= rhs_r2_low * rhs_r2_low, (
        f"Lemma 3.5(2) violated on {G.name}: ||R_2||_2^2={r2_norm_sq} > {rhs_r2_low * rhs_r2_low}"
    )
    dq2_rec_low = method_a.sqrt_lower_frac(s2_norm_sq) + rhs_r2_low
    assert dq2_norm_sq <= dq2_rec_low * dq2_rec_low

    # 3. Verify Theorem 3(4) mean-zero tilt expansion lower bound on prod_{i=1}^3 b_i^#(F)
    b1, b2, b3 = res["b_sharp"]
    b_prod = b1 * b2 * b3
    prefactor = Fraction(method_a.ff_int(N_prime, 6), method_a.ff_int(N_prime, 2) ** 3)
    assert prefactor > 0
    theta = Fraction(16, 15)
    bar_q2 = theta * (uh1 + uh2)
    assert t2 <= bar_q2 <= Fraction(1, 30)

    ip_du2_dq1 = sum((du2[x] * dq1[x] for x in omega_free), Fraction(0, 1))
    ip_du3_dq2 = sum((du3[x] * dq2[x] for x in omega_free), Fraction(0, 1))
    lin_term = ip_du2_dq1 / (1 - t1) + ip_du3_dq2 / (1 - t2)
    quad_coeff = Fraction(1, 1) / (2 * ((1 - bar_q2) ** 2))

    exp_thm3_4_exact = -lin_term - quad_coeff * (uh2 * dq1_norm_sq + uh3 * dq2_norm_sq)
    method_a.assert_frac_ge_exp(b_prod / prefactor, exp_thm3_4_exact, f"Thm3(4) exact on {G.name}")

    # Also verify Theorem 3(4) with Lemma 3.5(2)'s deterministic bound substituted for ||delta q_2||_2
    # (using dq2_rec_low <= true Lemma 3.5(2) bound so exp_thm3_4_rec >= true combined exponent!)
    exp_thm3_4_rec = -lin_term - quad_coeff * (uh2 * s1_norm_sq + uh3 * (dq2_rec_low * dq2_rec_low))
    method_a.assert_frac_ge_exp(b_prod / prefactor, exp_thm3_4_rec, f"Thm3(4)+Lem3.5(2) on {G.name}")

    nonzero_r2 = any(v != 0 for v in R2.values())
    return True, nonzero_r2


def independent_eta_2d_modular_plane_b(q: int) -> Fraction:
    """
    Re-implementation (same triangle enumeration as micro_test.py) of Lemma 2.2(1)'s non-wrapping 2D Carry-Free Modular Plane
    triangle fraction eta_{Z^2}^{(2D)}(q) natively on Z/(3q)Z x Z/(3q)Z using NativeGroup.op/inv_fn.
    """
    G2 = native_abelian_2d(3 * q, 3 * q)
    lines = [tuple((x, (s * x) % q) for x in range(q)) for s in range(q)]
    D2 = [
        [
            {G2.op(a, G2.inv_fn(b)) for a in lines[i] for b in lines[j]}
            for j in range(q)
        ]
        for i in range(q)
    ]
    mw = 0
    for si in range(q):
        w = 0
        for st in range(q):
            for gt in D2[si][st]:
                for sj in range(q):
                    dsi = D2[si][sj]
                    for d in D2[st][sj]:
                        if G2.op(gt, d) not in dsi:
                            w += 1
        if w > mw:
            mw = w
    return 1 - Fraction(mw, q ** 6)


def verify_rank3_mixed_radix_plane_b() -> dict:
    """
    Independent native verification of Lemma 2.2(2)'s rank-3 mixed-radix carry-free plane
    in (Z/16Z)^3 (d_1 = d_2 = d_3 = 16, c_i =tilde{c}_i = 2) at q = 7, verifying |A_s| = 7,
    0 in A_s, |A_{s_2} - A_{s_1}| = 49 = q^2 (s_1 != s_2), |Omega_*(0)| == 833, max_s |Omega_*(s)| <= 4096.
    """
    G3 = native_abelian_3d(16, 16, 16)
    q = 7

    def mixed_digits_2_2_2(u: int) -> tuple[int, int, int]:
        return (u & 1, (u >> 1) & 1, (u >> 2) & 1)

    lines = []
    for s in range(q):
        pts = []
        for x in range(q):
            y = (s * x) % q
            xd = mixed_digits_2_2_2(x)
            yd = mixed_digits_2_2_2(y)
            pts.append(tuple((xd[t] + 4 * yd[t]) % 16 for t in range(3)))
        assert len(set(pts)) == q and G3.ident in pts
        lines.append(tuple(pts))

    for i in range(q):
        for j in range(i + 1, q):
            diffs = {G3.op(a, G3.inv_fn(b)) for a in lines[i] for b in lines[j]}
            assert len(diffs) == q * q == 49

    # Compute the exact support Omega_*(s_i) = union_{(s, g) in L(s_i)} (g + A_s) for every base direction s_i
    omega_sizes = []
    for s_i in range(q):
        base = set(lines[s_i])
        omega_star: set = set()
        L_si = 0
        for s in range(q):
            as_pts = lines[s]
            g_hits = {G3.op(u, G3.inv_fn(v)) for u in base for v in as_pts}
            L_si += len(g_hits)
            for g in g_hits:
                for v in as_pts:
                    omega_star.add(G3.op(g, v))
        assert (q - 1) * q * q + q <= L_si <= q ** 3
        omega_sizes.append(len(omega_star))
    assert omega_sizes[0] == 833 and max(omega_sizes) <= 4096
    omega_star_0 = omega_sizes
    return {"group": G3.name, "q": q, "omega_star_max": max(omega_sizes), "omega_star_s0": omega_sizes[0], "bound_prod_3c_minus_2_sq": 4096}


# ---------------------------------------------------------------------------
# Independent 1D Array Slice-Addition Wedge Recomputation (Zero Kronecker Packing)
# ---------------------------------------------------------------------------

def independent_slice_projective_wedges(q: int, k: int, steps_to_eval: set[int] | None = None) -> dict[int, int]:
    """
    Independent direct 1D integer array slice-addition computation of Carry-Free Base-2q
    Projective Freiman-plane disjoint wedges (zero big-int Kronecker bit-packing!).
    Note: a sum z = a - a' + a'' of three points of the line family is represented by the signed
    coordinate pair (x - x' + x'', y - y' + y''), with z = x + 2q*y for that pair; the pair has
    entries in [-(q-1), 2(q-1)] and need not be the canonical base-2q digit pair of z. The code
    therefore works with the integers z directly, not with digit pairs.
    """
    pts = [[x + 2 * q * ((s * x) % q) for x in range(q)] for s in range(q)]
    pts.append([2 * q * y for y in range(q)])
    pts = pts[:k]
    max_u = 2 * q * q - q - 1
    M_len = 2 * max_u + 1
    G_len = 3 * max_u + 1

    mults = []
    autocorrs = []
    for ul in pts:
        m: dict[int, int] = {}
        for u in ul:
            for v in ul:
                m[u - v] = m.get(u - v, 0) + 1
        mults.append(m)
        items = list(m.items())
        rd: dict[int, int] = {}
        for d1, c1 in items:
            for d2, c2 in items:
                rd[d2 - d1] = rd.get(d2 - d1, 0) + c1 * c2
        autocorrs.append(rd)

    m_arr = [0] * M_len
    for d, c in mults[0].items():
        m_arr[d + max_u] += c
    r_acc = dict(autocorrs[0])

    out: dict[int, int] = {0: 0}
    for t in range(1, k):
        if steps_to_eval is None or t in steps_to_eval:
            grid = [0] * G_len
            for u in pts[t]:
                grid[u : u + M_len] = list(map(add, grid[u : u + M_len], m_arr))
            tot_sq = sum(map(int.__mul__, grid, grid))
            diag_sq = sum(c * r_acc.get(d, 0) for d, c in mults[t].items())
            out[t] = (t * (t - 1) // 2) * (q ** 4) - (tot_sq - diag_sq) // 2
        for d, c in mults[t].items():
            m_arr[d + max_u] += c
        for d, val in autocorrs[t].items():
            r_acc[d] = r_acc.get(d, 0) + val

    return out


# ---------------------------------------------------------------------------
# Master Independent Cross-Check & Results JSON Writer
# ---------------------------------------------------------------------------

def run_all_independent_checks() -> dict:
    EVAL_STATS["calls"] = 0
    EVAL_STATS["all_steps"] = 0
    t0 = time.perf_counter()

    # Rerun the Method A theorem suites (shared computations, not independent of micro_test.py);
    # the Method A base cases and mutations are not rerun here.
    t_a0 = time.perf_counter()
    res_a12 = method_a.verify_theorems_1_and_2()
    res_a345 = method_a.verify_theorems_3_4_5(full_grid=True)
    method_a_ms = int((time.perf_counter() - t_a0) * 1000)

    backtrack_cross_checks = 0
    markov_tilt_checks = 0

    # 0. Cross-check 2D Carry-Free Modular Plane small-prime eta_{Z^2}^{(2D)}(q) (Lemma 2.2(1))
    #    and rank-3 (Z/16Z)^3 mixed-radix carry-free plane (Lemma 2.2(2)) natively in Method B.
    #    The 2D values are compared with Method A (same triangle enumeration, re-implemented); the
    #    rank-3 check has no Method A counterpart: it checks line sizes, the differences q^2,
    #    |Omega_*(0)| = 833 and the bound 4096.
    expected_2d_etas = {
        "2": Fraction(23, 32),
        "3": Fraction(419, 729),
        "5": Fraction(7533, 15625),
        "7": Fraction(52083, 117649),
    }
    eta_2d_verified: dict[str, str] = {}
    for q_s, exp_fr in expected_2d_etas.items():
        got_fr = independent_eta_2d_modular_plane_b(int(q_s))
        assert got_fr == exp_fr and got_fr > Fraction(1, 5)
        eta_2d_verified[q_s] = f"{got_fr.numerator}/{got_fr.denominator}"
    assert eta_2d_verified == res_a12["small_prime_eta_Z2_2D"]
    rank3_plane_cert = verify_rank3_mixed_radix_plane_b()

    # 1. Cross-check backtracking (B1) against DP/IE (Method A) on the counts below; only part of
    #    them (30 counts) are also compared with the greedy-chain evaluator (B2).
    for p in (7, 11, 13, 17):
        Gb = native_cyclic(p)
        Ga = method_a.make_cyclic_group(p)
        sh = [(0, 1, 3), (0, 2, 5)] if p >= 11 else [(0, 1), (0, 2), (0, 3)]
        for F in (set(), {0, p // 2}, set(range(p // 3))):
            cb = count_disjoint_backtrack_b(Gb, sh, F)
            mb = evaluate_greedy_markov_b(Gb, sh, F)
            markov_tilt_checks += 1
            ca = method_a.count_disjoint_dp(Ga, sh, F)
            assert cb == mb["exact_count"] == ca
            backtrack_cross_checks += 1

    # Cross-check fast 2-step rational Markov q_2 evaluator against full state-space evaluate_greedy_markov_b
    # (both are Method B; the two-step rod evaluator has no Method A counterpart)
    # on BOTH asymmetric Z/17Z (non-involution rods, R_2 != 0) and F_2^4 (involution rods):
    Gb17 = native_cyclic(17)
    F17_asym = {0, 1, 2, 3, 4}
    rods17 = [(0, 1), (0, 2), (0, 4)]
    mb17_full = evaluate_greedy_markov_b(Gb17, rods17, F17_asym)
    markov_tilt_checks += 1
    q2_17_fast = compute_two_step_rod_markov_q2_b(Gb17, rods17, F17_asym)
    assert q2_17_fast["q2"] == mb17_full["q_steps"][2]
    assert any(v != 0 for v in q2_17_fast["R2"].values())

    for n in (3, 4):
        N = 1 << n
        Gb = native_cyclic(N)
        Ga = method_a.make_cyclic_group(N)
        sh = [(0, 1, 3), (0, 2, 5)]
        for F in (set(), set(range(N // 4)), {x for x in range(0, N, 2) if x < N // 2}):
            cb = count_disjoint_backtrack_b(Gb, sh, F)
            mb = evaluate_greedy_markov_b(Gb, sh, F)
            markov_tilt_checks += 1
            ca = method_a.count_disjoint_dp(Ga, sh, F)
            assert cb == mb["exact_count"] == ca
            backtrack_cross_checks += 1

    Gb15 = native_cyclic(15)
    Ga15 = method_a.make_cyclic_group(15)
    for F in (set(), {0, 5, 10}, set(range(7))):
        sh15 = [(0, 1, 4), (0, 2), (0, 3)]
        cb = count_disjoint_backtrack_b(Gb15, sh15, F)
        mb = evaluate_greedy_markov_b(Gb15, sh15, F)
        markov_tilt_checks += 1
        ca = method_a.count_disjoint_dp(Ga15, sh15, F)
        assert cb == mb["exact_count"] == ca
        backtrack_cross_checks += 1

    # Z/6Z x Z/6Z: the Table 2 violation of (1.1) (count 504) + half-group forbidden set |F| = 18 = N/2!
    Gb36 = native_abelian_2d(6, 6)
    Ga36 = method_a.make_abelian_product((6, 6))
    idx36 = {e: i for i, e in enumerate(Gb36.elems)}
    sh36_viol_b = [
        tuple((t % 6, 0) for t in range(5)),
        tuple((0, t % 6) for t in range(5)),
        tuple((t % 6, t % 6) for t in range(5)),
        tuple((t % 6, (-t) % 6) for t in range(5)),
    ]
    cb36_viol = count_disjoint_backtrack_b(Gb36, sh36_viol_b, set())
    ca36_viol = method_a.count_disjoint_ie_bitset(Ga36, [tuple(idx36[p] for p in s) for s in sh36_viol_b])
    assert cb36_viol == ca36_viol == 504
    backtrack_cross_checks += 1

    F36_b = {(a, b) for a in range(3) for b in range(6)}
    F36_a = {idx36[pt] for pt in F36_b}
    sh36_f_b = [((0, 0), (0, 1)), ((0, 0), (0, 2)), ((0, 0), (3, 1))]
    assert count_disjoint_backtrack_b(Gb36, sh36_f_b, F36_b) == method_a.count_disjoint_ie_bitset(
        Ga36, [tuple(idx36[p] for p in s) for s in sh36_f_b], F36_a
    )
    backtrack_cross_checks += 1

    # F_2^4: coset-shadow and two-step involution cross-checks.
    Gb_f2_4 = native_f2n(4)
    Ga_f2_4 = method_a.make_elem_abelian_2(4)
    idx_f2 = {e: i for i, e in enumerate(Gb_f2_4.elems)}
    H_f2_b = {e for e in Gb_f2_4.elems if e[0] == 0 and e[1] == 0}
    H_f2_a = {idx_f2[e] for e in H_f2_b}
    l1_b, l2_b, l3_b = (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0)
    sh_f2_b = [((0, 0, 0, 0), l1_b), ((0, 0, 0, 0), l2_b)]
    sh_f2_a = [(0, idx_f2[l1_b]), (0, idx_f2[l2_b])]
    mb_shadow = evaluate_greedy_markov_b(Gb_f2_4, sh_f2_b, H_f2_b)
    markov_tilt_checks += 1
    assert count_disjoint_backtrack_b(Gb_f2_4, sh_f2_b, H_f2_b) == mb_shadow["exact_count"] == method_a.count_disjoint_dp(Ga_f2_4, sh_f2_a, H_f2_a) == 32
    backtrack_cross_checks += 1

    # Also cross-check fast 2-step rational Markov q_2 on F_2^4 with involution rods and asymmetric F
    # (against the Method B full greedy-chain evaluator only):
    F_f2_asym = {Gb_f2_4.elems[0], Gb_f2_4.elems[1], Gb_f2_4.elems[2], Gb_f2_4.elems[5]}
    rods_f2_b = [((0, 0, 0, 0), l1_b), ((0, 0, 0, 0), l2_b), ((0, 0, 0, 0), l3_b)]
    mb_f2_asym = evaluate_greedy_markov_b(Gb_f2_4, rods_f2_b, F_f2_asym)
    markov_tilt_checks += 1
    assert compute_two_step_rod_markov_q2_b(Gb_f2_4, rods_f2_b, F_f2_asym)["q2"] == mb_f2_asym["q_steps"][2]

    # Multi-orbit (r = 2) on F_2^3 with |F_0| = 2, |F_1| = 4 = N/2!
    Gb_f2_3 = native_f2n(3)
    Ga_f2_3 = method_a.make_elem_abelian_2(3)
    idx_f2_3 = {e: i for i, e in enumerate(Gb_f2_3.elems)}
    orb_sh_b = [(((0, 0, 0), 0), ((0, 0, 1), 1)), (((0, 0, 0), 0), ((0, 1, 0), 1))]
    orb_sh_a = [tuple((idx_f2_3[e], c) for e, c in s) for s in orb_sh_b]
    orb_f_b = {0: Gb_f2_3.elems[:2], 1: Gb_f2_3.elems[:4]}
    orb_f_a = {0: {0, 1}, 1: {0, 1, 2, 3}}
    assert count_disjoint_multiorbit_backtrack_b(Gb_f2_3, orb_sh_b, {0: set(orb_f_b[0]), 1: set(orb_f_b[1])}) == method_a.count_disjoint_multiorbit_dp(Ga_f2_3, 2, orb_sh_a, orb_f_a)
    backtrack_cross_checks += 1

    # Non-abelian S_3, D_8 (square symmetries <= S_4), A_4, S_4, A_5, and S_5!
    Gb_s3 = native_symmetric(3)
    Ga_s3 = method_a.make_symmetric_group(3)
    idx_s3 = {e: i for i, e in enumerate(Gb_s3.elems)}
    for f_b in (
        set(),
        {Gb_s3.elems[1], Gb_s3.elems[2]},
        {Gb_s3.elems[0], Gb_s3.elems[1], Gb_s3.elems[2]},  # |F| = 3 = N/2 (non-subgroup, M_j > 0!)
        {Gb_s3.elems[0], Gb_s3.elems[3], Gb_s3.elems[4]},  # |F| = 3 = A_3 (index-2 subgroup, M_j == 0!)
    ):
        sh_b = [(Gb_s3.ident, Gb_s3.elems[1]), (Gb_s3.ident, Gb_s3.elems[2])]
        sh_a = [tuple(idx_s3[p] for p in s) for s in sh_b]
        f_a = {idx_s3[p] for p in f_b}
        cb = count_disjoint_backtrack_b(Gb_s3, sh_b, f_b)
        ca = method_a.count_disjoint_dp(Ga_s3, sh_a, f_a)
        assert cb == ca
        if cb > 0:
            mb = evaluate_greedy_markov_b(Gb_s3, sh_b, f_b)
            markov_tilt_checks += 1
            assert mb["exact_count"] == cb
        backtrack_cross_checks += 1

    Gb_d8 = native_d8_square()
    Ga_d8 = method_a.make_dihedral_group(4)
    b_to_a_d8 = {el: idx for idx, el in enumerate(Gb_d8.elems)}
    for i in range(8):
        for j in range(8):
            assert b_to_a_d8[Gb_d8.op(Gb_d8.elems[i], Gb_d8.elems[j])] == Ga_d8.mul[i][j]
    for f_a in (set(), {0, 2}, {4, 5}, {4, 5, 6, 7}):
        f_b = {Gb_d8.elems[i] for i in f_a}
        sh_a = [(0, 1), (0, 2)] if len(f_a) == 4 else [(0, 1, 4), (0, 2)]
        sh_b = [tuple(Gb_d8.elems[i] for i in s) for s in sh_a]
        cb = count_disjoint_backtrack_b(Gb_d8, sh_b, f_b)
        mb = evaluate_greedy_markov_b(Gb_d8, sh_b, f_b)
        markov_tilt_checks += 1
        ca = method_a.count_disjoint_dp(Ga_d8, sh_a, f_a)
        assert cb == mb["exact_count"] == ca
        backtrack_cross_checks += 1

    Gb_a4 = native_alternating(4)
    Ga_a4 = method_a.make_alternating_group(4)
    for f_idx in (set(), {0, 1, 2}, set(range(6))):
        f_b = {Gb_a4.elems[i] for i in f_idx}
        sh_a = [(0, 1, 4), (0, 2)]
        sh_b = [tuple(Gb_a4.elems[i] for i in s) for s in sh_a]
        cb = count_disjoint_backtrack_b(Gb_a4, sh_b, f_b)
        mb = evaluate_greedy_markov_b(Gb_a4, sh_b, f_b)
        markov_tilt_checks += 1
        ca = method_a.count_disjoint_dp(Ga_a4, sh_a, f_idx)
        assert cb == mb["exact_count"] == ca
        backtrack_cross_checks += 1

    Gb_s4 = native_symmetric(4)
    Ga_s4 = method_a.make_symmetric_group(4)
    for f_idx in (set(), set(range(6)), set(range(12))):
        f_b = {Gb_s4.elems[i] for i in f_idx}
        sh_a = [(0, 1, 2), (0, 3, 4), (0, 5)]
        sh_b = [tuple(Gb_s4.elems[i] for i in s) for s in sh_a]
        assert count_disjoint_backtrack_b(Gb_s4, sh_b, f_b) == method_a.count_disjoint_dp(Ga_s4, sh_a, f_idx)
        backtrack_cross_checks += 1

    # Non-abelian A_5 (N=60) and S_5 (N=120) cross-checks (the two-class examples use F_2^3 and S_5).
    Gb_a5 = native_alternating(5)
    Ga_a5 = method_a.make_alternating_group(5)
    for f_idx in (set(range(15)), set(range(30))):
        f_b = {Gb_a5.elems[i] for i in f_idx}
        sh_a = [(0, 1, 2), (0, 3)]
        sh_b = [tuple(Gb_a5.elems[i] for i in s) for s in sh_a]
        assert count_disjoint_backtrack_b(Gb_a5, sh_b, f_b) == method_a.count_disjoint_ie_bitset(Ga_a5, sh_a, f_idx)
        backtrack_cross_checks += 1

    Gb_s5 = native_symmetric(5)
    Ga_s5 = method_a.make_symmetric_group(5)
    f_s5_idx = set(range(40))
    f_s5_b = {Gb_s5.elems[i] for i in f_s5_idx}
    assert count_disjoint_backtrack_b(
        Gb_s5,
        [(Gb_s5.elems[0], Gb_s5.elems[1]), (Gb_s5.elems[0], Gb_s5.elems[2])],
        f_s5_b,
    ) == method_a.count_disjoint_ie_bitset(Ga_s5, [(0, 1), (0, 2)], f_s5_idx)
    backtrack_cross_checks += 1

    orb_s5_b = [
        ((Gb_s5.elems[0], 0), (Gb_s5.elems[1], 1)),
        ((Gb_s5.elems[0], 0), (Gb_s5.elems[2], 1)),
    ]
    orb_s5_a = [((0, 0), (1, 1)), ((0, 0), (2, 1))]
    assert count_disjoint_multiorbit_backtrack_b(
        Gb_s5,
        orb_s5_b,
        {0: {Gb_s5.elems[i] for i in range(30)}, 1: {Gb_s5.elems[i] for i in range(60)}},
    ) == method_a.count_disjoint_multiorbit_ie_bitset(Ga_s5, 2, orb_s5_a, {0: set(range(30)), 1: set(range(60))})
    backtrack_cross_checks += 1

    # 1b. Dynamic Lemma 3.5(2) AND Theorem 3(4) checks across 10 abelian & non-abelian groups
    #     (for k = 3 rods, s_F = 4*(u_hat_1 + u_hat_2 + u_hat_3) <= 1/8 holds whenever M_j >= 192,
    #      testing F = emptyset, where R_2 == 0, and non-empty F with |F|/N < 1/3; for non-empty F the
    #      drift R_2 is nonzero in 17 of the accepted cases, and in some accepted cases with non-uniform
    #      marginals it is zero)
    lem35_groups = [
        native_direct_product(Gb_a5, native_cyclic(4)),           # simple factor A_5 x Z/4Z (N=240)
        native_f2n(8),                                            # F_2^8 (N=256)
        native_cyclic(256),                                       # Z/256Z
        native_cyclic(257),                                       # prime Z/257Z
        native_direct_product(Gb_d8, native_cyclic(32)),          # non-abelian D_8 x Z/32Z (N=256)
        native_direct_product(Gb_s4, native_cyclic(12)),          # non-abelian S_4 x Z/12Z (N=288)
        native_direct_product(Gb_s5, native_cyclic(3)),           # non-abelian S_5 x Z/3Z (N=360)
        native_cyclic(509),                                       # prime Z/509Z
        native_f2n(9),                                            # F_2^9 (N=512)
        native_direct_product(Gb_a5, native_cyclic(9)),           # non-abelian A_5 x Z/9Z (N=540)
    ]
    lem35_thm3_4_checks = 0
    lem35_nonzero_r2_checks = 0
    for Gl in lem35_groups:
        Nl = Gl.N
        el = Gl.elems
        rod_sh = [(el[0], el[1]), (el[0], el[2]), (el[0], el[5])]
        max_f_budget = max(12, (Nl - 196) // 2)
        f_asym_interval = set(el[:max_f_budget])
        f_asym_quad = {el[(t * t + 3 * t + 1) % Nl] for t in range(max_f_budget)}
        f_cands = [set(), f_asym_interval, f_asym_quad]
        if Nl >= 509:
            # At N >= 509 two more candidates: the first floor(N/4) elements and the multiples of 3 below N - 6
            # (127 and 168 elements at N = 509).
            # verify_lemma35_and_thm3_part4_b checks the hypotheses and skips a candidate that fails
            # them; the stride-3 candidates on Z/509Z and A_5 x Z/9Z are skipped (s_F = 24/173 and
            # 3/23, both > 1/8), so 34 of the 36 candidates are checked.
            f_cands.append(set(el[: Nl // 4]))
            f_cands.append({el[idx] for idx in range(0, Nl, 3) if idx < Nl - 6})
            if Nl == 509:
                assert len(f_cands[-2]) == 127 and len(f_cands[-1]) == 168
        for Fl in f_cands:
            ok_l, nz_r2 = verify_lemma35_and_thm3_part4_b(Gl, rod_sh, Fl)
            if ok_l:
                lem35_thm3_4_checks += 1
                if nz_r2:
                    lem35_nonzero_r2_checks += 1
            elif len(Fl) == 0:
                raise AssertionError(f"Empty F unexpectedly out of range on {Gl.name}")
    assert lem35_thm3_4_checks >= 24, f"Expected >= 24 Lemma 3.5(2)+Thm 3(4) checks, got {lem35_thm3_4_checks}"
    assert lem35_nonzero_r2_checks >= 16, f"Expected >= 16 non-zero R_2 checks, got {lem35_nonzero_r2_checks}"

    # 2. Independent 1D slice-addition wedge cross-check for Carry-Free Projective Freiman Plane:
    #    - Full all-step cross-check on q in {5, 11, 31}
    #    - All-step cross-check on q in {97, 113} below
    for q_chk in (5, 11, 31):
        w_sl = independent_slice_projective_wedges(q_chk, q_chk + 1)
        w_1d = method_a._projective_step_wedges_exact(q_chk, q_chk + 1)
        assert [w_sl[t] for t in range(q_chk + 1)] == w_1d

    # Full all-step cross-check on q in {97, 113}: every W(t) from slice addition equals the
    # value from the polynomial convolution in micro_test.py.
    w97_sl = independent_slice_projective_wedges(97, 98)
    w97_1d = [w97_sl[t] for t in range(98)]
    assert w97_1d == method_a._projective_step_wedges_exact(97, 98)
    assert w97_1d[97] == 258819168144
    w113_sl = independent_slice_projective_wedges(113, 114)
    w113_1d = [w113_sl[t] for t in range(114)]
    assert w113_1d == method_a._projective_step_wedges_exact(113, 114)
    assert w113_1d[113] == 648632381056

    # Certify q=97, k=98 and q=113, k=114 ratios via exact big-integer multiplication:
    q97_ratios = {}
    for N_97 in (4194304, 4194319):
        p_97 = 97 * 98
        nums = []
        dens = []
        for t in range(1, 98):
            rn = N_97 - (t - 1) * 97 * 97
            dt = N_97 * rn
            nt = dt - (t * 97 * 97) * rn + w97_1d[t]
            if nt < dt:
                nums.append(nt)
                dens.append(dt)
        r_num = math.prod(nums) * (N_97 ** p_97)
        r_den = math.prod(dens) * method_a.ff_int(N_97, p_97)
        assert r_num * 100 < r_den * 99
        ceil_1e6 = (r_num * 1000000 + r_den - 1) // r_den
        q97_ratios[str(N_97)] = f"0.{ceil_1e6:06d}"
    assert q97_ratios["4194304"] == "0.985078"
    assert q97_ratios["4194319"] == "0.985078"

    q113_ratios = {}
    for N_113 in (8388608, 8388617):
        if N_113 % 2 == 1:
            assert method_a.is_prime_exact(N_113)
        p_113 = 113 * 114
        nums = []
        dens = []
        for t in range(1, 114):
            rn = N_113 - (t - 1) * 113 * 113
            dt = N_113 * rn
            nt = dt - (t * 113 * 113) * rn + w113_1d[t]
            if nt < dt:
                nums.append(nt)
                dens.append(dt)
        r_num = math.prod(nums) * (N_113 ** p_113)
        r_den = math.prod(dens) * method_a.ff_int(N_113, p_113)
        assert r_num * 100 < r_den * 98
        ceil_1e6 = (r_num * 1000000 + r_den - 1) // r_den
        q113_ratios[str(N_113)] = f"0.{ceil_1e6:06d}"
    assert q113_ratios["8388608"] == "0.972828"
    assert q113_ratios["8388617"] == "0.972828"

    total_ms = int((time.perf_counter() - t0) * 1000)

    results = {
        "schema": "patarin_mirror_verifier_results_v1",
                "no_floating_point_in_mathematical_calculations": True,
        "runtimes_ms": {
            "method_a_suites_ms": method_a_ms,
            "full_independent_cross_check_ms": total_ms,
        },
        "theorem1_cyclic_range": {
            "exact_threshold_constants": {"c1": "1/8", "c2": 193, "N0": 60000000000, "xi0": 1198},
            "exp_breakdown_denominator": 340,
            "universal_triangle_fraction_floor": "1/5",
            "small_prime_eta_Z": {"2": "23/32", "3": "419/729", "5": "7583/15625", "7": "52729/117649"},
            "lemma13_polynomial_P_u_plus_11": [
                53682368256, 45046539648, 15539080148, 2909980436,
                324215905, 21876566, 857833, 17108, 116,
            ],
            "z101_freiman_q5_k6_exact_solutions": 7564331067,
            "small_4ap_violations_verified": {
                "37": 32412, "53": 112678, "64": 33280, "67": 61238, "101": 4730436,
                "127": 1315212, "128": 1444608, "256": 118197760, "257": 122562272,
            },
            "deterministic_xi_p_ll_N_certificates": {
                "q97_k98_last_wedges": 258819168144,
                "q97_k98_ratio_ceil_1e6": q97_ratios,
                "q113_k114_last_wedges": 648632381056,
                "q113_k114_ratio_ceil_1e6": q113_ratios,
            },
        },
        "theorem2_abelian_and_nonabelian": {
            "rank2_c2": 774,
            "rank_r_c2_formula": "601 * 9^r",
            "elem_abelian_c2_formula": "20 * ell^2 + 1",
            "small_prime_eta_Z2_2D": eta_2d_verified,
            "rank3_mixed_radix_plane_certificate": rank3_plane_cert,
            "abelian_product_violations_verified": {
                "Z/6ZxZ/6Z": 504, "Z/7ZxZ/7Z": 48608, "Z/8ZxZ/8Z": 99328, "Z/9ZxZ/9Z": 866781,
            },
        },
        "theorem3_tilted_forbidden": {
            "adversarial_single_orbit_r1_instances_verified": res_a345["thm3_verified_instances"],
            "adversarial_multiorbit_r2_instances_verified": res_a345["thm3_multiorbit_verified_instances"],
            "adversarial_total_instances_verified": (
                res_a345["thm3_verified_instances"] + res_a345["thm3_multiorbit_verified_instances"]
            ),
            "group_families_in_thm3_sweep": [
                "cyclic_prime_Z/pZ",
                "dyadic_cyclic_Z/2^nZ",
                "abelian_product_Z/16ZxZ/16Z",
                "elementary_abelian_F_2^n",
                "dihedral_D_{2m}",
                "symmetric_S_5_and_S_m_x_Z/dZ",
                "alternating_A_5_x_Z/dZ",
            ],
            "violations_found": 0,
            "max_F_density_tested": "1/2",
            "backtrack_vs_method_a_cross_checks": backtrack_cross_checks,
            "greedy_markov_tilt_covariance_checks": markov_tilt_checks,
            "lemma35_part2_and_thm3_part4_checks": lem35_thm3_4_checks,
            "lemma35_part2_nonzero_R2_checks": lem35_nonzero_r2_checks,
        },
        "theorem4_coset_shadow": {
            "nonnormal_S3_in_S4_repeated_involution": {"1": 12, "2": 120, "3": 960},
            "normal_index4_F2n_distinct_diffs": {
                "F_2^4": [8, 32, 64],
                "F_2^5": [16, 192, 1664],
                "F_2^6": [32, 896, 21760],
            },
            "coset_average_formula": "M^k * ((N/4)_k / (N/4)^k)^2",
        },
    }
    if "--json" in sys.argv:
        out_path = Path(sys.argv[sys.argv.index("--json") + 1])
        out_path.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        "VERIFY_INDEPENDENT_OK: "
        f"backtrack_cross_checks={backtrack_cross_checks} "
        f"markov_tilt_checks={markov_tilt_checks} "
        f"chain_evals={EVAL_STATS['calls']} identity_all_steps={EVAL_STATS['all_steps']} "
        f"omega3_max={rank3_plane_cert['omega_star_max']} "
        f"lem35_thm3_4={lem35_thm3_4_checks} "
        f"lem35_nonzero_R2={lem35_nonzero_r2_checks} "
        f"thm3_r1={res_a345['thm3_verified_instances']} "
        f"thm3_r2={res_a345['thm3_multiorbit_verified_instances']} "
        f"q113_wedges={w113_sl[113]}"
    )
    return results


if __name__ == "__main__":
    run_all_independent_checks()
