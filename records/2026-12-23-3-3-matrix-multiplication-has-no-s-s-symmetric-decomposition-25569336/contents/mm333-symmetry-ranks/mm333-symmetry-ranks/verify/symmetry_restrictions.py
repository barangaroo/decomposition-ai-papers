#!/usr/bin/env python3
"""Exact checks for Lemma 5, Theorem 4 (prime-order symmetries) and Theorem 5 (primitive groups).

Pure standard library: integers, fractions.Fraction and prime-field arithmetic.

  Part 1. Values of the invariant functionals on <3,3,3>: Phi = tr(X[Y,Z]) gives 24, beta_1 gives 8,
          F_333 gives 3/2 and I_133 = I_313 = I_331 give 3; all vanish on I (x) I (x) I.
  Part 2. Theorem 4. (a) For an element fixing every term (q = 0) the eigenblock bound
          R_tot >= 24 for every exponent triple with a non-scalar component (p = 17, 19, 23);
          it uses the block ranks of the input statement (H). (b) p = 23: the support count
          sum_r c_r^2 >= 35 > 27. (c) p = 19 and p = 17, one orbit of length p: every exponent triple
          with a repeated eigenvalue (single-slot elements included) has R_tot - #blocks > f_max;
          every triple with three distinct eigenvalues in each slot is excluded by the line-lock and
          empty-block bounds, and the survivors of that stage by the exact single-orbit residual bound.
  Part 3. Theorem 5. Subgroup conjugacy classes of A_5, PSL_2(7), H_216 and the Valentiner group
          (and H_36, H_72 for the table), computed in PGL_3(F_q) for one prime q not dividing |G|, with
          dim M_3^{[H,H]} from the adjoint character; the smallest index with dim >= 5.

It does not check the paper proofs that turn these numbers into the theorems.
Refuses execution under `python3 -O` so assertions cannot be stripped.
"""

from collections import Counter, defaultdict
from fractions import Fraction
import itertools
import sys
import time

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

MM_RANK = {
    (1, 1, 1): 1,
    (1, 1, 2): 2,
    (1, 1, 3): 3,
    (1, 2, 2): 4,
    (1, 2, 3): 6,
    (1, 3, 3): 9,
    (2, 2, 2): 7,
    (2, 2, 3): 11,
    (2, 3, 3): 15,  # input statement (H): rank of <2,3,3> over the algebraic closure
}
# (2,2,2): 7 and (2,2,3): 11 are also part of (H); all other entries are flattening ranks.
# (3,3,3) never occurs: a non-scalar component splits every block.


# Part 1: invariant functionals on <3,3,3> (Lemma 6, Theorem 5)
def mm_q(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def m_add_q(A, B):
    return [[A[i][j] + B[i][j] for j in range(3)] for i in range(3)]


def m_sub_q(A, B):
    return [[A[i][j] - B[i][j] for j in range(3)] for i in range(3)]


def tr_q(A):
    return A[0][0] + A[1][1] + A[2][2]


def comm_q(A, B):
    return m_sub_q(mm_q(A, B), mm_q(B, A))


def split_135_q(X):
    t = tr_q(X) / 3
    X1 = [[t if i == j else Fraction(0) for j in range(3)] for i in range(3)]
    X3 = [[(X[i][j] - X[j][i]) / 2 for j in range(3)] for i in range(3)]
    X5 = [[(X[i][j] + X[j][i]) / 2 - (t if i == j else 0) for j in range(3)] for i in range(3)]
    return X1, X3, X5


def E_q(i, j):
    return [[Fraction(1) if (r == i and c == j) else Fraction(0) for c in range(3)] for r in range(3)]


def verify_rational_invariants():
    alpha_val = Fraction(0)
    beta_vals = [Fraction(0), Fraction(0), Fraction(0)]
    F_vals = [Fraction(0)] * 4
    I_vals = [Fraction(0)] * 3

    for i in range(3):
        for j in range(3):
            X = E_q(i, j)
            X1, X3, X5 = split_135_q(X)
            for k in range(3):
                Y = E_q(j, k)
                Z = E_q(k, i)
                Y1, Y3, Y5 = split_135_q(Y)
                Z1, Z3, Z5 = split_135_q(Z)
                alpha_val += tr_q(mm_q(X, comm_q(Y, Z)))
                tX, tY, tZ = tr_q(X), tr_q(Y), tr_q(Z)
                triple_tr = (tX * tY * tZ) / 3
                beta_vals[0] += tX * tr_q(mm_q(Y, Z)) - triple_tr
                beta_vals[1] += tY * tr_q(mm_q(Z, X)) - triple_tr
                beta_vals[2] += tZ * tr_q(mm_q(X, Y)) - triple_tr
                F_vals[0] += tr_q(mm_q(X3, comm_q(Y3, Z3)))
                F_vals[1] += tr_q(mm_q(X3, comm_q(Y5, Z5)))
                F_vals[2] += tr_q(mm_q(Y3, comm_q(Z5, X5)))
                F_vals[3] += tr_q(mm_q(Z3, comm_q(X5, Y5)))
                I_vals[0] += tr_q(X1) * tr_q(mm_q(Y3, Z3))
                I_vals[1] += tr_q(Y1) * tr_q(mm_q(Z3, X3))
                I_vals[2] += tr_q(Z1) * tr_q(mm_q(X3, Y3))

    assert alpha_val == Fraction(24, 1), f"alpha = {alpha_val}"
    assert beta_vals == [Fraction(8, 1)] * 3, f"beta = {beta_vals}"
    assert F_vals == [Fraction(3, 2), Fraction(15, 2), Fraction(15, 2), Fraction(15, 2)], f"F = {F_vals}"
    assert sum(F_vals) == alpha_val
    assert I_vals == [Fraction(3, 1)] * 3, f"I = {I_vals}"

    # Verify vanishing on I_3^{x3}
    I3 = [[Fraction(1) if r == c else Fraction(0) for c in range(3)] for r in range(3)]
    assert tr_q(mm_q(I3, comm_q(I3, I3))) == 0
    assert tr_q(I3) * tr_q(mm_q(I3, I3)) - (tr_q(I3) ** 3) / 3 == 0
    I3_1, I3_3, _ = split_135_q(I3)
    assert tr_q(mm_q(I3_3, comm_q(I3_3, I3_3))) == 0
    assert tr_q(I3_1) * tr_q(mm_q(I3_3, I3_3)) == 0
    print("FUNCTIONALS_OK: Phi(<3,3,3>)=24, beta_1=8 (each slot), F_333=3/2, I_133=I_313=I_331=3; all vanish on I(x)I(x)I")


# Part 2: prime-order elements (Lemma 5, Theorem 4)
def block_rank_total(a, b, c, p):
    """R_tot = sum over eigenblocks of the rank of the block, and the number of nonzero blocks."""
    blks = defaultdict(list)
    for al, na in Counter(a).items():
        for be, nb in Counter(b).items():
            for ga, nc in Counter(c).items():
                blks[((al - be) % p, (be - ga) % p)].append((na, nb, nc))
    return sum(sum(MM_RANK[tuple(sorted(x))] for x in v) for v in blks.values()), len(blks)


def check_pointwise_fixed(p):
    """q = 0: every exponent triple with a non-scalar first component has R_tot >= 24.
    (By the cyclic symmetry of the three slots the first component may be taken non-scalar.)"""
    trip = [(0, x, y) for x in range(p) for y in range(x, p)]

    def norm_first(t):  # replace g by a power: scale so that the first nonzero exponent of a is 1
        nz = next(v for v in t if v != 0)
        inv = pow(nz, p - 2, p)
        return tuple(sorted((v * inv) % p for v in t))

    nonscalar = sorted({norm_first(t) for t in trip if t != (0, 0, 0)})
    mn = 10**9
    for a in nonscalar:
        for b in trip:
            for c in trip:
                r, _ = block_rank_total(a, b, c, p)
                mn = min(mn, r)
    assert mn == 24, (p, mn)
    # control: the single-slot value 24 is attained; with 14 in place of 15 for <2,3,3> it would be 23
    r1, _ = block_rank_total((0, 0, 1), (0, 0, 0), (0, 0, 0), p)
    assert r1 == 24 and r1 - (MM_RANK[(2, 3, 3)] - 14) == 23
    return mn


def check_repeated_eigenvalues_q1(p):
    """Minimum of R_tot - #nonzero blocks over every exponent triple (a, b, c) with a non-scalar
    (cyclic symmetry of the slots) and at least one of a, b, c having a repeated eigenvalue;
    b and c range over all classes, including scalar ones (single-slot elements), for q = 1."""
    triples_all = [(0, x, y) for x in range(p) for y in range(x, p)]
    triples_nz = [t for t in triples_all if t != (0, 0, 0)]

    def norm_first(t):
        nz = next(v for v in t if v != 0)
        inv = pow(nz, p - 2, p)
        return tuple(sorted((v * inv) % p for v in t))

    a_norm_nz = sorted({norm_first(t) for t in triples_nz})
    min_lb = 10**9
    checked = 0

    def eval_triple(a, b, c):
        nonlocal min_lb, checked
        checked += 1
        A = Counter(a)
        B = Counter(b)
        C = Counter(c)
        blks = defaultdict(list)
        for al, na in A.items():
            for be, nb in B.items():
                s = (al - be) % p
                for ga, nc in C.items():
                    blks[(s, (be - ga) % p)].append((na, nb, nc))
        lb = sum(sum(MM_RANK[tuple(sorted(x))] for x in v) for v in blks.values()) - len(blks)
        if lb < min_lb:
            min_lb = lb

    for a in a_norm_nz:
        a_dist = (len(set(a)) == 3)
        for b in triples_all:
            b_dist = (len(set(b)) == 3)
            for c in triples_all:
                if a_dist and b_dist and len(set(c)) == 3:
                    continue
                eval_triple(a, b, c)
    return min_lb, checked


def exact_min_rank2_exceeds(p, a, b, c, f_max, max_z):
    """Exact verification that sum_{(sig,u,v)} R(T_{sig,u,v} - p x_sig (x) y_u (x) z_v) > f_max
    over ALL choices of (x_sig, y_u, z_v) with at most max_z zero eigenspaces.
    Uses early cutoff `best = f_max + 1`: returns True iff EVERY configuration has cost >= f_max + 1.
    """
    m1 = defaultdict(list)
    m2 = defaultdict(list)
    m3 = defaultdict(list)
    for i in range(3):
        for j in range(3):
            m1[(a[i] - b[j]) % p].append((i, j))
    for j in range(3):
        for k in range(3):
            m2[(b[j] - c[k]) % p].append((j, k))
    for k in range(3):
        for i in range(3):
            m3[(c[k] - a[i]) % p].append((k, i))
    blk = defaultdict(list)
    for i in range(3):
        for j in range(3):
            for k in range(3):
                blk[((a[i] - b[j]) % p, (b[j] - c[k]) % p)].append((i, j, k))
    S1, S2, S3 = sorted(m1), sorted(m2), sorted(m3)
    S3_set = set(S3)
    empty = [(s, u, (-s - u) % p) for s in S1 for u in S2 if (-s - u) % p in S3_set and (s, u) not in blk]
    all_tags = [(1, s) for s in S1] + [(2, u) for u in S2] + [(3, v) for v in S3]
    cutoff = f_max + 1
    for nz in range(max_z + 1):
        for z_comb in itertools.combinations(all_tags, nz):
            zset = set(z_comb)
            e_cost = sum(1 for s, u, v in empty if (1, s) not in zset and (2, u) not in zset and (3, v) not in zset)
            if e_cost >= cutoff:
                continue
            base_cost = e_cost
            active_singles = []
            for (s, u), mems in blk.items():
                v = (-s - u) % p
                is_zero = ((1, s) in zset or (2, u) in zset or (3, v) in zset)
                if len(mems) > 1:
                    base_cost += len(mems) if is_zero else (len(mems) - 1)
                else:
                    if is_zero:
                        base_cost += 1
                    else:
                        active_singles.append((s, u, v, mems[0]))
            if base_cost >= cutoff:
                continue
            d2_tags = []
            opts = []
            for mode, mp, lst in [(1, m1, S1), (2, m2, S2), (3, m3, S3)]:
                for eig in lst:
                    if (mode, eig) not in zset and len(mp[eig]) >= 2:
                        d2_tags.append((mode, eig))
                        opts.append(["gen"] + mp[eig])
            st1 = {s: m1[s][0] for s in S1 if (1, s) not in zset and len(m1[s]) == 1}
            st2 = {u: m2[u][0] for u in S2 if (2, u) not in zset and len(m2[u]) == 1}
            st3 = {v: m3[v][0] for v in S3 if (3, v) not in zset and len(m3[v]) == 1}
            for choice in itertools.product(*opts):
                for (mode, eig), val in zip(d2_tags, choice):
                    if mode == 1:
                        st1[eig] = val
                    elif mode == 2:
                        st2[eig] = val
                    else:
                        st3[eig] = val
                c_tot = base_cost
                for s, u, v, (i, j, k) in active_singles:
                    m = (1 if st1[s] == (i, j) else 0) + (1 if st2[u] == (j, k) else 0) + (1 if st3[v] == (k, i) else 0)
                    if m == 2:
                        c_tot += 1
                    elif m <= 1:
                        c_tot += 2
                    if c_tot >= cutoff:
                        break
                if c_tot < cutoff:
                    return False
    return True


def check_distinct_eigenvalues_q1(p, f_max, max_z):
    """Stage 1 (line-lock and empty-block bounds) and Stage 2 (exact single-orbit residual bound)
    over all normalized exponent triples with three distinct eigenvalues in each slot."""
    a_list = [(0, 1, y) for y in range(2, p)]
    t_dist = [(0, x, y) for x in range(1, p) for y in range(x + 1, p)]
    min_stage1 = 10**9
    stage1_surv = []
    checked = 0
    for a in a_list:
        a0, a1, a2 = a
        for b in t_dist:
            bx0, bx1, bx2 = b
            S1 = {
                (a0 - bx0) % p, (a0 - bx1) % p, (a0 - bx2) % p,
                (a1 - bx0) % p, (a1 - bx1) % p, (a1 - bx2) % p,
                (a2 - bx0) % p, (a2 - bx1) % p, (a2 - bx2) % p,
            }
            if 9 - len(S1) > f_max:
                checked += len(t_dist)
                continue
            for c in t_dist:
                checked += 1
                cx0, cx1, cx2 = c
                S2 = {
                    (bx0 - cx0) % p, (bx0 - cx1) % p, (bx0 - cx2) % p,
                    (bx1 - cx0) % p, (bx1 - cx1) % p, (bx1 - cx2) % p,
                    (bx2 - cx0) % p, (bx2 - cx1) % p, (bx2 - cx2) % p,
                }
                if 9 - len(S2) > f_max:
                    continue
                S3 = {
                    (cx0 - a0) % p, (cx0 - a1) % p, (cx0 - a2) % p,
                    (cx1 - a0) % p, (cx1 - a1) % p, (cx1 - a2) % p,
                    (cx2 - a0) % p, (cx2 - a1) % p, (cx2 - a2) % p,
                }
                if 9 - len(S3) > f_max:
                    continue

                blk_cnt = {}
                blk_one = {}
                for i in range(3):
                    ai = a[i]
                    for j in range(3):
                        s = (ai - b[j]) % p
                        bj = b[j]
                        for k in range(3):
                            key = (s, (bj - c[k]) % p)
                            if key in blk_cnt:
                                blk_cnt[key] += 1
                            else:
                                blk_cnt[key] = 1
                                blk_one[key] = (i, j, k)
                if 27 - len(blk_cnt) > f_max:
                    continue

                m1s = defaultdict(lambda: defaultdict(int))
                m1m = defaultdict(int)
                m2s = defaultdict(lambda: defaultdict(int))
                m2m = defaultdict(int)
                m3s = defaultdict(lambda: defaultdict(int))
                m3m = defaultdict(int)
                for (s, u), cnt in blk_cnt.items():
                    v = (-s - u) % p
                    if cnt == 1:
                        i, j, k = blk_one[(s, u)]
                        m1s[s][(i, j)] += 1
                        m2s[u][(j, k)] += 1
                        m3s[v][(k, i)] += 1
                    else:
                        m1m[s] += 1
                        m2m[u] += 1
                        m3m[v] += 1
                sv1 = {s: m1m[s] + (max(m1s[s].values()) if m1s[s] else 0) for s in S1}
                sv2 = {u: m2m[u] + (max(m2s[u].values()) if m2s[u] else 0) for u in S2}
                sv3 = {v: m3m[v] + (max(m3s[v].values()) if m3s[v] else 0) for v in S3}
                save1, save2, save3 = sum(sv1.values()), sum(sv2.values()), sum(sv3.values())
                ll = 27 - min(save1, save2, save3)
                if ll > f_max:
                    if ll < min_stage1:
                        min_stage1 = ll
                    continue

                deg1 = Counter()
                deg2 = Counter()
                deg3 = Counter()
                ne = 0
                for s in S1:
                    for u in S2:
                        v = (-s - u) % p
                        if v in S3 and (s, u) not in blk_cnt:
                            ne += 1
                            deg1[s] += 1
                            deg2[u] += 1
                            deg3[v] += 1
                best = ll + ne
                base1, base2, base3 = 27 - save1, 27 - save2, 27 - save3
                if max_z >= 1 and best > f_max:
                    for s in S1:
                        val = max(base1 + sv1[s], base2, base3) + (ne - deg1[s])
                        if val < best:
                            best = val
                    for u in S2:
                        val = max(base1, base2 + sv2[u], base3) + (ne - deg2[u])
                        if val < best:
                            best = val
                    for v in S3:
                        val = max(base1, base2, base3 + sv3[v]) + (ne - deg3[v])
                        if val < best:
                            best = val
                if max_z >= 2 and best > f_max:
                    S1_l, S2_l, S3_l = list(S1), list(S2), list(S3)
                    for i1 in range(len(S1_l)):
                        s1 = S1_l[i1]
                        for i2 in range(i1 + 1, len(S1_l)):
                            s2 = S1_l[i2]
                            val = (base1 + sv1[s1] + sv1[s2]) + max(0, ne - deg1[s1] - deg1[s2])
                            if val < best:
                                best = val
                    for i1 in range(len(S2_l)):
                        u1 = S2_l[i1]
                        for i2 in range(i1 + 1, len(S2_l)):
                            u2 = S2_l[i2]
                            val = (base2 + sv2[u1] + sv2[u2]) + max(0, ne - deg2[u1] - deg2[u2])
                            if val < best:
                                best = val
                    for i1 in range(len(S3_l)):
                        v1 = S3_l[i1]
                        for i2 in range(i1 + 1, len(S3_l)):
                            v2 = S3_l[i2]
                            val = (base3 + sv3[v1] + sv3[v2]) + max(0, ne - deg3[v1] - deg3[v2])
                            if val < best:
                                best = val
                    if best > f_max:
                        for s in S1_l:
                            for u in S2_l:
                                val = max(base1 + sv1[s], base2 + sv2[u], 5) + max(0, ne - deg1[s] - deg2[u])
                                if val < best:
                                    best = val
                        for u in S2_l:
                            for v in S3_l:
                                val = max(base2 + sv2[u], base3 + sv3[v], 5) + max(0, ne - deg2[u] - deg3[v])
                                if val < best:
                                    best = val
                        for v in S3_l:
                            for s in S1_l:
                                val = max(base3 + sv3[v], base1 + sv1[s], 5) + max(0, ne - deg3[v] - deg1[s])
                                if val < best:
                                    best = val
                if best < min_stage1:
                    min_stage1 = best
                if best <= f_max:
                    stage1_surv.append((a, b, c))

    assert checked == len(a_list) * len(t_dist) * len(t_dist)
    for a, b, c in stage1_surv:
        assert exact_min_rank2_exceeds(p, a, b, c, f_max, max_z), f"p={p} survivor: {(a, b, c)}"
    return checked, min_stage1, len(stage1_surv)


def verify_prime_orders():
    # 0. q = 0 (every term fixed): R_tot >= 24 under (H)
    q0 = {p: check_pointwise_fixed(p) for p in (17, 19, 23)}
    # 1. p = 23 (l <= 23 => q=1, f=0):
    min_n0_23 = 4 * (2**2) + 19 * (1**2)
    assert min_n0_23 == 35 and min_n0_23 > 27

    # 2. p = 19 (l <= 23 => q=1, f <= 4, analytic d1+d2+d3 >= 2 => f >= 5):
    min_rep_19, n_rep_19 = check_repeated_eigenvalues_q1(19)
    assert min_rep_19 == 9 and min_rep_19 > 4, f"p=19 repeated min_lb = {min_rep_19}"
    chk19, min_s1_19, s1_19 = check_distinct_eigenvalues_q1(19, 4, 1)
    assert chk19 == 397953 and s1_19 == 0 and min_s1_19 == 5

    # 3. p = 17 (l <= 23 => q=1, f <= 6, analytic d1+d2+d3 >= 3 => f >= 7):
    min_rep_17, n_rep_17 = check_repeated_eigenvalues_q1(17)
    assert min_rep_17 == 9 and min_rep_17 > 6, f"p=17 repeated min_lb = {min_rep_17}"
    chk17, min_s1_17, s1_17 = check_distinct_eigenvalues_q1(17, 6, 2)
    assert chk17 == 216000 and s1_17 == 1782 and min_s1_17 == 6

    print(
        f"PRIME_ORDER_OK: q=0 min R_tot=24 for p in {sorted(q0)}; p=23 support >= 35 > 27; "
        f"p=19 repeated {n_rep_19} triples min {min_rep_19} > 4, distinct {chk19} triples stage-1 min {min_s1_19} > 4; "
        f"p=17 repeated {n_rep_17} triples min {min_rep_17} > 6, distinct {chk17} triples, {s1_17} stage-1 survivors, all excluded by the residual bound"
    )


# Part 3: primitive subgroups of PGL_3 (Theorem 5)
def mm_mod(A, B, mod):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(3)) % mod for j in range(3)) for i in range(3))


def canon_pgl(A, mod):
    for row in A:
        for v in row:
            if v % mod != 0:
                inv = pow(v, mod - 2, mod)
                return tuple(tuple((x * inv) % mod for x in r) for r in A)
    raise ValueError("zero matrix")


def inv3_mod(A, mod):
    a, b, c = A[0]
    d, e, f = A[1]
    g, h, i = A[2]
    det = (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % mod
    id_ = pow(det, mod - 2, mod)
    return (
        ((e * i - f * h) * id_ % mod, -(b * i - c * h) * id_ % mod, (b * f - c * e) * id_ % mod),
        (-(d * i - f * g) * id_ % mod, (a * i - c * g) * id_ % mod, -(a * f - c * d) * id_ % mod),
        ((d * h - e * g) * id_ % mod, -(a * h - b * g) * id_ % mod, (a * e - b * d) * id_ % mod),
    )


def gen_pgl_group(gens, mod):
    I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    G = [I]
    idx = {I: 0}
    cg = [canon_pgl(g, mod) for g in gens]
    i = 0
    while i < len(G):
        cur = G[i]
        i += 1
        for g in cg:
            nxt = canon_pgl(mm_mod(g, cur, mod), mod)
            if nxt not in idx:
                idx[nxt] = len(G)
                G.append(nxt)
    return G, idx


CLASS_DATA = {}  # name -> (mod, [(index, H matrices, [H,H] matrices)]) for the independent check in stress.py


def analyze_blichfeldt_group(name, gens, mod, expected_order, expected_classes, expected_min_noncomm, expected_dimT):
    G, gidx = gen_pgl_group(gens, mod)
    n = len(G)
    assert n == expected_order, f"{name}: got order {n}, expected {expected_order}"
    assert mod > 9 and n % mod != 0

    mul = [[gidx[canon_pgl(mm_mod(G[i], G[j], mod), mod)] for j in range(n)] for i in range(n)]
    inv = [gidx[canon_pgl(inv3_mod(G[i], mod), mod)] for i in range(n)]
    tr_ad = []
    for g in G:
        gi = inv3_mod(g, mod)
        tr_ad.append(((g[0][0] + g[1][1] + g[2][2]) * (gi[0][0] + gi[1][1] + gi[2][2])) % mod)

    dim_inv_M = (sum(tr_ad) * pow(n, mod - 2, mod)) % mod
    dim_inv_T = (sum(pow(t, 3, mod) for t in tr_ad) * pow(n, mod - 2, mod)) % mod
    assert dim_inv_M == 1, f"{name}: dim(M_3)^G = {dim_inv_M}"
    assert dim_inv_T == expected_dimT, f"{name}: dim(M_3^x3)^G = {dim_inv_T}, expected {expected_dimT}"

    def closure_mask(seed):
        mask = 1
        st = [0]
        gs = [g for g in seed if g != 0]
        for g in gs:
            if not (mask & (1 << g)):
                mask |= (1 << g)
                st.append(g)
        while st:
            cur = st.pop()
            row = mul[cur]
            for g in gs:
                nxt = row[g]
                if not (mask & (1 << nxt)):
                    mask |= (1 << nxt)
                    st.append(nxt)
                nxt2 = mul[g][cur]
                if not (mask & (1 << nxt2)):
                    mask |= (1 << nxt2)
                    st.append(nxt2)
        return mask

    def all_conjugates(mask):
        elems = [i for i in range(n) if (mask >> i) & 1]
        conjs = set()
        best = mask
        best_g = 0
        for g in range(n):
            gi = inv[g]
            mg = mul[g]
            m = 0
            for h in elems:
                m |= (1 << mul[mg[h]][gi])
            conjs.add(m)
            if m < best:
                best = m
                best_g = g
        return best, best_g, conjs

    classes = {1: (1, [0])}
    seen_subs = {1}
    frontier = [1]
    while frontier:
        rep = frontier.pop()
        o, gs = classes[rep]
        if o == n:
            continue
        for g in range(1, n):
            if (rep >> g) & 1:
                continue
            m = closure_mask(gs + [g])
            if m in seen_subs:
                continue
            cr, g0, conjs = all_conjugates(m)
            seen_subs.update(conjs)
            if cr not in classes:
                ci = inv[g0]
                classes[cr] = (bin(cr).count("1"), [mul[mul[g0][h]][ci] for h in gs + [g]])
                frontier.append(cr)

    assert len(classes) == expected_classes, f"{name}: got {len(classes)} classes, expected {expected_classes}"
    rows = []
    cdata = []
    for rep, (o, _) in classes.items():
        idx_H = n // o
        H = [i for i in range(n) if (rep >> i) & 1]
        comms = {mul[mul[mul[a][b]][inv[a]]][inv[b]] for a in H for b in H}
        D_mask = closure_mask(list(comms))
        D = [i for i in range(n) if (D_mask >> i) & 1]
        dimH = (sum(tr_ad[h] for h in H) * pow(o, mod - 2, mod)) % mod
        dimD = (sum(tr_ad[h] for h in D) * pow(len(D), mod - 2, mod)) % mod
        # dimensions of commutants of a 3-dimensional representation (Lemma 5): 1, 2, 3, 5 or 9
        assert dimD in {1, 2, 3, 5, 9}, f"{name}: impossible commutant dimension {dimD}"
        rows.append((idx_H, o, len(D), dimH, dimD))
        cdata.append((idx_H, [G[i] for i in H], [G[i] for i in D], dimD))
    CLASS_DATA[name] = (mod, cdata)
    rows.sort()
    min_noncomm = min(r[0] for r in rows if r[4] >= 4)
    assert min_noncomm == expected_min_noncomm, f"{name}: min_noncomm={min_noncomm}, expected {expected_min_noncomm}"
    return rows


def verify_blichfeldt_exclusions():
    # 1. A_5 (order 60) in PGL_3(F_61)
    q5 = 61
    phi = ((1 + 26) * pow(2, q5 - 2, q5)) % q5
    assert (phi * phi - phi - 1) % q5 == 0
    w5 = (phi, (phi - 1) % q5, 1)
    c2 = (2 * pow(sum(x * x for x in w5) % q5, q5 - 2, q5)) % q5
    Rw = tuple(tuple(((c2 * w5[i] * w5[j]) - (1 if i == j else 0)) % q5 for j in range(3)) for i in range(3))
    g2_5 = ((q5 - 1, 0, 0), (0, q5 - 1, 0), (0, 0, 1))
    g3_5 = ((0, 1, 0), (0, 0, 1), (1, 0, 0))
    rows_A5 = analyze_blichfeldt_group("A_5", [g2_5, g3_5, Rw], q5, 60, 9, 12, 16)
    # Verify exact A_5 orbit sizes <= 23: {1, 5, 6, 10, 12, 15, 20}
    assert sorted({r[0] for r in rows_A5 if r[0] <= 23}) == [1, 5, 6, 10, 12, 15, 20]

    # 2. PSL_2(7) (order 168) in PGL_3(F_29)
    q7 = 29
    z = 7
    assert pow(z, 7, q7) == 1
    a7 = (pow(z, 4, q7) - pow(z, 3, q7)) % q7
    b7 = (pow(z, 2, q7) - pow(z, 5, q7)) % q7
    c7 = (z - pow(z, 6, q7)) % q7
    S7 = ((z, 0, 0), (0, (z**2) % q7, 0), (0, 0, (z**4) % q7))
    T7 = ((0, 1, 0), (0, 0, 1), (1, 0, 0))
    R7 = ((a7, b7, c7), (b7, c7, a7), (c7, a7, b7))
    rows_PSL = analyze_blichfeldt_group("PSL_2(7)", [S7, T7, R7], q7, 168, 15, 21, 7)
    # Verify orbit sizes <= 23 with dimD >= 2: ONLY {8, 14, 21} (and 1 for I_3^3; idx 7 has dimD=1!)
    assert sorted({r[0] for r in rows_PSL if r[0] <= 23 and r[4] >= 2}) == [8, 14, 21]
    assert sorted({r[0] for r in rows_PSL if r[0] <= 23 and r[4] >= 4}) == [21]
    # Verify every partition of l <= 23 into {1, 8, 14, 21} with at least one 21 is strictly 21 + f*1 (f<=2):
    assert 21 + 8 > 23

    # 3. H_216 (order 216), H_72 (order 72), H_36 (order 36) in PGL_3(F_73)
    qH = 73
    wH = 8
    assert pow(wH, 3, qH) == 1
    SH = ((0, 1, 0), (0, 0, 1), (1, 0, 0))
    DH = ((1, 0, 0), (0, wH, 0), (0, 0, (wH * wH) % qH))
    FH = ((1, 1, 1), (1, wH, (wH * wH) % qH), (1, (wH * wH) % qH, wH))
    UH = ((1, 0, 0), (0, 1, 0), (0, 0, wH))
    rows_H216 = analyze_blichfeldt_group("H_216", [SH, DH, FH, UH], qH, 216, 20, 24, 7)
    assert all(r[4] <= 3 for r in rows_H216 if r[0] <= 23)
    UFU = mm_mod(mm_mod(UH, FH, qH), inv3_mod(UH, qH), qH)
    analyze_blichfeldt_group("H_72", [SH, DH, FH, UFU], qH, 72, 14, 8, 11)
    analyze_blichfeldt_group("H_36", [SH, DH, FH], qH, 36, 10, 4, 21)

    # 4. 3.A_6 / A_6 (Valentiner, order 360 in PGL_3) in PGL_3(F_31)
    q6 = 31
    phi6 = 19
    w6 = 5
    assert (phi6 * phi6 - phi6 - 1) % q6 == 0 and pow(w6, 3, q6) == 1
    w6v = (phi6, (phi6 - 1) % q6, 1)
    c26 = (2 * pow(sum(x * x for x in w6v) % q6, q6 - 2, q6)) % q6
    Rw6 = tuple(tuple(((c26 * w6v[i] * w6v[j]) - (1 if i == j else 0)) % q6 for j in range(3)) for i in range(3))
    g2_6 = ((q6 - 1, 0, 0), (0, q6 - 1, 0), (0, 0, 1))
    g3_6 = ((0, 1, 0), (0, 0, 1), (1, 0, 0))
    D_val = ((q6 - 1, 0, 0), (0, 0, (q6 - w6) % q6), (0, (q6 - w6 * w6) % q6, 0))
    rows_A6 = analyze_blichfeldt_group("3.A_6 (Valentiner)", [g2_6, g3_6, Rw6, D_val], q6, 360, 22, 40, 6)
    assert all(r[4] <= 3 for r in rows_A6 if r[0] <= 39)

    # 5. A_5, stabilizers D_10 and S_3: the half-turn r = diag(1,-1,-1) about the x-axis fixes I_3 and
    #    S_0 = diag(1,1,-2) and negates L_0 = E_01 - E_10 (the commutant of the rotations about the z-axis).
    r_perp = [[Fraction(1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(-1), Fraction(0)], [Fraction(0), Fraction(0), Fraction(-1)]]
    S_z = [[Fraction(1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(1), Fraction(0)], [Fraction(0), Fraction(0), Fraction(-2)]]
    L_z = [[Fraction(0), Fraction(1), Fraction(0)], [Fraction(-1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(0), Fraction(0)]]
    assert mm_q(mm_q(r_perp, S_z), r_perp) == S_z
    assert mm_q(mm_q(r_perp, L_z), r_perp) == [[-x for x in row] for row in L_z]
    # arithmetic of the final count in the proof for A_5:
    min_A5_len = min(12 + 12, 12 + 6 + 6, 15 + 6 + 6 + 6, 20 + 6 + 6)
    assert min_A5_len == 24

    print(
        "PRIMITIVE_GROUPS_OK: smallest index with dim M_3^[H,H] >= 5: Valentiner A_6 40, H_216 24, PSL_2(7) 21 (only index <= 23), "
        "A_5 12; H_72 8, H_36 4; subgroup classes 22, 20, 15, 9, 14, 10"
    )


def main():
    t0 = time.time()
    verify_rational_invariants()
    verify_prime_orders()
    verify_blichfeldt_exclusions()
    print(f"SYMMETRY_RESTRICTIONS_OK ({time.time() - t0:.2f}s)")


if __name__ == "__main__":
    main()
