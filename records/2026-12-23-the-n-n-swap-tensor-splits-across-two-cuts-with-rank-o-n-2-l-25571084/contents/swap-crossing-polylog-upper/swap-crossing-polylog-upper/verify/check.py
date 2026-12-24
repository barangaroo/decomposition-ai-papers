#!/usr/bin/env python3
"""Exact integer checks for "Multi-color fermion shells split the swap tensor".

Standard library only, integer arithmetic only.

    python3 check.py            # Theorems 1, 3, 4 on finite cases; Table 1 and Table 2 values
    python3 check.py --base     # known small cases and a published baseline value
    python3 check.py --mutate   # four deliberate errors; exits 0 only if all four are rejected
"""

import argparse
import functools
import math
import sys
from itertools import product

if not __debug__:
    raise RuntimeError("Verification requires assertions. Run without python -O.")


def comb(n, k):
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


def log2_3(x):
    """log2(x) rounded to three decimals, computed exactly from x**10000."""
    assert x >= 1
    k = (x ** 10000).bit_length() - 1      # floor(10000 * log2 x)
    q, r = divmod(k, 10)
    if r >= 5:
        q += 1
    return "%d.%03d" % divmod(q, 1000)


def ratio2(a, b):
    """a / b rounded down to two decimals, exact."""
    q = 100 * a // b
    return "%d.%02d" % divmod(q, 100)


def ratio1(a, b):
    """a / b rounded down to one decimal, exact."""
    q = 10 * a // b
    return "%d.%d" % divmod(q, 10)


# ---------------------------------------------------------------------------
# The d-color exterior algebra over Z and the matrices of Theorem 1
# ---------------------------------------------------------------------------

def build_shell_crossing(d, M, V, *, flip_mark_sign=False, drop_top_shell=False):
    """Integer matrices A_s, B_s (s in M1) and C_t, D_t (t in M2) of Theorem 1.

    Returns (n, m, M1, M2, A, B, C, D, all_states, modes, state_E) with
    n = q_o^(d)(M), m = q_o^(d)(V).
    """
    assert d >= 1 and M >= 1 and V >= 0
    maxE = V + M
    modes = [(lvl, a) for lvl in range(maxE) if 2 * lvl + 1 <= maxE for a in range(d)]
    mode_energy = [2 * lvl + 1 for (lvl, _) in modes]
    mode_map = {ma: idx for idx, ma in enumerate(modes)}

    states_by_E = {e: [] for e in range(maxE + 1)}

    def gen(idx, cur_E, cur):
        states_by_E[cur_E].append(cur)
        for j in range(idx, len(modes)):
            ne = cur_E + mode_energy[j]
            if ne <= maxE:
                gen(j + 1, ne, cur + (j,))

    gen(0, 0, ())
    all_states = [s for e in range(maxE + 1) for s in states_by_E[e]]
    s2i = {s: i for i, s in enumerate(all_states)}
    state_E = [sum(mode_energy[j] for j in s) for s in all_states]

    def create(midx, vec):
        out = {}
        for si, val in vec.items():
            tup = all_states[si]
            if midx in tup:
                continue
            pos = sum(1 for x in tup if x < midx)
            ni = s2i.get(tup[:pos] + (midx,) + tup[pos:])
            if ni is not None:
                out[ni] = out.get(ni, 0) + (-val if pos & 1 else val)
        return {k: v for k, v in out.items() if v}

    def annihilate(midx, vec):
        out = {}
        for si, val in vec.items():
            tup = all_states[si]
            if midx not in tup:
                continue
            pos = tup.index(midx)
            ni = s2i[tup[:pos] + tup[pos + 1:]]
            out[ni] = out.get(ni, 0) + (-val if pos & 1 else val)
        return {k: v for k, v in out.items() if v}

    def normal_ordered(slots, vec):
        """Apply :psi_[j1]^(a1)(1) ... psi_[jl]^(al)(1): to vec, by summing over the
        choice of creation part (set S) or annihilation part for each slot."""
        l = len(slots)
        total = {}
        for mask in range(1 << l):
            S = [u for u in range(l) if (mask >> u) & 1]
            T = [u for u in range(l) if not (mask >> u) & 1]
            inv = sum(1 for t in T for s in S if t < s)
            cur = {k: (-v if inv & 1 else v) for k, v in vec.items()}
            for u in reversed(T):
                j, a = slots[u]
                nxt = {}
                for k_mode in range(maxE):
                    midx = mode_map.get((k_mode, a))
                    if midx is None:
                        break
                    coeff = (-1) ** j * comb(k_mode + j, j)
                    for si, val in annihilate(midx, cur).items():
                        nxt[si] = nxt.get(si, 0) + coeff * val
                cur = {k: v for k, v in nxt.items() if v}
                if not cur:
                    break
            if not cur:
                continue
            for u in reversed(S):
                j, a = slots[u]
                nxt = {}
                for k_mode in range(j, maxE):
                    midx = mode_map.get((k_mode, a))
                    if midx is None:
                        break
                    coeff = comb(k_mode, j)
                    for si, val in create(midx, cur).items():
                        nxt[si] = nxt.get(si, 0) + coeff * val
                cur = {k: v for k, v in nxt.items() if v}
                if not cur:
                    break
            for si, val in cur.items():
                total[si] = total.get(si, 0) + val
        return {k: v for k, v in total.items() if v}

    def dual_terms(tup):
        """Terms of T(f): reversed order, coefficient prod (-1)^{m_u} binom(m_u, j_u)."""
        terms = [(1, [])]
        for mu, au in [modes[idx] for idx in reversed(tup)]:
            terms = [(c * (-1) ** mu * comb(mu, j), lst + [(j, au)])
                     for c, lst in terms for j in range(mu + 1)]
        return terms

    wire_states = states_by_E[M]
    act_states = states_by_E[V]
    n, m = len(wire_states), len(act_states)
    act = [s2i[s] for s in act_states]
    shift_to_k = {2 * k + 2 - M: k for k in range(M)}

    M1 = [si for si in range(len(all_states)) if (state_E[si] - V) in shift_to_k]
    M2 = [si for si in range(len(all_states)) if (V - state_E[si]) in shift_to_k]
    if drop_top_shell and M1:
        top = max(state_E[si] for si in M1)
        M1 = [si for si in M1 if state_E[si] != top]

    cols = set(act) | set(M1) | set(M2)

    Y_bare = []
    for g in wire_states:
        slots = [modes[idx] for idx in g]
        mat = {}
        for ci in cols:
            for ri, val in normal_ordered(slots, {ci: 1}).items():
                if ri in cols:
                    mat[(ri, ci)] = val
        Y_bare.append(mat)

    Y_dual = []
    for f in wire_states:
        by_r = {}
        for coeff, slots in dual_terms(f):
            r = sum(2 * j + 1 for (j, _) in slots)
            by_r.setdefault(r, []).append((coeff, slots))
        r_mats = {}
        for r, tl in by_r.items():
            mat = {}
            for ci in cols:
                agg = {}
                for coeff, slots in tl:
                    for ri, val in normal_ordered(slots, {ci: coeff}).items():
                        if ri in cols:
                            agg[ri] = agg.get(ri, 0) + val
                for ri, val in agg.items():
                    if val:
                        mat[(ri, ci)] = val
            r_mats[r] = mat
        Y_dual.append(r_mats)

    sigma = (-1) ** M
    off = 0 if flip_mark_sign else 1

    def mu(r, k):  # mu_{M,r,k} = (-1)^{M+k+1} binom((M+r)/2 - 1, k)
        return (-1) ** (M + k + off) * comb((M + r) // 2 - 1, k)

    A, B = [], []
    for s in M1:
        k = shift_to_k[state_E[s] - V]
        a_s = [[sum(mu(r, k) * rm.get((s, aj), 0) for r, rm in Y_dual[i].items())
                for aj in act] for i in range(n)]
        b_s = [[Y_bare[i].get((al, s), 0) for al in act] for i in range(n)]
        A.append(a_s)
        B.append(b_s)
    C, D = [], []
    for s in M2:
        k = shift_to_k[V - state_E[s]]
        c_s = [[-sigma * sum(mu(r, k) * rm.get((al, s), 0) for r, rm in Y_dual[i].items())
                for al in act] for i in range(n)]
        d_s = [[Y_bare[i].get((s, aj), 0) for aj in act] for i in range(n)]
        C.append(c_s)
        D.append(d_s)
    return n, m, M1, M2, A, B, C, D, all_states, modes, state_E


def assert_crossing(n, m, A, B, C, D):
    """Identity (1.1): sum_s A_s[i][j] B_s[g][l] + sum_t C_t[i][l] D_t[g][j] = [i=g][j=l]."""
    for i in range(n):
        for g in range(n):
            for j in range(m):
                for l in range(m):
                    tot = sum(A[s][i][j] * B[s][g][l] for s in range(len(A)))
                    tot += sum(C[t][i][l] * D[t][g][j] for t in range(len(C)))
                    assert tot == (1 if (i == g and j == l) else 0), (i, g, j, l, tot)


def assert_hurwitz(n, m, A, B, C, D):
    """4 (sum x_i^2)(sum y_j^2) = sum (u+v)^2 - (u-v)^2 over the products u v of both cuts,
    which is the complex sum of squares of (1.2) multiplied by 4."""
    xs = [3 * i + 1 for i in range(n)]
    ys = [5 * j - 2 for j in range(m)]
    lhs = 4 * sum(x * x for x in xs) * sum(y * y for y in ys)
    rhs = 0
    for F, G in ((A, B), (C, D)):
        for s in range(len(F)):
            u = sum(F[s][i][j] * xs[i] * ys[j] for i in range(n) for j in range(m))
            v = sum(G[s][i][j] * xs[i] * ys[j] for i in range(n) for j in range(m))
            rhs += (u + v) ** 2 - (u - v) ** 2
    assert lhs == rhs


# ---------------------------------------------------------------------------
# Shell dimensions q_o^(d)(E) = [q^E] prod_k (1 + q^(2k+1))^d
# ---------------------------------------------------------------------------

def q_d(d, maxE):
    c = [0] * (maxE + 1)
    c[0] = 1
    for lvl in range(maxE):
        w = 2 * lvl + 1
        if w > maxE:
            break
        nc = c[:]
        for j in range(1, min(d, maxE // w) + 1):
            bc, jw = comb(d, j), j * w
            for k in range(jw, maxE + 1):
                nc[k] += bc * c[k - jw]
        c = nc
    return c


def least_M(d, N):
    """Least M >= 1 with q_o^(d)(M) >= N, together with q_o^(d) up to 4M."""
    M = 1
    while True:
        c = q_d(d, 4 * M)
        hit = next((i for i in range(1, 4 * M + 1) if c[i] >= N), None)
        if hit is not None and 4 * hit <= 4 * M:
            return hit, c[:4 * hit + 1]
        M *= 2


def even_cumulative(c, top):
    out, acc = [0] * (top + 1), 0
    for u in range(top + 1):
        if u % 2 == 0:
            acc += c[u]
        out[u] = acc
    return out


@functools.lru_cache(maxsize=None)
def square_bounds(d, N):
    """For least M with q_o^(d)(M) >= N: (M, P, P_split, D_sum).

    P       = (B_even(2M) - 1) + B_even(2M - 2)         [Theorem 1, eq. (2.3)]
    P_split = sum_s min(B_even(2M+2s), B_even(2M-2s))   [two-cut grouping of the
    D_sum   = sum_s isqrt(B_even(2M+2s) B_even(2M-2s))   rank bounds in Bulgaru, Thm 19.3]
    """
    M, c = least_M(d, N)
    Be = even_cumulative(c, 4 * M)
    P = (Be[2 * M] - 1) + Be[2 * M - 2]
    Ps = sum(min(Be[2 * M + 2 * s], Be[2 * M - 2 * s]) for s in range(-M, M + 1))
    Ds = sum(math.isqrt(Be[2 * M + 2 * s] * Be[2 * M - 2 * s]) for s in range(-M, M + 1))
    return M, P, Ps, Ds


def best_over_d(N, which, dmax=80):
    best = None
    for d in range(1, dmax + 1):
        M, P, Ps, Ds = square_bounds(d, N)
        val = {"P": P, "split": Ps, "D": Ds}[which]
        if best is None or val < best[0]:
            best = (val, d, M)
    return best


def single_species(N):
    """Exact-level single-species construction: least h with p(h) = q_o^(1)(2h) >= N,
    P = 2 Q(2h), SOS = 4 Q(2h), Q(T) = sum_{E <= 2T} q_o^(1)(E)."""
    H = 8
    while True:
        c = q_d(1, 4 * H)
        h = next((x for x in range(1, H + 1) if c[2 * x] >= N), None)
        if h is not None:
            Q = sum(c[:4 * h + 1])
            return h, 2 * Q, 4 * Q
        H *= 2


# ---------------------------------------------------------------------------
# Theorem 4: M = V = 2 collapse
# ---------------------------------------------------------------------------

def check_M2_collapse(d, *, omit_swap=False):
    n, m, M1, M2, A, B, C, D, all_states, modes, state_E = build_shell_crossing(d, 2, 2)
    assert n == m == comb(d, 2)
    assert len(M1) == comb(d, 2) + comb(d, 4) + d * d and len(M2) == comb(d, 2) + 1
    e4 = [p for p, si in enumerate(M1) if state_E[si] == 4]
    assert len(e4) == comb(d, 4) + d * d
    mode_map = {ma: idx for idx, ma in enumerate(modes)}
    pos4 = {all_states[M1[p]]: k for k, p in enumerate(e4)}
    pi = list(range(len(e4)))
    if not omit_swap:
        for a in range(d):
            for b in range(a + 1, d):
                x = pos4[(mode_map[(0, b)], mode_map[(1, a)])]
                y = pos4[(mode_map[(0, a)], mode_map[(1, b)])]
                pi[x], pi[y] = y, x
    assert all(pi[pi[k]] == k for k in range(len(pi)))
    A_red = [A[e4[pi[k]]] for k in range(len(e4))]
    B_red = [B[e4[k]] for k in range(len(e4))]
    for fam in (A_red, B_red, C, D):
        for mat in fam:
            for row in mat:
                assert all(v in (-1, 0, 1) for v in row)
    nnzA = nnzB = nnzC = nnzD = 0
    for i in range(n):
        for j in range(m):
            ra = sum(1 for k in range(len(A_red)) if A_red[k][i][j])
            rb = sum(1 for k in range(len(B_red)) if B_red[k][i][j])
            assert ra == rb == (2 if i == j else 1)
            nnzA += ra
            nnzB += rb
            nnzC += sum(1 for k in range(len(C)) if C[k][i][j])
            nnzD += sum(1 for k in range(len(D)) if D[k][i][j])
    assert nnzA == nnzB == n * n + n and nnzC == nnzD == n * (2 * d - 3)
    assert_crossing(n, m, A_red, B_red, C, D)
    assert_hurwitz(n, m, A_red, B_red, C, D)
    return n, len(A_red) + len(C)


# ---------------------------------------------------------------------------
# Theorem 3(1): exact 4-wire fusion
# ---------------------------------------------------------------------------

def check_4wire(d0, M0, d1, M1):
    n0, m0, _, _, A0, B0, C0, D0, _, _, _ = build_shell_crossing(d0, M0, M0)
    assert n0 == m0
    R1 = max(len(A0), len(C0))
    z0 = [[0] * n0 for _ in range(n0)]
    A0, B0 = A0 + [z0] * (R1 - len(A0)), B0 + [z0] * (R1 - len(B0))
    C0, D0 = C0 + [z0] * (R1 - len(C0)), D0 + [z0] * (R1 - len(D0))
    n1, _, _, _, A1, B1, C1, D1, _, _, _ = build_shell_crossing(d1, M1, M1)
    assert n1 >= R1
    R2 = max(len(A1), len(C1))
    z1 = [[0] * n1 for _ in range(n1)]
    A1, B1 = A1 + [z1] * (R2 - len(A1)), B1 + [z1] * (R2 - len(B1))
    C1, D1 = C1 + [z1] * (R2 - len(C1)), D1 + [z1] * (R2 - len(D1))
    child = [(True, True), (True, False)]
    masks, Ltab, Rtab = [], [], []
    for cL in (0, 1):
        FL_L, FL_R = (A0, B0) if cL == 0 else (C0, D0)
        for cR in (0, 1):
            FR_L, FR_R = (A0, B0) if cR == 0 else (C0, D0)
            for orient in (0, 1):
                mR = child[cR] if orient == 0 else (not child[cR][0], not child[cR][1])
                mask = child[cL] + mR
                assert mask[0] is True
                masks.append(mask)
                PL, PR = (A1, B1) if orient == 0 else (C1, D1)
                FRL, FRR = (FR_L, FR_R) if orient == 0 else (FR_R, FR_L)
                La, Ra = [], []
                for s in range(R2):
                    TL = [[[sum(FL_L[u][a0][a1] * PL[s][u][v] for u in range(R1))
                            for a1 in range(n0)] for a0 in range(n0)] for v in range(R1)]
                    TR = [[[sum(FL_R[u][a0][a1] * PR[s][u][v] for u in range(R1))
                            for a1 in range(n0)] for a0 in range(n0)] for v in range(R1)]
                    Ls, Rs = {}, {}
                    for a in product(range(n0), repeat=4):
                        vl = sum(TL[v][a[0]][a[1]] * FRL[v][a[2]][a[3]] for v in range(R1))
                        vr = sum(TR[v][a[0]][a[1]] * FRR[v][a[2]][a[3]] for v in range(R1))
                        if vl:
                            Ls[a] = vl
                        if vr:
                            Rs[a] = vr
                    La.append(Ls)
                    Ra.append(Rs)
                Ltab.append(La)
                Rtab.append(Ra)
    assert len(set(masks)) == 8
    tuples = list(product(range(n0), repeat=4))
    for x in tuples:
        for y in tuples:
            tot = 0
            for lay in range(8):
                mk = masks[lay]
                zL = tuple(x[i] if mk[i] else y[i] for i in range(4))
                zR = tuple(y[i] if mk[i] else x[i] for i in range(4))
                for s in range(R2):
                    lv = Ltab[lay][s].get(zL, 0)
                    if lv:
                        tot += lv * Rtab[lay][s].get(zR, 0)
            assert tot == (1 if x == y else 0)
    return n0, R1, R2, len(tuples) ** 2


def fusion_level_ours(R, dmax=80):
    """Least next rank B_even^(d)(2M) - 1 over d <= dmax, M least with q_o^(d)(M) >= R."""
    best = None
    for d in range(1, dmax + 1):
        M, c = least_M(d, R)
        if (d, M) == (1, 1):
            continue
        Be = even_cumulative(c, 2 * M)
        nxt = max(Be[2 * M] - 1, Be[2 * M - 2])
        if best is None or nxt < best[0]:
            best = (nxt, d, M)
    return best


# ---------------------------------------------------------------------------

THM1_CASES = [(1, 3, 3), (1, 4, 4), (1, 5, 2), (2, 1, 1), (2, 2, 0), (2, 2, 2), (2, 3, 2),
              (2, 3, 3), (2, 4, 2), (2, 4, 4), (2, 5, 1), (3, 1, 1), (3, 2, 0), (3, 2, 2),
              (3, 3, 1), (3, 3, 2), (3, 3, 3), (4, 2, 2), (4, 1, 2), (3, 1, 3)]


def run_full():
    for d, M, V in THM1_CASES:
        n, m, M1, M2, A, B, C, D, _, _, _ = build_shell_crossing(d, M, V)
        q = q_d(d, V + M)
        par = (V + M) % 2
        e1 = sum(q[u] for u in range(max(0, V - M + 2), V + M + 1) if u % 2 == par)
        e2 = sum(q[u] for u in range(max(0, V - M), V + M - 1) if u % 2 == par)
        assert (n, m) == (q[M], q[V]) and (len(M1), len(M2)) == (e1, e2)
        assert_crossing(n, m, A, B, C, D)
        assert_hurwitz(n, m, A, B, C, D)
    print("Theorem 1: identity (1.1) over Z and the sum-of-squares identity hold for all %d "
          "parameter triples (d, M, V); window sizes match (2.2)." % len(THM1_CASES))

    rows = []
    for d in range(2, 8):
        N, P = check_M2_collapse(d)
        assert P == comb(d, 4) + d * d + comb(d, 2) + 1
        rows.append("d=%d:N=%d,P=%d" % (d, N, P))
    for d in range(2, 40):
        N = comb(d, 2)
        P = comb(d, 4) + d * d + comb(d, 2) + 1
        assert (N * N > 6 * P) == (d >= 12)
    print("Theorem 4: ternary entries, row counts 1/2, nnz N^2+N and N(2d-3), identity (1.1) "
          "for d = 2..7 (" + " ".join(rows) + "); N^2 > 6P exactly for d >= 12 on 2 <= d < 40.")

    a = check_4wire(2, 1, 2, 1)
    b = check_4wire(3, 1, 3, 1)
    assert a == (2, 1, 1, 256) and b == (3, 3, 3, 6561)
    print("Theorem 3(1): 4-wire identity with 8 distinct cuts holds over Z for all 256 (n=2) "
          "and 6561 (n=3) pairs.")

    print("Table 1 (log2 of each bound):")
    for bits in (16, 32, 64):
        N = 1 << bits
        P, d, M = best_over_d(N, "P")
        Ps, ds, Ms = best_over_d(N, "split")
        Ds, dD, MD = best_over_d(N, "D")
        h, Pp, Sp = single_species(N)
        assert P < Ps < Ds and P < Pp
        print("  N=2^%d: this paper P %s, SOS %s (d=%d, M=%d); single species P %s, SOS %s "
              "(h=%d); two-cut split %s (d=%d, M=%d); geometric-mean sum %s (d=%d, M=%d)"
              % (bits, log2_3(P), log2_3(2 * P), d, M, log2_3(Pp), log2_3(Sp), h,
                 log2_3(Ps), ds, Ms, log2_3(Ds), dD, MD))
        if bits == 64:
            assert (d, M) == (39, 37) and h == 803
            assert Sp > 171 * (2 * P) and Sp < 172 * (2 * P)
            assert 100 * Ps > 156 * P and 10 * Ds > 146 * P
            c1 = q_d(1, 2 * 1591)
            cum = 8 * 913 * sum(c1[:2 * 1591 + 1])
            print("  N=2^64: cumulative single-species count 8*913*Q(1591) = 2^%s; ratios: "
                  "single-species SOS / this paper SOS = %s, two-cut split / this paper P = %s"
                  % (log2_3(cum), ratio1(Sp, 2 * P), ratio2(Ps, P)))

    print("Table 2 (log2 of per-cut rank from n = 2^16):")
    R_ours = R_pok = 1 << 16
    for r in (1, 2, 3):
        R_ours, d, M = fusion_level_ours(R_ours)
        h, _, _ = single_species(R_pok)
        R_pok = sum(q_d(1, 4 * h)[:4 * h + 1])
        print("  D=%d: single species %s (h=%d); this paper %s (d=%d, M=%d); ratio %s"
              % (2 ** r, log2_3(R_pok), h, log2_3(R_ours), d, M, ratio1(R_pok, R_ours)))
    print("[EXACT_VERIFICATION_OK]")


def run_base():
    n, m, M1, M2, A, B, C, D, _, _, _ = build_shell_crossing(2, 1, 1)
    assert (n, m, len(M1), len(M2)) == (2, 2, 1, 1)
    assert_crossing(n, m, A, B, C, D)
    n, m, M1, M2, A, B, C, D, _, _, _ = build_shell_crossing(3, 1, 1)
    assert (n, m, len(M1), len(M2)) == (3, 3, 3, 1)
    assert_crossing(n, m, A, B, C, D)
    n, m, M1, M2, A, B, C, D, _, _, _ = build_shell_crossing(4, 1, 2)
    assert (n, m) == (4, 6) and len(M2) == 4
    live = sum(1 for s in range(len(A)) if any(A[s][i][j] for i in range(n) for j in range(m))
               and any(B[s][i][j] for i in range(n) for j in range(m)))
    assert live == 4
    assert_crossing(n, m, A, B, C, D)
    h, P, S = single_species(1 << 64)
    assert h == 803 and log2_3(S) == "102.459"
    print("[BASE_CONTROL_OK] P(2) <= 2 and P(3) <= 4 at M = 1; P(4, 6) <= 8 (exterior algebra); "
          "single-species SOS at N = 2^64 has log2 = 102.459 with h = 803, as published.")


def run_mutations():
    caught = 0
    trials = [
        ("sign of the coefficients mu flipped",
         lambda: assert_crossing(*_pick(build_shell_crossing(2, 2, 2, flip_mark_sign=True)))),
        ("top intermediate shell of Cut 1 dropped",
         lambda: assert_crossing(*_pick(build_shell_crossing(3, 2, 2, drop_top_shell=True)))),
        ("involution omitted in the M = 2 collapse",
         lambda: check_M2_collapse(4, omit_swap=True)),
        ("capacity q_o^(39)(36) >= 2^64 claimed",
         lambda: _assert(q_d(39, 74)[36] >= (1 << 64))),
    ]
    for name, fn in trials:
        try:
            fn()
            print("NOT CAUGHT: " + name)
        except AssertionError:
            caught += 1
            print("rejected: " + name)
    assert caught == len(trials), "a mutation was not caught"
    print("[ALL_MUTATIONS_CAUGHT] %d/%d" % (caught, len(trials)))


def _pick(t):
    n, m, _, _, A, B, C, D = t[:8]
    return n, m, A, B, C, D


def _assert(cond):
    assert cond


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", action="store_true")
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.base:
        run_base()
    elif args.mutate:
        run_mutations()
    else:
        run_full()


if __name__ == "__main__":
    main()
