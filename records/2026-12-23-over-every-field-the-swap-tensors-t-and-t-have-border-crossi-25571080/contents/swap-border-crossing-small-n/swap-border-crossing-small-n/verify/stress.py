#!/usr/bin/env python3
"""
Independent stress file for the paper
  "Over every field, the 6 x 6 and 9 x 9 swap tensors have border crossing rank
   at most 12 and 24 (computer-assisted)".

Shares no code with check.py (it does not import it) and uses no floating point.
Refuses to run under python -O. It recomputes the finite claims by other routes:
  1. Matrix-free evaluation of each identity on all N^2 basis vectors e_a (x) e_b over
     Z[eps] and over F_p[eps], p in {2, 3, 5, 7} (Theorem 1, Corollaries 2.1 and 2.2),
     from factor lists transcribed separately from the paper.
  2. The 120-term Leibniz determinant and the adjugate over Q[t] for Corollary 2.3
     (no Gauss-Jordan elimination), then the full (3, 11) identity modulo t^6.
  3. An unpruned top-down recursion for D(n, m; r) over all pairs (k_A, k_B), checked against
     all 40 cells of Table 3; Euler coefficients by polynomial multiplication; a determinant
     identity for degrees of determinantal loci; the polynomial inequality of Theorem 3(b)(ii).
  4. Theorem 4: exact Gaussian-elimination rank at 20 rational points for each
     n in {5, 6, 7, 8, 9}, and the failure of the syzygy at the pair (111, 221).
  5. Mutation tests: seven corrupted inputs, each of which must be rejected.
  6. The python -O refusal of check.py and of this file.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import itertools
import math
import os
import subprocess
import sys
from fractions import Fraction

F = Fraction


# =============================================================================
# Sparse polynomial algebra over Q[t] (dict: degree -> Fraction)
# =============================================================================

def sp_clean(p, max_deg=None):
    out = {}
    for k, v in p.items():
        if v != 0 and (max_deg is None or k <= max_deg):
            out[k] = F(v)
    return out


def sp_add(a, b, max_deg=None):
    out = dict(a)
    for k, v in b.items():
        if max_deg is not None and k > max_deg:
            continue
        nv = out.get(k, F(0)) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def sp_sub(a, b, max_deg=None):
    return sp_add(a, {k: -v for k, v in b.items()}, max_deg)


def sp_mul(a, b, max_deg=None):
    out = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = ka + kb
            if max_deg is not None and k > max_deg:
                continue
            out[k] = out.get(k, F(0)) + va * vb
    return sp_clean(out, max_deg)


def sp_shift(a, s, max_deg=None):
    return sp_clean({k + s: v for k, v in a.items()}, max_deg)


# =============================================================================
# Matrix-free operator check over Z[eps] and F_p[eps]
# =============================================================================

def check_operator_deg1(N, kron_terms, rank1_terms, primes=(2, 3, 5, 7)):
    """
    kron_terms: list of (A_dict, B_dict) where A_dict maps (r, c) -> (c0, c1) ints
    rank1_terms: list of (u_dict, v_dict) where u_dict maps idx -> (c0, c1) ints
    Evaluates the operator on every basis vector e_j (x) e_l and checks exact
    equality to 0 + eps * (e_l (x) e_j) over Z[eps] AND over F_p[eps].
    """
    # Pre-index by column for fast matrix-free evaluation
    A_by_col = []
    B_by_col = []
    for A, B in kron_terms:
        ac = [[] for _ in range(N)]
        bc = [[] for _ in range(N)]
        for (i, j), val in A.items():
            ac[j].append((i, val[0], val[1]))
        for (p, q), val in B.items():
            bc[q].append((p, val[0], val[1]))
        A_by_col.append(ac)
        B_by_col.append(bc)

    U_items = [list(u.items()) for u, _ in rank1_terms]

    for j in range(N):
        for l in range(N):
            col_idx = j * N + l
            out0 = {}
            out1 = {}
            for k in range(len(kron_terms)):
                ac = A_by_col[k][j]
                bc = B_by_col[k][l]
                if not ac or not bc:
                    continue
                for i, a0, a1 in ac:
                    base = i * N
                    for p, b0, b1 in bc:
                        idx = base + p
                        c0 = a0 * b0
                        c1 = a0 * b1 + a1 * b0
                        if c0:
                            out0[idx] = out0.get(idx, 0) + c0
                        if c1:
                            out1[idx] = out1.get(idx, 0) + c1
            for h, (_, vd) in enumerate(rank1_terms):
                if col_idx not in vd:
                    continue
                v0, v1 = vd[col_idx]
                for idx, (u0, u1) in U_items[h]:
                    c0 = u0 * v0
                    c1 = u0 * v1 + u1 * v0
                    if c0:
                        out0[idx] = out0.get(idx, 0) + c0
                    if c1:
                        out1[idx] = out1.get(idx, 0) + c1

            # Check Z[eps] and F_p[eps]
            target_idx = l * N + j
            for idx, v in out0.items():
                assert v == 0, f"Z[eps^0] nonzero at col ({j},{l}) row {idx}: {v}"
            for idx in set(out1.keys()) | {target_idx}:
                got = out1.get(idx, 0)
                want = 1 if idx == target_idx else 0
                assert got == want, f"Z[eps^1] mismatch at col ({j},{l}) row {idx}: {got} != {want}"
                for p in primes:
                    assert (got % p) == (want % p)


def stress_theorem_1(mutate=False):
    # Independently assemble sparse (c0, c1) dictionaries for Theorem 1 (N=6, (6,6))
    J2 = {(0, 1): 1, (1, 0): -1}
    kron_terms = []
    # 4 constant channels indexed by (r0, c0) in {0,1}^2
    for r0 in range(2):
        for c0 in range(2):
            A, B = {}, {}
            # W-block (indices 4, 5): N = E_{r0, c0}
            A[(4 + r0, 4 + c0)] = (0, 1)
            B[(4 + c0, 4 + r0)] = (1, 0)
            # U-block (indices 0.3): J2 (x) (J2 N^T J2)
            # (J2 E_{c0, r0} J2)_{a, b} = J2[a, c0] * J2[r0, b]
            for j1, j2 in [(0, 1), (1, 0)]:
                sgn_j = J2[(j1, j2)]
                for a in range(2):
                    if (a, c0) not in J2:
                        continue
                    for b in range(2):
                        if (r0, b) not in J2:
                            continue
                        val = sgn_j * J2[(a, c0)] * J2[(r0, b)]
                        row = 2 * j1 + a
                        col = 2 * j2 + b
                        A[(row, col)] = (0, val)
                        B[(col, row)] = (val, 0)
            kron_terms.append((A, B))

    # 2 diverging channels (a = 0, 1)
    for a in range(2):
        A, B = {}, {}
        for r in range(2):
            A[(2 * a + r, 4 + r)] = (1, 0)
            A[(4 + r, 2 * a + r)] = (0, 1)
            B[(2 * a + r, 4 + r)] = (1, 0)
            B[(4 + r, 2 * a + r)] = (0, 1)
        kron_terms.append((A, B))

    rank1_terms = []
    # 4 Sector-1 terms
    for r in range(2):
        for s in range(2):
            u = {r * 6 + s: (1, 0), (2 + r) * 6 + (2 + s): (1, 0)}
            v = {(4 + r) * 6 + (4 + s): (-1, 0), s * 6 + r: (0, 1), (2 + s) * 6 + (2 + r): (0, 1)}
            rank1_terms.append((u, v))
    # 2 Sector-2 terms
    for t in range(2):
        u, v = {}, {}
        for (r, w), sgn in [((0, 1), 1), ((1, 0), -1)]:
            u[(2 * t + r) * 6 + (4 + w)] = (0, sgn)
            b = 1 - t
            u[(4 + w) * 6 + (2 * b + r)] = (0, -J2[(b, t)] * sgn)
        for (wp, s), sgn in [((0, 1), 1), ((1, 0), -1)]:
            v[(4 + wp) * 6 + (2 * t + s)] = (-sgn, 0)
            d = 1 - t
            v[(2 * d + s) * 6 + (4 + wp)] = (-J2[(t, d)] * sgn, 0)
        rank1_terms.append((u, v))

    if mutate:
        # flip the sign of one coefficient of the first Sector-2 vector v_4
        u, v = rank1_terms[4]
        key = sorted(v)[0]
        c0, c1 = v[key]
        v[key] = (-c0, -c1)
    check_operator_deg1(6, kron_terms, rank1_terms)


def stress_corollary_2A_and_2B(mutate=None):
    # Corollary 2.1: N = 9 (8, 16) via matrix-free operator evaluation over Z[eps] & F_2,F_3,F_5,F_7
    specs8 = [
        [(0, 7, 1), (1, 2, -1), (4, 5, -1), (6, 4, 1)],
        [(2, 1, -1), (3, 0, 1), (5, 3, -1), (7, 6, 1)],
        [(0, 0, 1), (1, 1, 1), (5, 5, -1), (7, 4, 1)],
        [(0, 3, 1), (3, 5, -1), (6, 1, -1), (7, 2, -1)],
        [(0, 6, 1), (3, 4, -1), (4, 1, -1), (5, 2, -1)],
        [(1, 3, -1), (2, 5, -1), (6, 0, -1), (7, 7, 1)],
        [(1, 6, -1), (2, 4, -1), (4, 0, -1), (5, 7, 1)],
        [(2, 2, 1), (3, 7, 1), (4, 3, -1), (6, 6, 1)],
    ]
    if mutate == "design":
        # flip the sign of one entry of a_2 in the transcribed design
        i0, j0, s0 = specs8[2][0]
        specs8[2][0] = (i0, j0, -s0)
    # Build K = a_0 + a_1 as permutation map i -> (j, sgn)
    K_map = {}
    for sp in specs8[:2]:
        for i, j, s in sp:
            assert i not in K_map
            K_map[i] = (j, s)
    assert len(K_map) == 8 and len({j for j, _ in K_map.values()}) == 8
    # Since K is signed permutation, K_inv[j, i] = s when K[i, j] = s
    kron_terms = []
    for idx, sp in enumerate(specs8):
        A, B = {}, {}
        if idx in (0, 1):
            for i, j, s in sp:
                A[(i, j)] = (s, 0)
                B[(j, i)] = (0, s)
            B[(8, 8)] = (1, 0)
            if idx == 0:
                A[(8, 8)] = (0, 1)
        else:
            for i, j, s in sp:
                A[(i, j)] = (0, s)
                B[(j, i)] = (s, 0)
        kron_terms.append((A, B))

    # Build 8 cliques of N=8 directly from union-find on rem8 * SWAP_8 off-diagonal edges
    # Map each unit (i, j) to edges generated by sum_k a_k E_{i,j}^T a_k
    adj = {}
    occ = set()
    for sp in specs8:
        for i, j, s in sp:
            occ.add((i, j))
        for (i1, j1, s1) in sp:
            for (i2, j2, s2) in sp:
                if (i1, j1) != (i2, j2):
                    # Term a_k E_{j1, i2} a_k -> (i1, j2) with sign s1*s2
                    u_node = (i1, j2)
                    v_node = (i2, j1)
                    adj.setdefault(u_node, []).append((v_node, -s1 * s2))
    cliques = []
    visited = set()
    for i in range(8):
        for j in range(8):
            if (i, j) in occ or (i, j) in visited:
                continue
            # BFS sign assignment
            comp = {(i, j): 1}
            stack = [(i, j)]
            visited.add((i, j))
            while stack:
                cur = stack.pop()
                for nxt, sgn in adj.get(cur, []):
                    if nxt not in visited:
                        visited.add(nxt)
                        comp[nxt] = comp[cur] * sgn
                        stack.append(nxt)
                    else:
                        assert comp[nxt] == comp[cur] * sgn
            cliques.append(comp)
    assert len(cliques) == 8 and all(len(c) == 4 for c in cliques)

    rank1_terms = []
    for comp in cliques:
        # (E_8 * SWAP_8) = sum w w^T -> E_8 = sum w (SWAP_8 w)^T
        u, v = {}, {}
        for (i, j), sgn in comp.items():
            u[i * 9 + j] = (0, sgn)
            v[j * 9 + i] = (sgn, 0)
        rank1_terms.append((u, v))
    # 8 cross-block terms
    for m in range(8):
        u, v = {}, {}
        # Find row i with K[i, m] != 0
        for i, (j, s) in K_map.items():
            if j == m:
                u[i * 9 + 8] = (-s, 0)
                v[8 * 9 + i] = (0, -s)
        u[8 * 9 + m] = (0, 1)
        v[m * 9 + 8] = (1, 0)
        rank1_terms.append((u, v))
    assert len(kron_terms) == 8 and len(rank1_terms) == 16
    check_operator_deg1(9, kron_terms, rank1_terms)
    if mutate == "design":
        return

    # Corollary 2.2: so(2m) for m = 1, 2, 3, 4 (N = 3, 5, 7, 9)
    for m in (1, 2, 3, 4):
        p = 2 * m
        N = p + 1
        if mutate == "so2m" and m != 3:
            continue
        kron_t = []
        first_S = True
        for a in range(p):
            for b in range(a + 1, p):
                in_S = (a % 2 == 0 and b == a + 1)
                A, B = {}, {}
                if in_S:
                    A[(a, b)] = (1, 0)
                    A[(b, a)] = (-1, 0)
                    B[(a, b)] = (0, -1)
                    B[(b, a)] = (0, 1)
                    B[(p, p)] = (1, 0)
                    if first_S:
                        A[(p, p)] = (0, 1)
                        first_S = False
                else:
                    A[(a, b)] = (0, 1)
                    A[(b, a)] = (0, -1)
                    B[(a, b)] = (-1, 0)
                    B[(b, a)] = (1, 0)
                kron_t.append((A, B))
        r1_t = []
        # Lifted omega_p omega_p^T
        u_om = {i * N + i: (0, 1) for i in range(p)}
        v_om = {i * N + i: (1, 0) for i in range(p)}
        r1_t.append((u_om, v_om))
        # p cross-block terms for K = J_{2m}, K^{-1} = J_{2m}^T
        for col in range(p):
            u, v = {}, {}
            row = col + 1 if col % 2 == 0 else col - 1
            sgn = -1 if col % 2 == 0 else 1  # J[row, col]
            u[row * N + p] = (-sgn, 0)
            u[p * N + col] = (0, 1)
            v[col * N + p] = (1, 0)
            v[p * N + row] = (0, -sgn)  # -K_inv[col, row] = -J[row, col]
            if mutate == "so2m" and col == 0:
                v[p * N + row] = (0, sgn)  # wrong sign of the inverse entry
            r1_t.append((u, v))
        check_operator_deg1(N, kron_t, r1_t)


def stress_corollary_2C_leibniz(mutate=False):
    """
    Independently compute det(K(t)) and adj(K(t)) via exact 5! = 120 permutation Leibniz expansion
    over Q[t] (zero Gauss-Jordan!), verify det(K(t)) == 2 t^6 (t^3 - t^2 + 1)(4 t^3 - 8 t^2 - 1),
    invert the unit factor via geometric series, and verify N=6 (3, 11) degree-5 mod t^6!
    """
    A_raw = [
        {(0, 1): {2: 1}, (1, 2): {2: 1}, (3, 4): {3: 2}, (4, 0): {3: -1}},
        {(0, 0): {2: F(1, 2)}, (1, 1): {1: -1}, (2, 2): {0: -1}, (3, 3): {3: -1}},
        {(0, 4): {1: -1, 3: -2}, (1, 0): {1: 1, 3: -4}, (2, 1): {0: F(1, 2)}, (4, 3): {2: 1, 3: -4}},
    ]
    B_raw = [
        {(0, 4): {0: -1, 2: -4}, (1, 0): {1: 1, 2: 4, 3: -4}, (2, 1): {1: 1}, (4, 3): {0: F(1, 2), 2: -4, 3: 2}},
        {(0, 0): {2: F(1, 2)}, (2, 2): {3: -1}, (3, 3): {0: -1}, (4, 4): {1: 1}},
        {(0, 1): {2: 1}, (1, 2): {3: 2}, (3, 4): {1: 1}, (4, 0): {2: -1}},
    ]
    U_raw = [
        {(1, 4): {2: F(-1, 2)}, (2, 3): {0: -1}, (3, 2): {3: 1}},
        {(0, 0): {1: -1}, (1, 4): {1: -1, 2: F(-1, 4)}, (3, 2): {3: 2}, (4, 1): {2: -1, 3: 4}},
        {(1, 0): {2: 1}, (2, 4): {1: 1}, (4, 2): {3: 1}},
        {(0, 2): {1: 1, 2: -1, 3: -4}, (1, 1): {1: -1, 2: -4, 3: 4}, (2, 0): {0: F(1, 2), 2: -4}},
        {(0, 3): {2: F(-1, 2)}, (3, 0): {3: -1}, (4, 4): {3: F(-1, 2)}},
        {(0, 4): {1: F(-1, 2)}, (1, 3): {0: -1}, (3, 1): {2: 1, 3: 4}},
    ]
    V_raw = [
        {(1, 4): {1: F(1, 2)}, (2, 3): {0: 1}, (3, 2): {3: -1}},
        {(0, 0): {2: -1}, (1, 4): {1: -1}, (4, 1): {2: -1}},
        {(1, 0): {1: F(1, 2), 3: 4}, (2, 4): {0: 1}, (4, 2): {2: 1, 3: 2}},
        {(0, 2): {3: 2}, (1, 1): {2: -1}, (2, 0): {2: 1}},
        {(0, 3): {0: -1, 2: -4, 3: -4}, (3, 0): {1: -2, 2: -3, 3: -4}, (4, 4): {0: -2, 2: 2, 3: 4}},
        {(0, 4): {2: 1}, (1, 3): {1: 1}, (3, 1): {3: -1}},
    ]

    K = [[{} for _ in range(5)] for _ in range(5)]
    for nu in range(3):
        for (r, c), d in B_raw[nu].items():
            K[r][c] = sp_add(K[r][c], sp_clean(d))

    def perm_sign(p):
        inv = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
        return -1 if (inv & 1) else 1

    def det_leibniz(M):
        n = len(M)
        total = {}
        for p in itertools.permutations(range(n)):
            prod = {0: F(perm_sign(p))}
            for i in range(n):
                if not M[i][p[i]]:
                    prod = {}
                    break
                prod = sp_mul(prod, M[i][p[i]])
            if prod:
                total = sp_add(total, prod)
        return total

    detK = det_leibniz(K)
    # Verify exact factorization: 2 t^6 (t^3 - t^2 + 1)(4 t^3 - 8 t^2 - 1)
    f1 = {0: F(1), 2: F(-1), 3: F(1)}
    f2 = {0: F(-1), 2: F(-8), 3: F(4)}
    if mutate:
        f2 = {0: F(-1), 2: F(-8), 3: F(-4)}  # wrong cubic factor
    expected_det = sp_shift(sp_mul({0: F(2)}, sp_mul(f1, f2)), 6)
    assert detK == expected_det, f"Leibniz det mismatch: {detK} != {expected_det}"

    # Compute exact adjugate adj(K)[i][j] = (-1)^(i+j) det(minor(j, i))
    adjK = [[{} for _ in range(5)] for _ in range(5)]
    for i in range(5):
        for j in range(5):
            sub = [[K[r][c] for c in range(5) if c != i] for r in range(5) if r != j]
            dsub = det_leibniz(sub)
            if (i + j) & 1:
                dsub = {k: -v for k, v in dsub.items()}
            adjK[i][j] = dsub

    # detK = -2 t^6 (1 - u(t)) where u(t) = 1 + detK / (2 t^6) has u(0) = 0
    # So (detK)^{-1} = (-1/2) t^{-6} * sum_{m=0}^6 u(t)^m  (mod t^1)
    unit_part = {k - 6: v / F(-2) for k, v in detK.items()}
    assert unit_part[0] == F(1)
    u_poly = {k: -v for k, v in unit_part.items() if k > 0}
    inv_unit = {0: F(1)}
    u_pow = {0: F(1)}
    for _ in range(1, 8):
        u_pow = sp_mul(u_pow, u_poly, max_deg=7)
        inv_unit = sp_add(inv_unit, u_pow, max_deg=7)
    # Check unit_part * inv_unit == 1 mod t^8
    assert sp_mul(unit_part, inv_unit, max_deg=7) == {0: F(1)}

    # Q(t) = trunc_{t^5}(-t^5 K^{-1}) = trunc_{t^5}( (1/2) t^{-1} adj(K) * inv_unit )
    Q = [[{} for _ in range(5)] for _ in range(5)]
    for i in range(5):
        for j in range(5):
            prod = sp_mul(adjK[i][j], inv_unit, max_deg=7)
            for k, v in prod.items():
                assert k >= 2, f"Pole order exceeded 4 at ({i},{j}) deg {k}"
                if k - 1 <= 5:
                    Q[i][j][k - 1] = v / F(2)
            Q[i][j] = sp_clean(Q[i][j], max_deg=5)

    # Assemble N = 6 (3, 11) sparse polynomials and verify mod t^6
    A6 = [[{} for _ in range(6)] for _ in range(3)]
    B6 = [[{} for _ in range(6)] for _ in range(3)]
    # Store as dict (i, j) -> poly
    A6d = [{} for _ in range(3)]
    B6d = [{} for _ in range(3)]
    for nu in range(3):
        for (i, j), d in A_raw[nu].items():
            A6d[nu][(i, j)] = sp_shift(sp_clean(d), 2, 5)
        A6d[nu][(5, 5)] = {0: F(1)}
        for (i, j), d in B_raw[nu].items():
            B6d[nu][(i, j)] = sp_clean(d, 5)
        if nu == 0:
            B6d[nu][(5, 5)] = {5: F(1)}

    U6d = [{} for _ in range(11)]
    V6d = [{} for _ in range(11)]
    for h in range(6):
        for (i, k), d in U_raw[h].items():
            U6d[h][i * 6 + k] = sp_shift(sp_clean(d), 2, 5)
        for (j, l), d in V_raw[h].items():
            V6d[h][j * 6 + l] = sp_clean(d, 5)
    for m in range(5):
        for i in range(5):
            if Q[i][m]:
                U6d[6 + m][i * 6 + 5] = Q[i][m]
        U6d[6 + m][5 * 6 + m] = {0: F(1)}
        V6d[6 + m][m * 6 + 5] = {5: F(1)}
        for j in range(5):
            if K[m][j]:
                V6d[6 + m][5 * 6 + j] = {deg: -val for deg, val in K[m][j].items() if deg <= 5}

    # Check all 1296 entries mod t^6
    for i in range(6):
        for k in range(6):
            row = i * 6 + k
            for j in range(6):
                for l in range(6):
                    col = j * 6 + l
                    acc = {}
                    for nu in range(3):
                        if (i, j) in A6d[nu] and (k, l) in B6d[nu]:
                            acc = sp_add(acc, sp_mul(A6d[nu][(i, j)], B6d[nu][(k, l)], 5), 5)
                    for h in range(11):
                        if row in U6d[h] and col in V6d[h]:
                            acc = sp_add(acc, sp_mul(U6d[h][row], V6d[h][col], 5), 5)
                    want = {5: F(1)} if (i == l and k == j) else {}
                    assert acc == want, f"Stress Corollary 2.3 mismatch at ({i},{k}),({j},{l}): {acc} != {want}"


# =============================================================================
# Independent stress checks for Theorem 3 (recursive DP + Porteous Giambelli dets)
# =============================================================================

def det_frac(M):
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] for i in range(n)]
    det = F(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return F(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            fac = A[r][col] / pv
            for c in range(col + 1, n):
                A[r][c] -= fac * A[col][c]
    return det


def stress_theorem_3(mutate=False):
    # 1. Verify Porteous Giambelli determinant formula for all 1<=r<=6, 1<=m<=9, 0<=k<=min(r,m)
    for r in range(1, 7):
        for m in range(1, 10):
            for k in range(0, min(r, m) + 1):
                p, q = r - k, m - k
                if p == 0:
                    continue
                mat = [[math.comb(m, q + j - i) if 0 <= q + j - i <= m else 0
                        for j in range(p)] for i in range(p)]
                d_val = det_frac(mat)
                prod = F(1)
                for i in range(1, p + 1):
                    for j in range(1, q + 1):
                        prod *= F(k + i + j - 1, i + j - 1)
                assert d_val == prod and d_val > 0

    # 2. Independent top-down memoized recursion for DP records
    def c_coeff(r, s, t):
        # Compute by polynomial multiplication directly (independent of binomial sum.)
        poly = [1]
        for _ in range(r):
            poly = [poly[i] - (poly[i - 1] if i > 0 else 0) for i in range(len(poly))] + [-poly[-1]]
        for _ in range(s):
            poly = [poly[i] + (poly[i - 1] if i > 0 else 0) for i in range(len(poly))] + [poly[-1]]
        return poly[t] if 0 <= t < len(poly) else 0

    memo = {}
    def rec(n, m, r):
        if n <= 0 or m <= 0:
            return 0
        if (n, m, r) in memo:
            return memo[(n, m, r)]
        best = max(0, n + m - 2 - r)
        st = n + m - 2 - r
        if st >= 0 and c_coeff(r, st, m - 1) != 0:
            best = max(best, st + 1)
        for kA in range(min(r, m) + 1):
            for kB in range(min(r, m) + 1):
                if (r - kA) * (m - kA) + (r - kB) * (m - kB) <= n - 1:
                    best = max(best, (m - min(kA, kB)) + rec(n - 1, m - kA - kB, r))
        for kA in range(min(r, n) + 1):
            for kB in range(min(r, n) + 1):
                if (r - kA) * (n - kA) + (r - kB) * (n - kB) <= m - 1:
                    best = max(best, (n - min(kA, kB)) + rec(n - kA - kB, m - 1, r))
        memo[(n, m, r)] = best
        return best

    # Verify ALL 40 cells of Table 3 (r = 1.4, N = 3.12) by independent top-down recursion
    table3 = {
        1: [3, 6, 10, 15, 21, 28, 36, 45, 55, 66],
        2: [3, 5, 7, 10, 13, 16, 20, 25, 30, 35],
        3: [1, 3, 5, 7, 9, 12, 15, 18, 21, 25],
        4: [1, 3, 5, 7, 9, 11, 13, 15, 17, 20],
    }
    if mutate:
        table3[3][6] = 16  # claim D(9, 9; 3) = 16 instead of 15
    for r, want in table3.items():
        got = [rec(N, N, r) for N in range(3, 13)]
        assert got == want, f"Stress Table 3 mismatch at r={r}: {got} != {want}"
    assert c_coeff(3, 5, 2) == -2 and c_coeff(5, 11, 4) == -50 and c_coeff(7, 17, 6) == -350

    # 3. Verify closed-form polynomial dominance (4r-3)(r+2)^2 - 8(4r^2-2r-1) = 4r^3 - 19r^2 + 20r - 4 > 0 for all r >= 4
    for r in range(4, 200):
        lhs = (4 * r - 3) * (r + 2) ** 2 - 8 * (4 * r * r - 2 * r - 1)
        rhs = 4 * r**3 - 19 * r**2 + 20 * r - 4
        assert lhs == rhs and lhs > 0


# =============================================================================
# Independent stress check for Theorem 4 (exact Gaussian rank over 20 trials + sharpness)
# =============================================================================

def rank_frac(M):
    m, n = len(M), len(M[0])
    A = [[F(M[i][j]) for j in range(n)] for i in range(m)]
    r = 0
    for col in range(n):
        piv = next((row for row in range(r, m) if A[row][col] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][col]
        for c in range(col, n):
            A[r][c] /= pv
        for row in range(r + 1, m):
            fac = A[row][col]
            if fac != 0:
                for c in range(col, n):
                    A[row][c] -= fac * A[r][c]
        r += 1
    return r


def stress_theorem_4(mutate=False):
    # 20 deterministic trials per n in {5, 7, 9} using exact Gaussian rank
    for n in ((5,) if mutate else (5, 6, 7, 8, 9)):
        lam = [2] + [1] * (n - 4) + [0, 0, 0]
        mu = [2] + [1] * (n - 2) + [0]
        assert sum(lam[i] * mu[i] for i in range(n)) == n
        assert sum(1 for i in range(n) if lam[i] + mu[i] < n) == n
        assert all(n - lam[i] - mu[i] >= 3 for i in range(1, n))
        E_pivs = {(i, k) for i in range(n) for k in range(n - lam[i], n)}
        F_pivs = {(i, j) for i in range(n) for j in range(mu[i])}
        Sigma0 = {(i, j, k) for i in range(n) for j in range(n) for k in range(n)
                  if k >= n - lam[i] or j < mu[i]}
        j0, k0 = mu[0] - 1, n - lam[0]
        for seed in range(1, 21):
            eps0 = [[F(0)] * n for _ in range(n)]
            zeta1 = [[F(0)] * n for _ in range(n)]
            for i in range(n):
                for k in range(n):
                    if (i, k) == (0, k0):
                        eps0[i][k] = F(1)
                    elif (i, k) not in E_pivs:
                        eps0[i][k] = F((seed * 7 + i * 13 + k * 19) % 23 - 11, 5)
                for j in range(n):
                    if (i, j) == (0, j0):
                        zeta1[i][j] = F(1)
                    elif (i, j) not in F_pivs:
                        zeta1[i][j] = F((seed * 11 + i * 17 + j * 29) % 19 - 9, 7)
            if mutate:
                zeta1[1][0] = F(1)  # break the pivot normalization of zeta at (1, 0)
            sigma = [[[zeta1[i][j] * eps0[0][k] - zeta1[0][j] * eps0[i][k]
                       for k in range(n)] for j in range(n)] for i in range(n)]
            assert all(sigma[0][j][k] == 0 for j in range(n) for k in range(n))
            assert all(sigma[i][j][k] == 0 for (i, j, k) in Sigma0)
            for i in range(1, n):
                assert rank_frac(sigma[i]) <= 2



def stress_boundary_fiber(expect_leak=True):
    # Boundary sharpness check: at (111, 221), lam_0 == lam_1 == 1 and mu_0 == mu_1 == 2,
    # so naive 2-term syzygy from (0, 1, 4) leaks into Sigma_0 at row 1 (j=1 < mu_1=2 or k=4 >= 5-lam_1=4).
    lam_s, mu_s = (1, 1, 1, 0, 0), (2, 2, 1, 0, 0)
    assert not (lam_s[0] > lam_s[1] and mu_s[0] > mu_s[1])
    # Explicitly confirm leakage on a generic point
    E_p = {(0, 4), (1, 4), (2, 4)}
    F_p = {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}
    eps0 = [[F(1) if (i, k) == (0, 4) else (F(0) if (i, k) in E_p else F(i + 2 * k + 1, 3))
             for k in range(5)] for i in range(5)]
    zeta1 = [[F(1) if (i, j) == (0, 1) else (F(0) if (i, j) in F_p else F(2 * i + j + 1, 5))
              for j in range(5)] for i in range(5)]
    # Check entry (1, 1, 0) which lies in Sigma_0 (since j=1 < mu_1=2):
    leak = zeta1[1][1] * eps0[0][0] - zeta1[0][1] * eps0[1][0]
    if expect_leak:
        assert leak != 0, "Expected leakage on non-isolated fiber (111, 221)"
    else:
        assert leak == 0, "the syzygy leaves Sigma_0 at (111, 221)"


HERE = os.path.dirname(os.path.abspath(__file__))
MUTATIONS = []


def must_fail(label, thunk):
    """A corrupted input must be rejected by an assertion of this file."""
    try:
        thunk()
    except AssertionError:
        MUTATIONS.append(label)
        return
    raise AssertionError(f"mutation accepted: {label}")


def stress_mutations():
    must_fail("Theorem 1: one sign flipped", lambda: stress_theorem_1(mutate=True))
    must_fail("Corollary 2.1: one design entry flipped", lambda: stress_corollary_2A_and_2B(mutate="design"))
    must_fail("Corollary 2.2: wrong inverse entry at m = 3", lambda: stress_corollary_2A_and_2B(mutate="so2m"))
    must_fail("Corollary 2.3: wrong determinant factor", lambda: stress_corollary_2C_leibniz(mutate=True))
    must_fail("Theorem 3: false table entry", lambda: stress_theorem_3(mutate=True))
    must_fail("Theorem 4: broken pivot normalization", lambda: stress_theorem_4(mutate=True))
    must_fail("Theorem 4(a): hypothesis dropped at (111, 221)", lambda: stress_boundary_fiber(expect_leak=False))
    assert len(MUTATIONS) == 7


def stress_opt_refusal():
    for script in ("check.py", "stress.py"):
        res = subprocess.run([sys.executable, "-I", "-O", os.path.join(HERE, script)], capture_output=True, text=True)
        assert res.returncode != 0, f"{script} failed to refuse -O"
        assert "Verification requires assertions" in res.stderr, f"{script}: unexpected -O message"


def main():
    stress_theorem_1()
    stress_corollary_2A_and_2B()
    stress_corollary_2C_leibniz()
    stress_theorem_3()
    stress_theorem_4()
    stress_boundary_fiber()
    stress_mutations()
    stress_opt_refusal()
    print(f"[ALL_STRESS_TESTS_OK] independent recomputation passed; {len(MUTATIONS)} mutations rejected; python -O refused by both programs.")


if __name__ == "__main__":
    main()
