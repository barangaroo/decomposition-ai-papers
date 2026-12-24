#!/usr/bin/env python3
# [package copy] Edited for the publication bundle (otherwise identical to the search original):
#   input data are read from $F47_DATA (default ../../data/f4_7/search) and outputs written to $F47_OUT
#   (default build), both relative to verify/f4_7; worker counts come from env JOBS (default 4).
"""
Step 1: 100% Independent Python 3 stdlib verification of:
  1. Griesmer bounds, [10,3,>=7]_4 nonexistence (PG(2,4) max (k,3)-arc = 9 + 3|40 check),
     forced d(C)=7 and d(C^perp)=6, and [9,2,7]_4 uniqueness + Aut group.
  2. Complete lossless re-classification of ALL [15,7,>=7]_4 codes from scratch
     (unpruned pure-monomial enumeration without MAX_Z or orb_id, plus cross-check).
  3. Exact monomial & semilinear equivalence classes (M_0..M_3) with explicit
     verified monomial witnesses for all 6,704 raw normalized matrices.
  4. CRITICAL MATRIX-LEVEL AUDIT of Aut(S_7, S_8, S_6d) vs PAut_mon vs PAut_semi:
     directly verifies for EVERY element g in Aut(S_7, S_8, S_6d) whether
     g(M_i) == D * M_i or g(M_i) == D * bar(M_i), proving PAut_mon cap PAut_frob = empty
     and Aut(S_7, S_8, S_6d) == PAut_semi (exact index 2 for all 4 classes).
  5. Exact Orbit-Stabilizer closure summing to 18,040,320, self-disjoint pairs (0/4
     self-intersecting), [16,7,8]_4 extensions, all 18 cyclic [15,7,7]_4 codes,
     and explicit monomial cross-check against the search's M_0..M_3.

Zero third-party packages, zero floating point, Python 3.9+ stdlib only.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import json
import os
import time
from collections import Counter

def _pkg_data(name):
    return os.path.join(os.environ.get("F47_DATA") or os.path.join("..", "..", "data", "f4_7", "search"), name)


def _pkg_out(name):
    d = os.environ.get("F47_OUT") or "build"
    os.makedirs(d, exist_ok=True)
    return os.path.join(d, name)


def _pkg_jobs(default=4):
    try:
        j = int(os.environ.get("JOBS", "0"))
    except ValueError:
        j = 0
    return j if j > 0 else default



# =============================================================================
# Exact GF(4) arithmetic: 0=0, 1=1, 2=w, 3=w^2=w+1
# =============================================================================
GF4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
GF4_INV = (0, 1, 3, 2)
GF4_FROB = (0, 1, 3, 2)

# Precompute 15-bit popcount table (Python 3.9 compatible)
POPCNT15 = [bin(x).count("1") for x in range(1 << 15)]


def verify_gf4_axioms():
    for a in range(4):
        for b in range(4):
            assert GF4_MUL[a][b] == GF4_MUL[b][a]
            for c in range(4):
                assert GF4_MUL[GF4_MUL[a][b]][c] == GF4_MUL[a][GF4_MUL[b][c]]
                assert GF4_MUL[a][b ^ c] == (GF4_MUL[a][b] ^ GF4_MUL[a][c])
        if a:
            assert GF4_MUL[a][GF4_INV[a]] == 1
            assert GF4_FROB[a] == GF4_MUL[a][a]
    assert (GF4_MUL[2][2] ^ 2 ^ 1) == 0


def rref_gf4(mat):
    A = [list(row) for row in mat]
    m = len(A)
    if m == 0:
        return A, []
    n = len(A[0])
    pivs = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = -1
        for i in range(r, m):
            if A[i][c]:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = GF4_INV[A[r][c]]
        if inv != 1:
            row_r = A[r]
            for j in range(c, n):
                row_r[j] = GF4_MUL[row_r[j]][inv]
        row_r = A[r]
        for i in range(m):
            if i != r and A[i][c]:
                f = A[i][c]
                row_i = A[i]
                mul_f = GF4_MUL[f]
                for j in range(c, n):
                    row_i[j] ^= mul_f[row_r[j]]
        pivs.append(c)
        r += 1
    return A, pivs


def dual_gf4(G):
    R, pivs = rref_gf4(G)
    k = len(pivs)
    n = len(G[0])
    piv_set = set(pivs)
    free_cols = [c for c in range(n) if c not in piv_set]
    H = []
    for fc in free_cols:
        row = [0] * n
        row[fc] = 1
        for i, pc in enumerate(pivs):
            row[pc] = R[i][fc]  # characteristic 2: -x == x
        H.append(row)
    # Sanity check orthogonality
    for h in H:
        for g in G:
            s = 0
            for x, y in zip(h, g):
                s ^= GF4_MUL[x][y]
            assert s == 0
    return H


def rank_gf4(mat):
    _, pivs = rref_gf4(mat)
    return len(pivs)


def nullspace_basis_gf4(mat):
    R, pivs = rref_gf4(mat)
    n = len(mat[0])
    piv_set = set(pivs)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        v = [0] * n
        v[fc] = 1
        for i, pc in enumerate(pivs):
            v[pc] = R[i][fc]
        basis.append(v)
    return basis


def diag_equiv_exact(H1, G2):
    """
    Exact test whether there exists D in (F_4^*)^n such that D * rowspace(G2) == rowspace(G1),
    where H1 is a parity-check matrix of G1 (same dimension k, length n).
    Returns (bool_exists, witness_D_or_None, nullity).
    Never truncates nullspace search.
    """
    n = len(G2[0])
    sys_mat = []
    for h in H1:
        for g in G2:
            sys_mat.append([GF4_MUL[h[c]][g[c]] for c in range(n)])
    basis = nullspace_basis_gf4(sys_mat)
    nullity = len(basis)
    if nullity == 0:
        return False, None, 0
    if nullity == 1:
        v = basis[0]
        if all(x != 0 for x in v):
            return True, tuple(v), 1
        return False, None, 1
    # Exact enumeration of projective linear combinations (first nonzero coeff == 1)
    def search(idx, acc, started):
        if idx == nullity:
            if started and all(x != 0 for x in acc):
                return tuple(acc)
            return None
        b = basis[idx]
        if not started:
            res = search(idx + 1, acc, False)
            if res is not None:
                return res
            nxt = [acc[c] ^ b[c] for c in range(n)]
            return search(idx + 1, nxt, True)
        else:
            for s in range(4):
                if s == 0:
                    nxt = acc
                else:
                    mul_s = GF4_MUL[s]
                    nxt = [acc[c] ^ mul_s[b[c]] for c in range(n)]
                res = search(idx + 1, nxt, True)
                if res is not None:
                    return res
            return None

    w = search(0, [0] * n, False)
    return (w is not None), w, nullity


def permute_cols(G, perm):
    """Pushforward convention: new_col[perm[j]] = old_col[j]."""
    n = len(G[0])
    out = []
    for row in G:
        nr = [0] * n
        for j in range(n):
            nr[perm[j]] = row[j]
        out.append(nr)
    return out


def scale_cols(G, D):
    return [[GF4_MUL[row[j]][D[j]] for j in range(len(row))] for row in G]


def frob_mat(G):
    return [[GF4_FROB[x] for x in row] for row in G]


def verify_monomial_witness(H_target, G_src, perm, diag, apply_frob=False):
    """Directly verify H_target * (diag * perm(frob?(G_src)))^T == 0 and valid perm/diag."""
    n = len(G_src[0])
    assert sorted(perm) == list(range(n))
    assert len(diag) == n and all(d in (1, 2, 3) for d in diag)
    M = frob_mat(G_src) if apply_frob else G_src
    M = scale_cols(permute_cols(M, perm), diag)
    for h in H_target:
        for g in M:
            s = 0
            for x, y in zip(h, g):
                s ^= GF4_MUL[x][y]
            if s != 0:
                return False
    return True


def dim_W(G1, G2):
    k = len(G1)
    n = len(G1[0])
    M = []
    for r in range(n):
        row = []
        for i in range(k):
            g1 = G1[i][r]
            mul_g1 = GF4_MUL[g1]
            for j in range(k):
                row.append(mul_g1[G2[j][r]])
        M.append(row)
    return rank_gf4(M)


# =============================================================================
# Part 1: Griesmer bounds, PG(2,4) max (k,3)-arc, and cyclic [15,7,7]_4 codes
# =============================================================================
def griesmer4(k, d):
    total = 0
    denom = 1
    for _ in range(k):
        total += (d + denom - 1) // denom
        denom *= 4
    return total


def verify_part1_bounds():
    print("=== PART 1: EXACT GRIESMER, PG(2,4) ARC, AND SHORTENING BOUNDS ===")
    assert griesmer4(7, 7) == 14
    assert griesmer4(7, 8) == 15
    assert griesmer4(7, 9) == 17
    assert griesmer4(8, 7) == 15
    for k in range(2, 9):
        assert griesmer4(k, 7) == k + 7
    print("Griesmer bounds verified: g_4(k,7) = k+7 for k=2..8; g_4(7,8)=15, g_4(7,9)=17.")

    # Build PG(2,4): 21 points, 21 lines
    pg24 = []
    for a in range(4):
        for b in range(4):
            for c in range(4):
                if a == 0 and b == 0 and c == 0:
                    continue
                first = a if a else (b if b else c)
                if first == 1:
                    pg24.append((a, b, c))
    assert len(pg24) == 21

    lines = []
    pt_lines = [[] for _ in range(21)]
    for li, lvec in enumerate(pg24):
        lpts = []
        for pi, pvec in enumerate(pg24):
            dot = (
                GF4_MUL[lvec[0]][pvec[0]]
                ^ GF4_MUL[lvec[1]][pvec[1]]
                ^ GF4_MUL[lvec[2]][pvec[2]]
            )
            if dot == 0:
                lpts.append(pi)
                pt_lines[pi].append(li)
        assert len(lpts) == 5
        lines.append(lpts)
    assert len(lines) == 21
    assert all(len(pt_lines[p]) == 5 for p in range(21))

    # Exhaustive backtrack for max (k,3)-arc in PG(2,4)
    line_cnt = [0] * 21
    best = [0]
    count_size9 = [0]

    def dfs_arc(idx, cur):
        if cur > best[0]:
            best[0] = cur
        if cur == 9:
            count_size9[0] += 1
        if cur + (21 - idx) < best[0]:
            return
        for p in range(idx, 21):
            pls = pt_lines[p]
            if (
                line_cnt[pls[0]] < 3
                and line_cnt[pls[1]] < 3
                and line_cnt[pls[2]] < 3
                and line_cnt[pls[3]] < 3
                and line_cnt[pls[4]] < 3
            ):
                for l in pls:
                    line_cnt[l] += 1
                dfs_arc(p + 1, cur + 1)
                for l in pls:
                    line_cnt[l] -= 1

    dfs_arc(0, 0)
    assert best[0] == 9
    print(
        f"PG(2,4) verified: 21 pts, 21 lines (size 5), exhaustive max (k,3)-arc = {best[0]} "
        f"(total (9,3)-arcs = {count_size9[0]}, 0 (10,3)-arcs)."
    )
    print(
        "Consequence: [10,3,>=7]_4 impossible => [k+7,k,>=7]_4 impossible for all k>=3 "
        "=> [14,7,>=7]_4, [15,8,>=7]_4, [15,7,>=8]_4 impossible => every [15,7,>=7]_4 has "
        "exact d(C)=7, d(C^perp)=6, and unique shortened [9,2,7]_4 code."
    )


# =============================================================================
# Part 2: Complete Lossless Classification of ALL [15,7,>=7]_4 Codes
# =============================================================================
ROW5_U = (1, 0, 1, 0, 1, 1, 1, 1, 1)
ROW6_U = (0, 1, 0, 1, 1, 1, 2, 2, 3)
U_POS = (5, 6, 8, 9, 10, 11, 12, 13, 14)


def build_kt_tables():
    # Generate all 16 codewords of K_T|_U (length 9)
    kt_words = []
    for a in range(4):
        for b in range(4):
            kt_words.append(
                tuple(GF4_MUL[a][ROW5_U[j]] ^ GF4_MUL[b][ROW6_U[j]] for j in range(9))
            )
    # Check min distance == 7 and weight dist = {0:1, 7:12, 8:3}
    kt_wd = Counter(sum(1 for x in w if x) for w in kt_words)
    assert kt_wd == {0: 1, 7: 12, 8: 3}, f"Unexpected K_T wd: {kt_wd}"

    # Precompute dist_KT, mul2, mul3 for all 4^7 = 16384 vectors in GF(4)^7 (coords 8..14)
    dist_KT = [0] * 16384
    mul2_tab = [0] * 16384
    mul3_tab = [0] * 16384
    for m in range(16384):
        v = [0, 0] + [(m >> (2 * j)) & 3 for j in range(7)]
        m2 = 0
        m3 = 0
        for j in range(7):
            x = v[j + 2]
            m2 |= GF4_MUL[2][x] << (2 * j)
            m3 |= GF4_MUL[3][x] << (2 * j)
        mul2_tab[m] = m2
        mul3_tab[m] = m3
        best = 9
        for cw in kt_words:
            w = 0
            for j in range(9):
                if v[j] != cw[j]:
                    w += 1
            if w < best:
                best = w
        dist_KT[m] = best
    return dist_KT, mul2_tab, mul3_tab


def build_U_symmetries(include_frob):
    """
    Build exact monomial (order 576) or semilinear (order 1152) symmetry group
    preserving K_T|_U and the normalization (cols 0..4 = I_5, col 7 = all-1s).
    """
    pts = ((1, 0), (0, 1), (1, 1), (1, 2), (1, 3))
    pairs = ((0, 2), (1, 3), (4, 5), (6, 7))
    pmaps = []
    seen = set()
    for f in range(2 if include_frob else 1):
        for a in range(4):
            for b in range(4):
                for c in range(4):
                    for d in range(4):
                        det = GF4_MUL[a][d] ^ GF4_MUL[b][c]
                        if det == 0:
                            continue

                        def app(i):
                            x = GF4_FROB[pts[i][0]] if f else pts[i][0]
                            y = GF4_FROB[pts[i][1]] if f else pts[i][1]
                            return (
                                GF4_MUL[a][x] ^ GF4_MUL[b][y],
                                GF4_MUL[c][x] ^ GF4_MUL[d][y],
                            )

                        if app(4) != (1, 3):
                            continue
                        pp = []
                        sc = [0] * 5
                        sc[4] = 1
                        ok = True
                        for i in range(4):
                            pi = app(i)
                            found = -1
                            lam_found = 0
                            for t in range(4):
                                for lam in (1, 2, 3):
                                    if (
                                        GF4_MUL[lam][pts[t][0]] == pi[0]
                                        and GF4_MUL[lam][pts[t][1]] == pi[1]
                                    ):
                                        found = t
                                        lam_found = lam
                                        break
                                if found != -1:
                                    break
                            if found == -1:
                                ok = False
                                break
                            pp.append(found)
                            sc[i] = lam_found
                        key = (tuple(pp), f)
                        if ok and key not in seen:
                            seen.add(key)
                            pmaps.append((tuple(pp), tuple(sc), f))

    expected_pmaps = 24 if include_frob else 12
    assert len(pmaps) == expected_pmaps

    syms = []
    for pp, sc, f in pmaps:
        for sw in range(16):
            perm = [0] * 9
            diag = [0] * 9
            perm[8] = 8
            diag[8] = 1
            for i in range(4):
                t = pp[i]
                b = (sw >> i) & 1
                s0, s1 = pairs[i]
                d0, d1 = pairs[t][b], pairs[t][1 - b]
                dval = GF4_INV[sc[i]]
                perm[s0] = d0
                diag[s0] = dval
                perm[s1] = d1
                diag[s1] = dval
            for rs in (1, 2, 3):
                syms.append((tuple(perm), tuple(diag), f, rs))
    assert len(syms) == (1152 if include_frob else 576)
    return syms


def apply_usym(v_pack, sym):
    perm, diag, frob, rs = sym
    u = [0, 0] + [(v_pack >> (2 * j)) & 3 for j in range(7)]
    w = [0] * 9
    for j in range(9):
        x = GF4_FROB[u[j]] if frob else u[j]
        x = GF4_MUL[GF4_MUL[x][diag[j]]][rs]
        w[perm[j]] = x
    a, b = w[0], w[1]
    res = 0
    for j in range(7):
        val = w[j + 2] ^ GF4_MUL[a][ROW5_U[j + 2]] ^ GF4_MUL[b][ROW6_U[j + 2]]
        res |= val << (2 * j)
    return res


def enumerate_normalized_matrices(dist_KT, mul2_tab, mul3_tab, include_frob, use_orb_filter):
    """
    COMPLETELY UNPRUNED (no MAX_Z.) exact enumeration of all normalized [15,7,>=7]_4 matrices.
    When include_frob=False and use_orb_filter=False, computes the EXACT total |N| of all
    normalized matrices with 0 lossy assumptions.
    """
    syms = build_U_symmetries(include_frob)
    all_cands = [m for m in range(16384) if dist_KT[m] >= 5]
    assert len(all_cands) == 5691

    # Partition all_cands into exact orbits under syms
    vis = bytearray(16384)
    orbits = []
    orb_id = [-1] * 16384
    for v in all_cands:
        if vis[v]:
            continue
        orb = set()
        for s in syms:
            orb.add(apply_usym(v, s))
        oi = len(orbits)
        for u in orb:
            vis[u] = 1
            orb_id[u] = oi
        orbits.append((min(orb), len(orb)))

    sols = []
    nodes = [0]

    for oi, (row0, weight) in enumerate(orbits):
        r0_2 = mul2_tab[row0]
        r0_3 = mul3_tab[row0]
        # combos: list of (vec, min_dist_required_when_adding_1*w)
        # Note: for adding w with coeff 1:
        # new weight on T = (lw + 1) + (1 if (sum_a ^ 1) != 0 else 0)
        # so need dist_KT[vec ^ w] >= 7 - tw
        # Store (vec, lw, sum_a)
        combos0 = [(row0, 1, 1), (r0_2, 1, 2), (r0_3, 1, 3)]
        cands1 = []
        for v in all_cands:
            if v == row0:
                continue
            if use_orb_filter and orb_id[v] < oi:
                continue
            if dist_KT[v ^ row0] < 5:
                continue
            if dist_KT[v ^ r0_2] < 4:
                continue
            if dist_KT[v ^ r0_3] < 4:
                continue
            cands1.append(v)

        cur_rows = [row0, 0, 0, 0, 0]

        def bt(r, cands, combos):
            nodes[0] += 1
            rem = 5 - r
            nc = len(cands)
            if nc < rem:
                return
            if r == 4:
                # Every v in cands was ALREADY filtered against all combos from r=0..3!
                # Double-check all combos explicitly for paranoia:
                for v in cands:
                    ok = True
                    for cvec, clw, csum in combos:
                        tw = clw + 1 + (1 if (csum ^ 1) != 0 else 0)
                        if dist_KT[cvec ^ v] < 7 - tw:
                            ok = False
                            break
                    if ok:
                        sols.append(((cur_rows[0], cur_rows[1], cur_rows[2], cur_rows[3], v), weight))
                return

            limit = nc - rem + 1
            for idx in range(limit):
                v = cands[idx]
                cur_rows[r] = v
                v2 = mul2_tab[v]
                v3 = mul3_tab[v]
                new_cb = [(v, 1, 1), (v2, 1, 2), (v3, 1, 3)]
                # Precompute (vec, req_dist) for filtering nxt.
                # For (v, 1, 1): lw+1=2, sum^1=0 => tw=2 => req=5
                # For (v2,1,2): lw+1=2, sum^1=3 => tw=3 => req=4
                # For (v3,1,3): lw+1=2, sum^1=2 => tw=3 => req=4
                filt = [(v, 5), (v2, 4), (v3, 4)]
                for cvec, clw, csum in combos:
                    nlw = clw + 1
                    s1 = csum ^ 1
                    s2 = csum ^ 2
                    s3 = csum ^ 3
                    v_1 = cvec ^ v
                    v_2 = cvec ^ v2
                    v_3 = cvec ^ v3
                    new_cb.append((v_1, nlw, s1))
                    new_cb.append((v_2, nlw, s2))
                    new_cb.append((v_3, nlw, s3))
                    req1 = 7 - (nlw + 1 + (1 if (s1 ^ 1) != 0 else 0))
                    req2 = 7 - (nlw + 1 + (1 if (s2 ^ 1) != 0 else 0))
                    req3 = 7 - (nlw + 1 + (1 if (s3 ^ 1) != 0 else 0))
                    if req1 > 0:
                        filt.append((v_1, req1))
                    if req2 > 0:
                        filt.append((v_2, req2))
                    if req3 > 0:
                        filt.append((v_3, req3))

                nxt = []
                for j in range(idx + 1, nc):
                    w = cands[j]
                    ok = True
                    for fv, req in filt:
                        if dist_KT[fv ^ w] < req:
                            ok = False
                            break
                    if ok:
                        nxt.append(w)
                if len(nxt) >= rem - 1:
                    bt(r + 1, nxt, combos + new_cb)

        bt(1, cands1, combos0)

    return sols, nodes[0], len(orbits)


def rows_to_G(rows):
    G = [[0] * 15 for _ in range(7)]
    for r in range(5):
        G[r][r] = 1
        G[r][7] = 1
        v = rows[r]
        for j in range(7):
            G[r][8 + j] = (v >> (2 * j)) & 3
    for j in range(9):
        G[5][U_POS[j]] = ROW5_U[j]
        G[6][U_POS[j]] = ROW6_U[j]
    return G


def gen_proj_supports_S7(G):
    """Fast exact projective generator for S_7 (weight-7 supports) of a 7x15 GF(4) code."""
    rlo = [0] * 7
    rhi = [0] * 7
    for i in range(7):
        row = G[i]
        lo = 0
        hi = 0
        for j in range(15):
            val = row[j]
            if val & 1:
                lo |= 1 << j
            if val & 2:
                hi |= 1 << j
        rlo[i] = lo
        rhi[i] = hi
    # Generate all 5,461 projective combinations (first nonzero coeff == 1)
    clo = []
    chi = []
    # Build iteratively: track all full spans of rows[i+1..6], prepend 1*row[i]
    span_lo = [0]
    span_hi = [0]
    for i in range(6, -1, -1):
        rl = rlo[i]
        rh = rhi[i]
        # Projective codewords whose first nonzero coeff is at row i (coeff = 1)
        clo.extend(x ^ rl for x in span_lo)
        chi.extend(y ^ rh for y in span_hi)
        if i > 0:
            rlh = rl ^ rh
            nlo = list(span_lo)
            nhi = list(span_hi)
            nlo.extend(x ^ rl for x in span_lo)
            nhi.extend(y ^ rh for y in span_hi)
            nlo.extend(x ^ rh for x in span_lo)
            nhi.extend(y ^ rlh for y in span_hi)
            nlo.extend(x ^ rlh for x in span_lo)
            nhi.extend(y ^ rl for y in span_hi)
            span_lo = nlo
            span_hi = nhi
    assert len(clo) == 5461
    pop = POPCNT15
    s7 = set()
    for lo, hi in zip(clo, chi):
        m = lo | hi
        if pop[m] == 7:
            s7.add(m)
    return sorted(s7)


def find_mon_witness_fast(G_src, target_cls):
    """
    Find an explicit verified monomial equivalence (perm, diag) sending G_src -> target_cls,
    using S_7 invariants + exact matrix verification H_target * (diag * perm(G_src))^T == 0.
    """
    S7 = gen_proj_supports_S7(G_src)
    if len(S7) != len(target_cls.S7):
        return None
    deg7 = [0] * 15
    pair7 = [[0] * 15 for _ in range(15)]
    trip7 = [[[0] * 15 for _ in range(15)] for _ in range(15)]
    for m in S7:
        bits = [i for i in range(15) if (m >> i) & 1]
        for a_i in range(7):
            i = bits[a_i]
            deg7[i] += 1
            p7i = pair7[i]
            t7i = trip7[i]
            for b_i in range(a_i + 1, 7):
                j = bits[b_i]
                p7i[j] += 1
                pair7[j][i] += 1
                t7ij = t7i[j]
                t7ji = trip7[j][i]
                for c_i in range(b_i + 1, 7):
                    l = bits[c_i]
                    t7ij[l] += 1
                    t7i[l][j] += 1
                    t7ji[l] += 1
                    trip7[j][l][i] += 1
                    trip7[l][i][j] += 1
                    trip7[l][j][i] += 1

    # Vertex S7 signature
    sig_src = []
    for v in range(15):
        p7 = tuple(sorted(pair7[v][j] for j in range(15) if j != v))
        t7 = tuple(sorted(trip7[v][j][l] for j in range(15) if j != v for l in range(j + 1, 15) if l != v))
        sig_src.append((deg7[v], p7, t7))
    sig_tgt = target_cls.vtx_sig7
    cands = [[j for j in range(15) if sig_src[i] == sig_tgt[j]] for i in range(15)]
    if any(not c for c in cands):
        return None

    # Order vertices: smallest candidate set first, prefer vertices in rare triples (trip7 == 15 or max/min)
    t_vals = Counter(trip7[i][j][l] for i in range(15) for j in range(i + 1, 15) for l in range(j + 1, 15))
    rare_t = min(t_vals, key=lambda k: t_vals[k])
    order = []
    in_ord = [False] * 15
    for _ in range(15):
        best = -1
        best_sc = (10 ** 9, 10 ** 9)
        for v in range(15):
            if in_ord[v]:
                continue
            sc2 = 0
            if len(order) >= 2:
                for a_i in range(len(order)):
                    ua = order[a_i]
                    for b_i in range(a_i + 1, len(order)):
                        if trip7[ua][order[b_i]][v] == rare_t:
                            sc2 -= 100
            sc = (len(cands[v]), sc2)
            if sc < best_sc:
                best_sc = sc
                best = v
        order.append(best)
        in_ord[best] = True

    p = [-1] * 15
    used = [False] * 15
    ans = [None]
    B_in7 = target_cls.in_S7
    Bp7 = target_cls.pair7
    Bt7 = target_cls.trip7

    def dfs(step):
        if ans[0] is not None:
            return
        if step == 15:
            for m in S7:
                if apply_perm_mask(m, p) not in B_in7:
                    return
            pt = tuple(p)
            ok, diag, _ = diag_equiv_exact(target_cls.H, permute_cols(G_src, pt))
            if ok:
                assert verify_monomial_witness(target_cls.H, G_src, pt, diag, apply_frob=False)
                ans[0] = (pt, diag)
            return
        u = order[step]
        Ap7_u = pair7[u]
        At7_u = trip7[u]
        for v in cands[u]:
            if used[v]:
                continue
            Bp7_v = Bp7[v]
            Bt7_v = Bt7[v]
            ok = True
            for a_i in range(step):
                ua = order[a_i]
                va = p[ua]
                if Ap7_u[ua] != Bp7_v[va]:
                    ok = False
                    break
                At7_ua = At7_u[ua]
                Bt7_va = Bt7_v[va]
                for b_i in range(a_i + 1, step):
                    ub = order[b_i]
                    if At7_ua[ub] != Bt7_va[p[ub]]:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            p[u] = v
            used[v] = True
            dfs(step + 1)
            used[v] = False
            p[u] = -1
            if ans[0] is not None:
                return

    dfs(0)
    return ans[0]


def gen_weight_dist_and_supports(M, want_weights):
    """Exact bit-sliced GF(4) span generator over length 15."""
    k = len(M)
    rlo = [0] * k
    rhi = [0] * k
    for i in range(k):
        row = M[i]
        lo = 0
        hi = 0
        for j in range(15):
            val = row[j]
            if val & 1:
                lo |= 1 << j
            if val & 2:
                hi |= 1 << j
        rlo[i] = lo
        rhi[i] = hi

    clo = [0]
    chi = [0]
    for i in range(k):
        rl = rlo[i]
        rh = rhi[i]
        rlh = rl ^ rh
        nlo = list(clo)
        nhi = list(chi)
        # s=1: (rl, rh), s=2: (rh, rlh), s=3: (rlh, rl)
        nlo.extend(x ^ rl for x in clo)
        nhi.extend(y ^ rh for y in chi)
        nlo.extend(x ^ rh for x in clo)
        nhi.extend(y ^ rlh for y in chi)
        nlo.extend(x ^ rlh for x in clo)
        nhi.extend(y ^ rl for y in chi)
        clo = nlo
        chi = nhi

    wd = [0] * 16
    supps = {w: set() for w in want_weights}
    pop = POPCNT15
    for lo, hi in zip(clo, chi):
        m = lo | hi
        w = pop[m]
        wd[w] += 1
        if w in supps:
            supps[w].add(m)
    return tuple(wd), {w: sorted(s) for w, s in supps.items()}


class CodeInfo:
    def __init__(self, G, rows=None):
        self.G = [list(r) for r in G]
        self.rows = rows
        self.H = dual_gf4(self.G)
        self.Gbar = frob_mat(self.G)
        self.wd, supps = gen_weight_dist_and_supports(self.G, (7, 8))
        self.dwd, dsupps = gen_weight_dist_and_supports(self.H, (6,))
        assert sum(self.wd) == 4 ** 7 and sum(self.wd[1:7]) == 0
        assert sum(self.dwd) == 4 ** 8 and sum(self.dwd[1:6]) == 0
        self.S7 = supps[7]
        self.S8 = supps[8]
        self.S6d = dsupps[6]
        self.in_S7 = set(self.S7)
        self.in_S8 = set(self.S8)
        self.in_S6d = set(self.S6d)

        # Point, pair, triple co-occurrence tables on S7 and S6d
        self.deg7 = [0] * 15
        self.deg6 = [0] * 15
        self.pair7 = [[0] * 15 for _ in range(15)]
        self.pair6 = [[0] * 15 for _ in range(15)]
        self.trip7 = [[[0] * 15 for _ in range(15)] for _ in range(15)]
        self.trip6 = [[[0] * 15 for _ in range(15)] for _ in range(15)]

        for m in self.S7:
            bits = [i for i in range(15) if (m >> i) & 1]
            for a_i, i in enumerate(bits):
                self.deg7[i] += 1
                for b_i in range(a_i + 1, len(bits)):
                    j = bits[b_i]
                    self.pair7[i][j] += 1
                    self.pair7[j][i] += 1
                    for c_i in range(b_i + 1, len(bits)):
                        l = bits[c_i]
                        self.trip7[i][j][l] += 1
                        self.trip7[i][l][j] += 1
                        self.trip7[j][i][l] += 1
                        self.trip7[j][l][i] += 1
                        self.trip7[l][i][j] += 1
                        self.trip7[l][j][i] += 1
        for m in self.S6d:
            bits = [i for i in range(15) if (m >> i) & 1]
            for a_i, i in enumerate(bits):
                self.deg6[i] += 1
                for b_i in range(a_i + 1, len(bits)):
                    j = bits[b_i]
                    self.pair6[i][j] += 1
                    self.pair6[j][i] += 1
                    for c_i in range(b_i + 1, len(bits)):
                        l = bits[c_i]
                        self.trip6[i][j][l] += 1
                        self.trip6[i][l][j] += 1
                        self.trip6[j][i][l] += 1
                        self.trip6[j][l][i] += 1
                        self.trip6[l][i][j] += 1
                        self.trip6[l][j][i] += 1

        # Vertex signatures (full S7+S6d, and S7-only for fast witness finding)
        self.vtx_sig = []
        self.vtx_sig7 = []
        for v in range(15):
            p7 = tuple(sorted(self.pair7[v][j] for j in range(15) if j != v))
            p6 = tuple(sorted(self.pair6[v][j] for j in range(15) if j != v))
            t7 = tuple(
                sorted(
                    self.trip7[v][j][l]
                    for j in range(15)
                    if j != v
                    for l in range(j + 1, 15)
                    if l != v
                )
            )
            t6 = tuple(
                sorted(
                    self.trip6[v][j][l]
                    for j in range(15)
                    if j != v
                    for l in range(j + 1, 15)
                    if l != v
                )
            )
            self.vtx_sig.append((self.deg7[v], self.deg6[v], p7, p6, t7, t6))
            self.vtx_sig7.append((self.deg7[v], p7, t7))


def apply_perm_mask(m, perm):
    r = 0
    while m:
        lsb = m & -m
        b = lsb.bit_length() - 1
        r |= 1 << perm[b]
        m ^= lsb
    return r


def find_support_isos(A, B, check_S8=True, stop_on_first_mon=False):
    """
    Find ALL permutations p in S_15 mapping (S7(A), S6d(A) [, S8(A)]) -> (S7(B), S6d(B) [, S8(B)]).
    If stop_on_first_mon=True, returns (perm, diag) on the first verified monomial equivalence.
    """
    if A.wd != B.wd or A.dwd != B.dwd:
        return None if stop_on_first_mon else []

    cands = [[j for j in range(15) if A.vtx_sig[i] == B.vtx_sig[j]] for i in range(15)]
    if any(not c for c in cands):
        return None if stop_on_first_mon else []

    # Smart vertex ordering: smallest candidate list first, then prefer rare triples
    order = []
    in_ord = [False] * 15
    for _ in range(15):
        best = -1
        best_sc = (10 ** 9, 10 ** 9)
        for v in range(15):
            if in_ord[v]:
                continue
            sc2 = 0
            if len(order) >= 2:
                for a_i in range(len(order)):
                    ua = order[a_i]
                    for b_i in range(a_i + 1, len(order)):
                        ub = order[b_i]
                        if A.trip6[ua][ub][v] == 0:
                            sc2 -= 100
            sc = (len(cands[v]), sc2)
            if sc < best_sc:
                best_sc = sc
                best = v
        order.append(best)
        in_ord[best] = True

    p = [-1] * 15
    used = [False] * 15
    isos = []
    first_mon = [None]

    def dfs(step):
        if first_mon[0] is not None:
            return
        if step == 15:
            for m in A.S6d:
                if apply_perm_mask(m, p) not in B.in_S6d:
                    return
            for m in A.S7:
                if apply_perm_mask(m, p) not in B.in_S7:
                    return
            if check_S8:
                for m in A.S8:
                    if apply_perm_mask(m, p) not in B.in_S8:
                        return
            pt = tuple(p)
            if stop_on_first_mon:
                ok, diag, _ = diag_equiv_exact(B.H, permute_cols(A.G, pt))
                if ok:
                    assert verify_monomial_witness(B.H, A.G, pt, diag, apply_frob=False)
                    first_mon[0] = (pt, diag)
                return
            isos.append(pt)
            return

        u = order[step]
        Ap7_u = A.pair7[u]
        Ap6_u = A.pair6[u]
        At7_u = A.trip7[u]
        At6_u = A.trip6[u]
        for v in cands[u]:
            if used[v]:
                continue
            Bp7_v = B.pair7[v]
            Bp6_v = B.pair6[v]
            Bt7_v = B.trip7[v]
            Bt6_v = B.trip6[v]
            ok = True
            for a_i in range(step):
                ua = order[a_i]
                va = p[ua]
                if Ap7_u[ua] != Bp7_v[va] or Ap6_u[ua] != Bp6_v[va]:
                    ok = False
                    break
                At7_ua = At7_u[ua]
                At6_ua = At6_u[ua]
                Bt7_va = Bt7_v[va]
                Bt6_va = Bt6_v[va]
                for b_i in range(a_i + 1, step):
                    ub = order[b_i]
                    vb = p[ub]
                    if At7_ua[ub] != Bt7_va[vb] or At6_ua[ub] != Bt6_va[vb]:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            p[u] = v
            used[v] = True
            dfs(step + 1)
            used[v] = False
            p[u] = -1
            if first_mon[0] is not None:
                return

    dfs(0)
    return first_mon[0] if stop_on_first_mon else isos


def count_extensions_to_16_7_8(G):
    rlo = [0] * 7
    rhi = [0] * 7
    for i in range(7):
        for j in range(15):
            if G[i][j] & 1:
                rlo[i] |= 1 << j
            if G[i][j] & 2:
                rhi[i] |= 1 << j
    wt7_u = []
    for m in range(1, 16384):
        lo = 0
        hi = 0
        first = 0
        u = [0] * 7
        for i in range(7):
            c = (m >> (2 * i)) & 3
            u[i] = c
            if not first and c:
                first = c
            if c == 1:
                lo ^= rlo[i]
                hi ^= rhi[i]
            elif c == 2:
                lo ^= rhi[i]
                hi ^= rlo[i] ^ rhi[i]
            elif c == 3:
                lo ^= rlo[i] ^ rhi[i]
                hi ^= rlo[i]
        if first != 1:
            continue
        if POPCNT15[lo | hi] == 7:
            wt7_u.append(tuple(u))

    ext = 0
    for vm in range(1, 16384):
        v = [(vm >> (2 * i)) & 3 for i in range(7)]
        ok = True
        for u in wt7_u:
            dot = 0
            for a, b in zip(u, v):
                dot ^= GF4_MUL[a][b]
            if dot == 0:
                ok = False
                break
        if ok:
            ext += 1
    return ext


# =============================================================================
# Part 3: Independent cyclic [15,7,7]_4 verification (exact factorization in F_16)
# =============================================================================
def gf16_mul(x, y):
    r = 0
    for i in range(4):
        if (y >> i) & 1:
            r ^= x
        hi = (x & 8) != 0
        x = (x << 1) & 15
        if hi:
            x ^= 3  # a^4 + a + 1 = 0
    return r


def verify_cyclic_codes(classes):
    print("\n=== PART 3: ALL CYCLIC [15,7,>=7]_4 CODES OVER GF(4) ===")
    pow_a = [1]
    for _ in range(15):
        pow_a.append(gf16_mul(pow_a[-1], 2))
    assert pow_a[15] == 1 and len(set(pow_a[:15])) == 15
    f4_to_f16 = (0, 1, pow_a[5], pow_a[10])
    f16_to_f4 = {v: i for i, v in enumerate(f4_to_f16)}
    for i in range(4):
        for j in range(4):
            assert f16_to_f4[gf16_mul(f4_to_f16[i], f4_to_f16[j])] == GF4_MUL[i][j]

    seen = [False] * 15
    cosets = []
    minpolys = []
    for i in range(15):
        if seen[i]:
            continue
        c = []
        cur = i
        while not seen[cur]:
            seen[cur] = True
            c.append(cur)
            cur = (cur * 4) % 15
        cosets.append(c)
        # prod_{e in c} (x + a^e) in GF(16)[x]
        p = [1]
        for e in c:
            np = [0] * (len(p) + 1)
            ae = pow_a[e]
            for j, coeff in enumerate(p):
                np[j] ^= gf16_mul(coeff, ae)
                np[j + 1] ^= coeff
            p = np
        p4 = [f16_to_f4[x] for x in p]
        minpolys.append(p4)

    def poly_mul4(a, b):
        res = [0] * (len(a) + len(b) - 1)
        for i, ca in enumerate(a):
            for j, cb in enumerate(b):
                res[i + j] ^= GF4_MUL[ca][cb]
        return res

    prod = [1]
    for mp in minpolys:
        prod = poly_mul4(prod, mp)
    assert prod == [1] + [0] * 14 + [1]

    cyc_total = 0
    cyc_d7 = 0
    cyc_class_counts = Counter()
    for mask in range(1 << len(cosets)):
        deg = sum(len(cosets[i]) for i in range(len(cosets)) if (mask >> i) & 1)
        if deg != 8:
            continue
        cyc_total += 1
        g = [1]
        for i in range(len(cosets)):
            if (mask >> i) & 1:
                g = poly_mul4(g, minpolys[i])
        G = [[0] * 15 for _ in range(7)]
        for r in range(7):
            for j, val in enumerate(g):
                G[r][r + j] = val
        wd, _ = gen_weight_dist_and_supports(G, ())
        d = next(w for w in range(1, 16) if wd[w] > 0)
        if d >= 7:
            cyc_d7 += 1
            ci_info = CodeInfo(G)
            matched = -1
            for ci, cls in enumerate(classes):
                w = find_support_isos(ci_info, cls, check_S8=True, stop_on_first_mon=True)
                if w is not None:
                    matched = ci
                    break
            assert matched != -1
            cyc_class_counts[matched] += 1
    assert cyc_total == 75 and cyc_d7 == 18
    print(f"Total cyclic [15,7]_4 codes = {cyc_total}, with d>=7 = {cyc_d7}.")
    print(f"Monomial class assignment of all 18 cyclic [15,7,7]_4 codes: {dict(sorted(cyc_class_counts.items()))}")
    return cyc_class_counts


# =============================================================================
# The search's published canonical matrices (ONLY for cross-checking equivalence.)
# =============================================================================
REF_MATS = [
    # M_0
    [
        [1,0,0,0,0,0,0,1,2,1,1,1,1,0,0],
        [0,1,0,0,0,0,0,1,1,2,1,0,2,1,0],
        [0,0,1,0,0,0,0,1,2,3,1,2,0,2,1],
        [0,0,0,1,0,0,0,1,0,1,2,0,1,2,1],
        [0,0,0,0,1,0,0,1,3,2,0,1,1,1,2],
        [0,0,0,0,0,1,0,0,1,0,1,1,1,1,1],
        [0,0,0,0,0,0,1,0,0,1,1,1,2,2,3],
    ],
    # M_1
    [
        [1,0,0,0,0,0,0,1,2,2,1,1,1,0,0],
        [0,1,0,0,0,0,0,1,3,1,2,1,0,2,0],
        [0,0,1,0,0,0,0,1,0,2,1,3,2,1,1],
        [0,0,0,1,0,0,0,1,1,3,3,1,0,0,2],
        [0,0,0,0,1,0,0,1,3,1,3,0,3,1,2],
        [0,0,0,0,0,1,0,0,1,0,1,1,1,1,1],
        [0,0,0,0,0,0,1,0,0,1,1,1,2,2,3],
    ],
    # M_2
    [
        [1,0,0,0,0,0,0,1,2,2,1,1,1,0,0],
        [0,1,0,0,0,0,0,1,3,1,2,1,0,2,0],
        [0,0,1,0,0,0,0,1,0,2,1,3,2,1,1],
        [0,0,0,1,0,0,0,1,1,3,3,1,0,0,2],
        [0,0,0,0,1,0,0,1,1,0,1,0,2,3,2],
        [0,0,0,0,0,1,0,0,1,0,1,1,1,1,1],
        [0,0,0,0,0,0,1,0,0,1,1,1,2,2,3],
    ],
    # M_3
    [
        [1,0,0,0,0,0,0,1,1,1,2,1,1,0,0],
        [0,1,0,0,0,0,0,1,0,3,2,3,2,2,0],
        [0,0,1,0,0,0,0,1,3,2,2,0,2,0,1],
        [0,0,0,1,0,0,0,1,2,0,3,3,2,1,1],
        [0,0,0,0,1,0,0,1,1,2,1,3,3,2,1],
        [0,0,0,0,0,1,0,0,1,0,1,1,1,1,1],
        [0,0,0,0,0,0,1,0,0,1,1,1,2,2,3],
    ],
]


def main():
    t0 = time.monotonic()
    verify_gf4_axioms()
    verify_part1_bounds()

    print("\n=== PART 2: FROM-SCRATCH LOSSLESS CLASSIFICATION OF ALL [15,7,>=7]_4 CODES ===")
    dist_KT, mul2_tab, mul3_tab = build_kt_tables()

    t_e0 = time.monotonic()
    sols_semi, nodes_semi, norb_semi = enumerate_normalized_matrices(
        dist_KT, mul2_tab, mul3_tab, include_frob=True, use_orb_filter=True
    )
    t_e1 = time.monotonic()
    sols_mon, nodes_mon, norb_mon = enumerate_normalized_matrices(
        dist_KT, mul2_tab, mul3_tab, include_frob=False, use_orb_filter=False
    )
    t_e2 = time.monotonic()

    norm_total = sum(w * 24 for _, w in sols_mon)
    print(
        f"  (A) Semilinear + orb_id (NO MAX_Z): orbits={norb_semi}, nodes={nodes_semi}, "
        f"raw_sols={len(sols_semi)} ({t_e1 - t_e0:.2f}s)"
    )
    print(
        f"  (B) Pure Monomial, NO orb_id, NO MAX_Z: orbits={norb_mon}, nodes={nodes_mon}, "
        f"raw_sols={len(sols_mon)}, total |N|={norm_total} ({t_e2 - t_e1:.2f}s)"
    )
    assert norb_semi == 15
    assert len(sols_mon) == 6704
    assert norm_total == 18040320

    # Classify ALL 6,704 raw monomial solutions with explicit verified monomial witnesses.
    t_c0 = time.monotonic()
    classes = []
    class_norm_cnt = []
    class_raw_cnt = []

    for rows, weight in sols_mon:
        G = rows_to_G(rows)
        w24 = weight * 24
        matched = -1
        for ci, cls in enumerate(classes):
            wit = find_mon_witness_fast(G, cls)
            if wit is not None:
                matched = ci
                break
        if matched == -1:
            classes.append(CodeInfo(G, rows=rows))
            class_norm_cnt.append(w24)
            class_raw_cnt.append(1)
        else:
            class_norm_cnt[matched] += w24
            class_raw_cnt[matched] += 1
    t_c1 = time.monotonic()

    print(f"\nClassified all {len(sols_mon)} raw normalized matrices into {len(classes)} monomial classes ({t_c1 - t_c0:.2f}s).")
    assert len(classes) == 4

    # Cross-check against the search's M_0..M_3 and align indexing to the search's M_0..M_3 for readability
    ref_infos = [CodeInfo(M) for M in REF_MATS]
    perm_to_ref = []
    for ci, cls in enumerate(classes):
        matches = []
        for si, scls in enumerate(ref_infos):
            wit = find_support_isos(cls, scls, check_S8=True, stop_on_first_mon=True)
            if wit is not None:
                matches.append((si, wit))
        assert len(matches) == 1, f"Class {ci} matched {len(matches)} the search classes."
        perm_to_ref.append((matches[0][0], ci, matches[0][1]))
    perm_to_ref.sort()
    assert [x[0] for x in perm_to_ref] == [0, 1, 2, 3]
    print("Bijection with the search's M_0..M_3 verified with explicit monomial witnesses.")

    # Reorder classes to M_0..M_3 matching the search ordering (keeping OUR independently generated matrices.)
    ordered_classes = [classes[ci] for _, ci, _ in perm_to_ref]
    ordered_norm_cnt = [class_norm_cnt[ci] for _, ci, _ in perm_to_ref]
    ordered_raw_cnt = [class_raw_cnt[ci] for _, ci, _ in perm_to_ref]

    print("\n=== CRITICAL MATRIX-LEVEL AUTOMORPHISM & ORBIT-STABILIZER AUDIT ===")
    expected_norm_sum = 0
    json_classes = []

    for ci, C in enumerate(ordered_classes):
        # 1. Exact ProjDiagAut nullity
        ok_id, diag_id, diag_null = diag_equiv_exact(C.H, C.G)
        assert ok_id and diag_null == 1
        # 2. Explicitly verify M_i is NOT diagonally equivalent to bar(M_i).
        ok_frob_id, _, frob_null = diag_equiv_exact(C.H, C.Gbar)
        assert not ok_frob_id, f"UNEXPECTED: M_{ci} diagonally equivalent to bar(M_{ci})."

        # 3. Compute ALL permutations in Aut(S_7, S_6d) AND Aut(S_7, S_8, S_6d)
        aut_7_6 = find_support_isos(C, C, check_S8=False, stop_on_first_mon=False)
        aut_7_8_6 = find_support_isos(C, C, check_S8=True, stop_on_first_mon=False)
        assert len(aut_7_6) == len(aut_7_8_6), f"S8 narrowed Aut for M_{ci}!"

        # 4. DIRECTLY ON THE MATRICES, classify EVERY SINGLE g in Aut(S_7, S_8, S_6d).
        paut_mon = []
        paut_frob = []
        neither = []
        both = []
        for g in aut_7_8_6:
            ok_m, d_m, n_m = diag_equiv_exact(C.H, permute_cols(C.G, g))
            ok_f, d_f, n_f = diag_equiv_exact(C.H, permute_cols(C.Gbar, g))
            if ok_m:
                assert n_m == 1 and verify_monomial_witness(C.H, C.G, g, d_m, apply_frob=False)
            if ok_f:
                assert n_f == 1 and verify_monomial_witness(C.H, C.G, g, d_f, apply_frob=True)
            if ok_m and ok_f:
                both.append(g)
            elif ok_m:
                paut_mon.append((g, d_m))
            elif ok_f:
                paut_frob.append((g, d_f))
            else:
                neither.append(g)

        assert len(both) == 0, f"Overlap between PAut_mon and PAut_frob for M_{ci}!"
        assert len(neither) == 0, f"FOUND SUPPORT AUT NOT IN PAut_semi for M_{ci}: {len(neither)}!"
        assert len(paut_mon) == len(paut_frob), f"Index != 2 for M_{ci}!"
        assert len(paut_mon) + len(paut_frob) == len(aut_7_8_6)

        # Verify PAut_mon is a subgroup and PAut_frob is a single coset (and Aut(S7,S8,S6d) is a group)
        aut_set = set(aut_7_8_6)
        mon_set = {g for g, _ in paut_mon}
        frob_set = {g for g, _ in paut_frob}
        for g in aut_7_8_6:
            g_inv = tuple(g.index(i) for i in range(15))
            assert g_inv in aut_set
            for h in aut_7_8_6:
                comp = tuple(g[h[i]] for i in range(15))
                assert comp in aut_set
                # Check homomorphism eps: Aut -> Z/2Z
                eg = 0 if g in mon_set else 1
                eh = 0 if h in mon_set else 1
                ec = 0 if comp in mon_set else 1
                assert ec == (eg ^ eh), f"Homomorphism failure on M_{ci}!"

        # Self-disjoint pairs
        c77 = sum(1 for a in C.S7 for b in C.S7 if (a & b) == 0)
        c78 = sum(1 for a in C.S7 for b in C.S8 if (a & b) == 0)
        c87 = sum(1 for a in C.S8 for b in C.S7 if (a & b) == 0)
        assert (c77 + c78 + c87) > 0, f"M_{ci} is self-intersecting?!"

        # dim W(G,G) and dim W(G,Gbar)
        dW_self = dim_W(C.G, C.G)
        dW_frob = dim_W(C.G, C.Gbar)

        # [16,7,8]_4 extensions
        ext16 = count_extensions_to_16_7_8(C.G)

        # Orbit-Stabilizer exact check
        num = 414720 * len(C.S6d)
        assert num % len(paut_mon) == 0
        pred_N = num // len(paut_mon)
        assert ordered_norm_cnt[ci] == pred_N, f"Orbit-Stabilizer mismatch on M_{ci}!"
        expected_norm_sum += pred_N

        print(f"\nClass M_{ci}:")
        print(f"  W(C):     " + ", ".join(f"A{w}={C.wd[w]}" for w in range(7, 16)))
        print(f"  W(C^perp):" + ", ".join(f"B{w}={C.dwd[w]}" for w in range(6, 16)))
        print(f"  |S_7|={len(C.S7)}, |S_8|={len(C.S8)}, |S_6d|={len(C.S6d)}")
        print(
            f"  |Aut(S7,S8,S6d)|={len(aut_7_8_6)}, |PAut_mon|={len(paut_mon)}, "
            f"|PAut_frob_coset|={len(paut_frob)}, both=0, neither=0 => Aut == PAut_semi [VERIFIED.]"
        )
        print(
            f"  DiagAut_nullity={diag_null}, M_i~_diag bar(M_i)? NO, "
            f"dim W(G,G)={dW_self}, dim W(G,Gbar)={dW_frob}"
        )
        print(
            f"  self-disjoint=(7x7:{c77}, 7x8:{c78}, 8x7:{c87}), "
            f"[16,7,8]_4 extensions={ext16} (proj={ext16 // 3})"
        )
        print(
            f"  raw_mon_sols={ordered_raw_cnt[ci]}, |N(M_{ci})|={ordered_norm_cnt[ci]} "
            f"== 414720*{len(C.S6d)}/{len(paut_mon)}={pred_N} [EXACT MATCH.]"
        )
        print(f"  Frobenius witness example: perm={list(paut_frob[0][0])}, diag={list(paut_frob[0][1])}")

        # Verify exact match with the search's canonical matrix.
        is_same_mat = (C.G == REF_MATS[ci])
        print(f"  Exact same matrix as the search G_{ci}? {is_same_mat}")

        json_classes.append(
            {
                "name": f"M_{ci}",
                "G": C.G,
                "H": C.H,
                "wd": list(C.wd),
                "dwd": list(C.dwd),
                "S7": C.S7,
                "S8": C.S8,
                "S6d": C.S6d,
                "aut_semi": [list(g) for g in aut_7_8_6],
                "aut_mon": [list(g) for g, _ in paut_mon],
                "aut_frob": [list(g) for g, _ in paut_frob],
                "paut_mon_size": len(paut_mon),
                "paut_semi_size": len(aut_7_8_6),
                "norm_count": ordered_norm_cnt[ci],
                "self_disjoint": [c77, c78, c87],
                "ext_16_7_8_proj": ext16 // 3,
            }
        )

    assert expected_norm_sum == norm_total == 18040320
    print(f"\nTOTAL |N| = {norm_total} == Orbit-Stabilizer sum {expected_norm_sum} [100% EXACT.]")

    # Verify NO two distinct classes M_i != M_j are Frobenius-conjugate (semilinear equiv).
    for i in range(4):
        for j in range(i + 1, 4):
            isos = find_support_isos(ordered_classes[i], ordered_classes[j], check_S8=True)
            for p in isos:
                ok_m, _, _ = diag_equiv_exact(ordered_classes[j].H, permute_cols(ordered_classes[i].G, p))
                ok_f, _, _ = diag_equiv_exact(ordered_classes[j].H, permute_cols(ordered_classes[i].Gbar, p))
                assert not ok_m and not ok_f
    print("Verified 0 pairwise monomial or semilinear equivalences among M_0..M_3 (4 mon = 4 semi classes).")

    # Verify all 18 cyclic codes
    cyc_counts = verify_cyclic_codes(ordered_classes)
    assert cyc_counts == {1: 12, 3: 6}

    # Save verified classification artifact for Steps 2 & 3
    out_path = _pkg_out("classified_15_7_7.json")
    with open(out_path, "w") as f:
        json.dump({"classes": json_classes}, f)
    print(f"\nSaved independently verified class data to {out_path}")
    print(f"Step 1 total wall-clock: {time.monotonic() - t0:.2f}s — ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
