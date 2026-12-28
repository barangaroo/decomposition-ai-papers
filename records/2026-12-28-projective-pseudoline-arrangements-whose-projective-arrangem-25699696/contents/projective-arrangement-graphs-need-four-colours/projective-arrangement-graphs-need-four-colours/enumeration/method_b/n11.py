#!/usr/bin/env python3
"""
Task 2, Part C: Exhaustive 3-colourability check for all simple projective
arrangements of n = 11 pseudolines via all single-element extensions of all
312,356 canonical n = 10 classes.

Key properties:
- Uses Python standard library only.
- Uses AT MOST 6 worker processes (Pool(6)).
- Reconstructs each n = 10 parent's S^2 cell complex from its canonical local
  sequences and generates ALL antipodal geodesic half-cycles (single-element
  extensions, no canonical deduplication needed at n = 11).
- Decides 3-colourability of every 55-vertex, 4-regular extension graph via:
    1) Bit-parallel direct extension from K = 512 independently-verified parent
       3-colourings (every direct hit independently verifies all 30 new edges
       alongside the pre-verified parent colouring on all 90 parent edges).
    2) Exact 55-bit pure-bitmask backtracking solver for all remaining
       extensions, with every colouring independently verified from scratch on
       all 110 edges of the extension's local sequences `locs11`.
    3) If any extension is ever found uncolourable, it is re-confirmed from
       scratch by both `solve_3_colouring` and `brute_force_is_3_colourable`.
- Saves `n10_classes.bin` (312,356 canonical n=10 classes) and appends
  per-batch progress records to `n11_checkpoints.jsonl` (fsynced per batch)
  so any crash resumes cleanly without repeating completed batches.
- Writes final summary to `results_n11.txt`.
"""

import sys as _sys
if not __debug__:
    _sys.exit("Verification requires assertions; do not run with python -O.")
import json
import os
import random
import time
from multiprocessing import Pool

from enumerate import (
    base_arrangement_n2,
    build_extension,
    extract_local_sequences,
    generate_extension_paths,
    canonical_form,
    extend_local_sequences_direct,
    pack_canon,
    unpack_canon_to_locs,
    build_arrangement_graph,
    solve_3_colouring,
    verify_3_colouring_independent,
    verify_cell_complex,
    brute_force_is_3_colourable,
    _worker_extend_n10,
)

MAX_WORKERS = min(6, int(os.environ.get("LAB_CORES", "6")))
EXPECTED_N10_CLASSES = 312356
PACKED_N10_LEN = 9 * 8  # 72 bytes per canonical n=10 class
N10_CACHE_FILE = "n10_classes.bin"
CHECKPOINT_FILE = "n11_checkpoints.jsonl"
RESULTS_FILE = "results_n11.txt"
BATCH_SIZE = 1000
K_PARENT_COLS = 512
KEMPE_SWAPS = 2

FULL55 = (1 << 55) - 1
NEW_RING_MASK = tuple(
    (1 << (45 + ((t - 1) % 10))) | (1 << (45 + ((t + 1) % 10)))
    for t in range(10)
)

# Precomputed 10x10 bit lookup table for pairs (i, j) of 0..9 -> 1 << vid
PAIR_BIT_10 = [[0] * 10 for _ in range(10)]
_vid = 0
for _i in range(10):
    for _j in range(_i + 1, 10):
        PAIR_BIT_10[_i][_j] = 1 << _vid
        PAIR_BIT_10[_j][_i] = 1 << _vid
        _vid += 1


# ---------------------------------------------------------------------------
# 1. Reconstruct S^2 cell complex `poly` from canonical local sequences
# ---------------------------------------------------------------------------

def build_poly_from_canonical_locs(n, locs):
    """
    Reconstruct the S^2 cell complex `poly` directly from canonical local
    sequences `locs` (where locs[0] = (1..n-1) and each locs[k] = (0, ...) is
    oriented consistently with `canonical_form`).
    """
    pair_id = {}
    vid = 0
    for i in range(n):
        for j in range(i + 1, n):
            pair_id[(i, j)] = vid
            vid += 1

    line_cycle = []
    c0 = [pair_id[(0, j)] * 2 for j in range(1, n)] + [pair_id[(0, j)] * 2 + 1 for j in range(1, n)]
    line_cycle.append(c0)
    for k in range(1, n):
        seq = locs[k]
        half0 = [pair_id[(0, k)] * 2]
        half1 = [pair_id[(0, k)] * 2 + 1]
        for x in seq[1:]:
            p = pair_id[(k, x) if k < x else (x, k)]
            half0.append(p * 2)
            half1.append(p * 2 + 1)
        line_cycle.append(half0 + half1)

    nxt_v = {}
    for k in range(n):
        cyc = line_cycle[k]
        m = len(cyc)
        for idx in range(m):
            u = cyc[idx]
            nxt_v[(u, k, 1)] = cyc[(idx + 1) % m]
            nxt_v[(u, k, -1)] = cyc[(idx - 1) % m]

    ccw_prev = {}
    for i in range(n):
        for j in range(i + 1, n):
            p = pair_id[(i, j)]
            u0 = p * 2
            order0 = ((i, 1), (j, 1), (i, -1), (j, -1))
            for idx in range(4):
                ccw_prev[(u0, order0[idx])] = order0[(idx - 1) % 4]
            u1 = u0 + 1
            order1 = ((i, 1), (j, -1), (i, -1), (j, 1))
            for idx in range(4):
                ccw_prev[(u1, order1[idx])] = order1[(idx - 1) % 4]

    visited = set()
    he_to_face = {}
    face_lines = []
    face_hes = []

    for cur_start in nxt_v:
        if cur_start in visited:
            continue
        fid = len(face_lines)
        cur = cur_start
        flines = []
        fhes = []
        while cur not in visited:
            visited.add(cur)
            he_to_face[cur] = fid
            cu, ck, cd = cur
            flines.append(ck)
            fhes.append(cur)
            v = nxt_v[cur]
            nk, nd = ccw_prev[(v, (ck, -cd))]
            cur = (v, nk, nd)
        face_lines.append(tuple(flines))
        face_hes.append(fhes)

    num_f = len(face_lines)
    expected_f = n * (n - 1) + 2
    if num_f != expected_f:
        raise AssertionError(f"Expected {expected_f} cells on S^2, got {num_f}")

    masks = [None] * num_f
    masks[0] = 0
    q = [0]
    head = 0
    while head < len(q):
        f = q[head]
        head += 1
        mf = masks[f]
        for (cu, ck, cd) in face_hes[f]:
            v = nxt_v[(cu, ck, cd)]
            nb = he_to_face[(v, ck, -cd)]
            nm = mf ^ (1 << ck)
            if masks[nb] is None:
                masks[nb] = nm
                q.append(nb)
            elif masks[nb] != nm:
                raise AssertionError("Inconsistent face sign mask!")

    poly = {masks[f]: face_lines[f] for f in range(num_f)}
    if len(poly) != expected_f:
        raise AssertionError("Duplicate cell masks in S^2 cell complex!")
    return poly


# ---------------------------------------------------------------------------
# 2. Exact pure-bitmask 3-colouring solver (general & 55-vertex)
# ---------------------------------------------------------------------------

def solve_bitmask(num_v, adj_mask, init_clique):
    """
    Exact backtracking 3-colouring solver using three `num_v`-bit domain masks
    (ok0, ok1, ok2), `uncol` mask, and assigned masks (a0, a1, a2).
    `init_clique` is a tuple of 2 or 3 pairwise-adjacent vertices for S_3
    symmetry breaking. Returns (a0, a1, a2) or None.
    """
    full = (1 << num_v) - 1

    def solve_rec(uncol, ok0, ok1, ok2, a0, a1, a2):
        while True:
            if ((ok0 | ok1 | ok2) & uncol) != uncol:
                return None
            o0 = ok0 & ~ok1 & ~ok2 & uncol
            o1 = ok1 & ~ok0 & ~ok2 & uncol
            o2 = ok2 & ~ok0 & ~ok1 & uncol
            if not (o0 | o1 | o2):
                break
            while o0:
                lsb = o0 & -o0
                o0 ^= lsb
                if not (ok0 & lsb):
                    return None
                a0 |= lsb
                uncol ^= lsb
                ok0 &= ~adj_mask[lsb.bit_length() - 1]
            while o1:
                lsb = o1 & -o1
                o1 ^= lsb
                if not (ok1 & lsb):
                    return None
                a1 |= lsb
                uncol ^= lsb
                ok1 &= ~adj_mask[lsb.bit_length() - 1]
            while o2:
                lsb = o2 & -o2
                o2 ^= lsb
                if not (ok2 & lsb):
                    return None
                a2 |= lsb
                uncol ^= lsb
                ok2 &= ~adj_mask[lsb.bit_length() - 1]

        if not uncol:
            return (a0, a1, a2)

        dom2 = uncol & ~(ok0 & ok1 & ok2)
        if dom2:
            lsb = dom2 & -dom2
        else:
            lsb = uncol & -uncol
        v = lsb.bit_length() - 1
        nb = adj_mask[v]
        nu = uncol ^ lsb

        if ok0 & lsb:
            res = solve_rec(nu, ok0 & ~nb, ok1, ok2, a0 | lsb, a1, a2)
            if res is not None:
                return res
        if ok1 & lsb:
            res = solve_rec(nu, ok0, ok1 & ~nb, ok2, a0, a1 | lsb, a2)
            if res is not None:
                return res
        if ok2 & lsb:
            res = solve_rec(nu, ok0, ok1, ok2 & ~nb, a0, a1, a2 | lsb)
            if res is not None:
                return res
        return None

    uncol = full
    ok0 = ok1 = ok2 = full
    a0 = a1 = a2 = 0
    for idx_i, v_i in enumerate(init_clique):
        lsb = 1 << v_i
        nb = adj_mask[v_i]
        uncol ^= lsb
        if idx_i == 0:
            a0 |= lsb
            ok0 &= ~nb
        elif idx_i == 1:
            a1 |= lsb
            ok1 &= ~nb
        else:
            a2 |= lsb
            ok2 &= ~nb

    return solve_rec(uncol, ok0, ok1, ok2, a0, a1, a2)


# ---------------------------------------------------------------------------
# 3. Parent Kempe colouring sampler & bit-parallel independent verifiers
# ---------------------------------------------------------------------------

def sample_parent_colourings(num_v, adj, adj_mask, tris, k_target=K_PARENT_COLS, swaps=KEMPE_SWAPS, seed=12345):
    """
    Generate up to `k_target` distinct proper 3-colourings of a parent graph as
    a list of (cm0, cm1, cm2) bitmask triples using exact bitmask solving +
    bitmask Kempe-chain swaps.
    """
    init_c = tris[0] if tris else (0, adj[0][0])
    sol = solve_bitmask(num_v, adj_mask, init_c)
    if sol is None:
        return []

    v_ref0 = 0
    v_ref1 = adj[0][0]
    b_ref0 = 1 << v_ref0
    b_ref1 = 1 << v_ref1

    def norm_key(c0, c1, c2):
        if c0 & b_ref0:
            a = c0
            b, c = (c1, c2) if (c1 & b_ref1) else (c2, c1)
        elif c1 & b_ref0:
            a = c1
            b, c = (c0, c2) if (c0 & b_ref1) else (c2, c0)
        else:
            a = c2
            b, c = (c0, c1) if (c0 & b_ref1) else (c1, c0)
        return (a, b, c)

    key0 = norm_key(sol[0], sol[1], sol[2])
    seen = {key0}
    res = [key0]

    cm = list(key0)
    rng = random.Random(seed)
    randrange = rng.randrange
    max_iters = k_target * 3
    stale = 0

    for _ in range(max_iters):
        if len(res) >= k_target:
            break
        changed = False
        for _s in range(swaps):
            v = randrange(num_v)
            bv = 1 << v
            if cm[0] & bv:
                c1 = 0
            elif cm[1] & bv:
                c1 = 1
            else:
                c1 = 2
            c2 = (c1 + 1 + randrange(2)) % 3
            cm_pair = cm[c1] | cm[c2]
            comp = bv
            frontier = bv
            while frontier:
                nxt = 0
                f = frontier
                while f:
                    lsb = f & -f
                    f ^= lsb
                    nxt |= adj_mask[lsb.bit_length() - 1]
                frontier = (nxt & cm_pair) & ~comp
                comp |= frontier
            if comp != cm_pair:
                cm[c1] ^= comp
                cm[c2] ^= comp
                changed = True
        if changed:
            k = norm_key(cm[0], cm[1], cm[2])
            if k not in seen:
                seen.add(k)
                res.append(k)
                stale = 0
            else:
                stale += 1
                if stale > 25:
                    cm = list(res[randrange(len(res))])
                    stale = 0
    return res


def transpose_cm_to_vb(num_v, res):
    vb0 = [0] * num_v
    vb1 = [0] * num_v
    vb2 = [0] * num_v
    for k_idx, (c0, c1, c2) in enumerate(res):
        bit = 1 << k_idx
        x = c0
        while x:
            lsb = x & -x
            x ^= lsb
            vb0[lsb.bit_length() - 1] |= bit
        x = c1
        while x:
            lsb = x & -x
            x ^= lsb
            vb1[lsb.bit_length() - 1] |= bit
        x = c2
        while x:
            lsb = x & -x
            x ^= lsb
            vb2[lsb.bit_length() - 1] |= bit
    return vb0, vb1, vb2


def verify_parent_colourings_independent(n, locs, pair_to_vid, vb0, vb1, vb2, kc):
    """
    Independently verify all `kc` parent colourings simultaneously against `locs`.
    Checks:
      1) Every vertex has a unique colour in {0, 1, 2} in every colouring k.
      2) Every edge of every line's local sequence in `locs` is properly coloured
         in every colouring k.
    """
    all_mask = (1 << kc) - 1
    num_v = n * (n - 1) // 2
    for v in range(num_v):
        a, b, c = vb0[v], vb1[v], vb2[v]
        if (a | b | c) != all_mask or (a & b) or (a & c) or (b & c):
            raise AssertionError("Parent vertex colour partition invalid!")
    m = n - 1
    for i in range(n):
        seq = locs[i]
        if len(seq) != m:
            raise AssertionError("Invalid local sequence length!")
        for t in range(m):
            a = seq[t]
            bb = seq[(t + 1) % m]
            u = pair_to_vid[(i, a) if i < a else (a, i)]
            v = pair_to_vid[(i, bb) if i < bb else (bb, i)]
            if (vb0[u] & vb0[v]) or (vb1[u] & vb1[v]) or (vb2[u] & vb2[v]):
                raise AssertionError("Parent edge colouring conflict!")


def verify_bitmask_11_independent(locs11, a0, a1, a2, lines):
    """
    Completely independent verifier of a 55-vertex colouring (a0, a1, a2)
    against `locs11` alone. Verifies all 55 vertex colours are uniquely in
    {0, 1, 2} and all 110 edges across all 11 local sequences are properly coloured.
    """
    if (a0 | a1 | a2) != FULL55 or (a0 & a1) or (a0 & a2) or (a1 & a2):
        return False
    if len(locs11) != 11:
        return False
    line10_bit = [0] * 10
    for t in range(10):
        line10_bit[lines[t]] = 1 << (45 + t)
    for i in range(10):
        seq = locs11[i]
        if len(seq) != 10:
            return False
        pbi = PAIR_BIT_10[i]
        prev = seq[9]
        pb = line10_bit[i] if prev == 10 else pbi[prev]
        prev_c = 0 if (a0 & pb) else (1 if (a1 & pb) else 2)
        for x in seq:
            xb = line10_bit[i] if x == 10 else pbi[x]
            xc = 0 if (a0 & xb) else (1 if (a1 & xb) else 2)
            if xc == prev_c:
                return False
            prev_c = xc
    seq10 = locs11[10]
    if len(seq10) != 10:
        return False
    pb = line10_bit[seq10[9]]
    prev_c = 0 if (a0 & pb) else (1 if (a1 & pb) else 2)
    for x in seq10:
        xb = line10_bit[x]
        xc = 0 if (a0 & xb) else (1 if (a1 & xb) else 2)
        if xc == prev_c:
            return False
        prev_c = xc
    return True


# ---------------------------------------------------------------------------
# 4. Per-parent and per-batch worker for n = 10 -> n = 11
# ---------------------------------------------------------------------------

def process_single_parent_n10(parent_idx, packed_bytes, cross_check_direct=False):
    """
    Generate ALL single-element extensions of one canonical n=10 class and
    decide + independently verify 3-colourability for every extension.
    Returns (ext_count, direct_hits, bt_hits, verified_count, uncolourable_records).
    """
    locs10 = unpack_canon_to_locs(10, packed_bytes)
    poly10 = build_poly_from_canonical_locs(10, locs10)
    num_v, adj, pair_to_vid, vid_to_pair = build_arrangement_graph(10, locs10)

    # Precompute parent adjacency bitmasks and up to 12 triangles
    base_adj_mask = [0] * 45
    for u in range(45):
        m = 0
        for nb in adj[u]:
            m |= (1 << nb)
        base_adj_mask[u] = m

    tris = []
    for u in range(45):
        for v in adj[u]:
            if v > u:
                common = base_adj_mask[u] & base_adj_mask[v]
                if common:
                    w = (common & -common).bit_length() - 1
                    if w > v:
                        tris.append((u, v, w))
                        if len(tris) >= 12:
                            break
        if len(tris) >= 12:
            break

    # Verify cell-edge correspondence against locs10 ONCE per parent
    # (guarantees edge_uv[(c, l)] is genuinely a consecutive edge of locs10[l])
    pos_in_10 = []
    for i in range(10):
        d = [0] * 10
        for idx_s, x in enumerate(locs10[i]):
            d[x] = idx_s
        pos_in_10.append(d)

    # Sample and independently verify K parent colourings
    res = sample_parent_colourings(
        45, adj, base_adj_mask, tris,
        k_target=K_PARENT_COLS, swaps=KEMPE_SWAPS, seed=1000003 + parent_idx,
    )
    kc = len(res)
    if kc == 0:
        raise AssertionError(f"Parent {parent_idx} at n=10 was uncolourable!")

    vb0, vb1, vb2 = transpose_cm_to_vb(45, res)
    verify_parent_colourings_independent(10, locs10, pair_to_vid, vb0, vb1, vb2, kc)

    all_mask = (1 << kc) - 1
    edge_uv = {}
    phi0 = {}
    phi1 = {}
    phi2 = {}
    for c, p in poly10.items():
        plen = len(p)
        for idx in range(plen):
            l = p[idx]
            a = p[idx - 1]
            bb = p[(idx + 1) % plen]
            # Verify (a, bb) are cyclically adjacent in locs10[l]
            pa = pos_in_10[l][a]
            pb = pos_in_10[l][bb]
            diff_pos = (pa - pb) % 9
            if diff_pos != 1 and diff_pos != 8:
                raise AssertionError(f"Cell-edge mismatch on parent {parent_idx}, cell {c}, line {l}!")
            u = pair_to_vid[(l, a) if l < a else (a, l)]
            v = pair_to_vid[(l, bb) if l < bb else (bb, l)]
            edge_uv[(c, l)] = (u, v)
            phi0[(c, l)] = (vb1[u] & vb2[v]) | (vb2[u] & vb1[v])
            phi1[(c, l)] = (vb0[u] & vb2[v]) | (vb2[u] & vb0[v])
            phi2[(c, l)] = (vb0[u] & vb1[v]) | (vb1[u] & vb0[v])

    compat = {}
    for c, p in poly10.items():
        d_c = {}
        for l_in in p:
            p0i = phi0[(c, l_in)]
            p1i = phi1[(c, l_in)]
            p2i = phi2[(c, l_in)]
            d_c[l_in] = {
                l_out: all_mask ^ (
                    (p0i & phi0[(c, l_out)]) | (p1i & phi1[(c, l_out)]) | (p2i & phi2[(c, l_out)])
                )
                for l_out in p if l_out != l_in
            }
        compat[c] = d_c

    # DFS over ALL antipodal geodesic half-cycles of poly10
    full = (1 << 10) - 1
    starts = [c0 for c0, p in poly10.items() if (c0 & 1) == 0 and 0 in p and c0 < ((c0 ^ full) ^ 1)]
    fb_list = []
    ext_count = 0
    direct_hits = 0

    for c0 in starts:
        target = c0 ^ full
        c1 = c0 ^ 1
        path = [c0, c1]
        lines = [0]

        def dfs(u, last_l, alive):
            nonlocal ext_count, direct_hits
            if u == target:
                ext_count += 1
                final_alive = alive & compat[u][last_l][0]
                if final_alive:
                    direct_hits += 1
                    k_idx = (final_alive & -final_alive).bit_length() - 1
                    cm0, cm1, cm2 = res[k_idx]
                    # Independent check of all 30 new edges (parent's 90 edges already verified)
                    uv0 = edge_uv[(path[0], lines[0])]
                    bu, bv = 1 << uv0[0], 1 << uv0[1]
                    c0u = 0 if (cm0 & bu) else (1 if (cm1 & bu) else 2)
                    c0v = 0 if (cm0 & bv) else (1 if (cm1 & bv) else 2)
                    first_nc = 3 - c0u - c0v
                    if first_nc < 0 or first_nc > 2 or first_nc == c0u or first_nc == c0v:
                        raise AssertionError("Direct-extension verification failed at t=0!")
                    prev_nc = first_nc
                    if cross_check_direct:
                        new_cols = [first_nc]
                    for t in range(1, 10):
                        uv = edge_uv[(path[t], lines[t])]
                        bu, bv = 1 << uv[0], 1 << uv[1]
                        cu = 0 if (cm0 & bu) else (1 if (cm1 & bu) else 2)
                        cv = 0 if (cm0 & bv) else (1 if (cm1 & bv) else 2)
                        nc = 3 - cu - cv
                        if nc < 0 or nc > 2 or nc == cu or nc == cv or nc == prev_nc:
                            raise AssertionError("Direct-extension verification failed at t>0!")
                        prev_nc = nc
                        if cross_check_direct:
                            new_cols.append(nc)
                    if prev_nc == first_nc:
                        raise AssertionError("Direct-extension verification failed at wrap!")
                    if cross_check_direct:
                        locs11 = extend_local_sequences_direct(10, poly10, locs10, path, lines)
                        col_by_pair = {}
                        for vv in range(45):
                            bvv = 1 << vv
                            col_by_pair[vid_to_pair[vv]] = 0 if (cm0 & bvv) else (1 if (cm1 & bvv) else 2)
                        for t in range(10):
                            col_by_pair[(lines[t], 10)] = new_cols[t]
                        if not verify_3_colouring_independent(11, locs11, col_by_pair):
                            raise AssertionError("Full cross-check of direct extension FAILED!")
                else:
                    fb_list.append((list(path), list(lines)))
                return
            diff = u ^ target
            comp_u = compat[u][last_l]
            for l in poly10[u]:
                if (diff >> l) & 1:
                    nxt = u ^ (1 << l)
                    path.append(nxt)
                    lines.append(l)
                    dfs(nxt, l, alive & comp_u[l])
                    path.pop()
                    lines.pop()

        dfs(c1, 0, all_mask)

    # Exact backtracking for all remaining extensions
    bt_hits = 0
    uncolourable_records = []
    for path, lines in fb_list:
        am = list(base_adj_mask)
        am.extend((0, 0, 0, 0, 0, 0, 0, 0, 0, 0))
        for t in range(10):
            u, v = edge_uv[(path[t], lines[t])]
            nv = 45 + t
            bu = 1 << u
            bv = 1 << v
            bnv = 1 << nv
            am[u] = (am[u] ^ bv) | bnv
            am[v] = (am[v] ^ bu) | bnv
            am[nv] = bu | bv | NEW_RING_MASK[t]

        tri = (45, 46)
        for u, v, w in tris:
            if (am[u] & (1 << v)) and (am[u] & (1 << w)) and (am[v] & (1 << w)):
                tri = (u, v, w)
                break

        sol = solve_bitmask(55, am, tri)
        locs11 = extend_local_sequences_direct(10, poly10, locs10, path, lines)
        if sol is not None:
            if not verify_bitmask_11_independent(locs11, sol[0], sol[1], sol[2], lines):
                raise AssertionError(f"Independent 110-edge verification FAILED on parent {parent_idx}!")
            bt_hits += 1
        else:
            # Independent double-confirmation with BOTH reference solvers!
            nv11, adj11, _, v2p11 = build_arrangement_graph(11, locs11)
            col_ref = solve_3_colouring(nv11, adj11)
            if col_ref is not None:
                raise AssertionError(
                    f"BUG: reference solver found colouring missed by bitmask solver on parent {parent_idx}!"
                )
            if brute_force_is_3_colourable(nv11, adj11):
                raise AssertionError(
                    f"BUG: brute-force solver found colouring missed by bitmask solver on parent {parent_idx}!"
                )
            uncolourable_records.append({
                "parent_idx": parent_idx,
                "locs11": [list(seq) for seq in locs11],
            })

    verified_count = direct_hits + bt_hits
    if verified_count + len(uncolourable_records) != ext_count:
        raise AssertionError("Extension accounting mismatch!")
    return ext_count, direct_hits, bt_hits, verified_count, uncolourable_records


def _worker_batch_n11(args):
    """Worker: process one batch of n=10 parents."""
    batch_id, start_idx, packed_list = args
    t0 = time.perf_counter()
    tot_ext = 0
    tot_direct = 0
    tot_bt = 0
    tot_ver = 0
    uncol_all = []
    for offset, b in enumerate(packed_list):
        ec, dh, bh, vc, ulist = process_single_parent_n10(start_idx + offset, b)
        tot_ext += ec
        tot_direct += dh
        tot_bt += bh
        tot_ver += vc
        if ulist:
            uncol_all.extend(ulist)
    elapsed = time.perf_counter() - t0
    return {
        "batch_id": batch_id,
        "start_idx": start_idx,
        "parents": len(packed_list),
        "extensions": tot_ext,
        "direct_hits": tot_direct,
        "bt_hits": tot_bt,
        "verified": tot_ver,
        "uncolourable": uncol_all,
        "elapsed_s": round(elapsed, 3),
    }


# ---------------------------------------------------------------------------
# 5. Built-in self-tests before launching full n=11 sweep
# ---------------------------------------------------------------------------

def run_self_tests():
    """
    Quick (< 1s) end-to-end verification of:
      1) `solve_bitmask` on all n=5 (1 uncolourable) and n=6 (2 col, 2 uncol) classes.
      2) `build_poly_from_canonical_locs` on all n=6 and n=7 classes.
      3) Full `verify_3_colouring_independent` cross-check of 100% of direct hits
         on the cyclic n=10 arrangement (all extensions).
    """
    t0 = time.perf_counter()
    classes = [(base_arrangement_n2(), None)]
    for n in range(3, 8):
        seen = {}
        for poly, plocs in classes:
            for path, lines in generate_extension_paths(n - 1, poly):
                new_poly = build_extension(n - 1, poly, path, lines)
                locs = extract_local_sequences(n, new_poly)
                canon = canonical_form(n, locs)
                if canon not in seen:
                    seen[canon] = (new_poly, locs)
        classes = [seen[k] for k in sorted(seen.keys())]

        if n in (5, 6):
            uncol_cnt = 0
            for canon, (poly_orig, locs_orig) in seen.items():
                nv, adj, _, v2p = build_arrangement_graph(n, locs_orig)
                am = [0] * nv
                for u in range(nv):
                    m = 0
                    for nb in adj[u]:
                        m |= (1 << nb)
                    am[u] = m
                # Find a triangle or edge
                init_c = (0, adj[0][0])
                for u in range(nv):
                    for v in adj[u]:
                        if v > u:
                            common = am[u] & am[v]
                            if common:
                                w = (common & -common).bit_length() - 1
                                if w > v:
                                    init_c = (u, v, w)
                                    break
                    if len(init_c) == 3:
                        break
                sol = solve_bitmask(nv, am, init_c)
                bf = brute_force_is_3_colourable(nv, adj)
                assert (sol is not None) == bf, f"Self-test solver mismatch at n={n}!"
                if sol is not None:
                    a0, a1, a2 = sol
                    col_by_pair = {}
                    for v in range(nv):
                        bv = 1 << v
                        col_by_pair[v2p[v]] = 0 if (a0 & bv) else (1 if (a1 & bv) else 2)
                    assert verify_3_colouring_independent(n, locs_orig, col_by_pair)
                else:
                    uncol_cnt += 1
            expected_uncol = 1 if n == 5 else 2
            assert uncol_cnt == expected_uncol, f"Self-test uncol count mismatch at n={n}!"

        if n in (6, 7):
            for canon, (poly_orig, locs_orig) in seen.items():
                clocs = unpack_canon_to_locs(n, pack_canon(canon))
                poly_rec = build_poly_from_canonical_locs(n, clocs)
                verify_cell_complex(n, poly_rec)
                locs_rec = extract_local_sequences(n, poly_rec)
                assert canonical_form(n, locs_rec) == canon
                e1 = sum(1 for _ in generate_extension_paths(n, poly_orig))
                e2 = sum(1 for _ in generate_extension_paths(n, poly_rec))
                assert e1 == e2

    # Test cyclic n=10 with full cross-check of every direct-extension colouring
    cyc10 = tuple(tuple((i + t) % 10 for t in range(1, 10)) for i in range(10))
    b_cyc10 = pack_canon(canonical_form(10, cyc10))
    ec, dh, bh, vc, ulist = process_single_parent_n10(-1, b_cyc10, cross_check_direct=True)
    assert vc == ec and len(ulist) == 0 and ec > 0
    print(
        f"Self-tests PASSED in {time.perf_counter() - t0:.2f}s "
        f"(n=5,6 solver exactness, n=6,7 cell-complex reconstruction, "
        f"cyclic n=10->11 full cross-check: {ec} exts, {dh} direct, {bh} bt).",
        flush=True,
    )


# ---------------------------------------------------------------------------
# 6. Cache / load all 312,356 canonical n=10 classes
# ---------------------------------------------------------------------------

def load_or_generate_n10_classes():
    """
    Load the 312,356 packed canonical n=10 classes from `n10_classes.bin`,
    or generate them via n=3..9 -> Pool(6) n=10 enumeration and cache to disk.
    """
    expected_bytes = EXPECTED_N10_CLASSES * PACKED_N10_LEN
    if os.path.exists(N10_CACHE_FILE) and os.path.getsize(N10_CACHE_FILE) == expected_bytes:
        print(f"Loading cached {EXPECTED_N10_CLASSES} canonical n=10 classes from {N10_CACHE_FILE}...", flush=True)
        with open(N10_CACHE_FILE, "rb") as f:
            raw = f.read()
        packed = [raw[i:i + PACKED_N10_LEN] for i in range(0, expected_bytes, PACKED_N10_LEN)]
        assert len(packed) == EXPECTED_N10_CLASSES
        return packed, 0.0

    print(f"Generating all {EXPECTED_N10_CLASSES} canonical n=10 classes (using {MAX_WORKERS} workers)...", flush=True)
    t0 = time.perf_counter()
    literature = {3: 1, 4: 1, 5: 1, 6: 4, 7: 11, 8: 135, 9: 4382}
    current_classes = [(base_arrangement_n2(), None)]
    for n in range(3, 10):
        seen = {}
        for poly, plocs in current_classes:
            for path, lines in generate_extension_paths(n - 1, poly):
                new_poly = build_extension(n - 1, poly, path, lines)
                locs = extract_local_sequences(n, new_poly)
                canon = canonical_form(n, locs)
                if canon not in seen:
                    seen[canon] = (new_poly, locs)
        assert len(seen) == literature[n], f"Count mismatch at n={n}: {len(seen)} != {literature[n]}"
        current_classes = [seen[k] for k in sorted(seen.keys())]
        print(f"  n={n}: {len(current_classes)} classes (MATCH)", flush=True)

    batch_size = max(1, len(current_classes) // (MAX_WORKERS * 12))
    batches = [current_classes[i:i + batch_size] for i in range(0, len(current_classes), batch_size)]
    seen10 = set()
    ext10 = 0
    with Pool(processes=MAX_WORKERS) as pool:
        for ec, local_set in pool.imap_unordered(_worker_extend_n10, batches):
            ext10 += ec
            seen10.update(local_set)

    assert len(seen10) == EXPECTED_N10_CLASSES, (
        f"n=10 class count mismatch: got {len(seen10)}, expected {EXPECTED_N10_CLASSES}"
    )
    packed = sorted(seen10)
    assert all(len(b) == PACKED_N10_LEN for b in packed)

    tmp_path = N10_CACHE_FILE + ".tmp"
    with open(tmp_path, "wb") as f:
        for b in packed:
            f.write(b)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp_path, N10_CACHE_FILE)

    elapsed = time.perf_counter() - t0
    print(
        f"Generated and cached {len(packed)} canonical n=10 classes ({ext10} n=9->10 exts) "
        f"to {N10_CACHE_FILE} in {elapsed:.2f}s.",
        flush=True,
    )
    return packed, elapsed


# ---------------------------------------------------------------------------
# 7. Checkpoint loading and main driver
# ---------------------------------------------------------------------------

def load_checkpoints():
    done = {}
    if not os.path.exists(CHECKPOINT_FILE):
        return done
    with open(CHECKPOINT_FILE, "r") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
                done[rec["batch_id"]] = rec
            except json.JSONDecodeError:
                # Ignore any partial line from an interrupted write
                continue
    return done


def main():
    t_wall_start = time.perf_counter()
    print("=" * 84, flush=True)
    print("n = 11 Exhaustive Projective Arrangement 3-Colourability Checker", flush=True)
    print(f"Workers: {MAX_WORKERS} | Batch size: {BATCH_SIZE} | K_parent_cols: {K_PARENT_COLS}", flush=True)
    print("=" * 84, flush=True)

    run_self_tests()
    packed_n10, t_n10_gen = load_or_generate_n10_classes()

    # Build batch list
    batches = []
    batch_id = 0
    for start_idx in range(0, len(packed_n10), BATCH_SIZE):
        batches.append((batch_id, start_idx, packed_n10[start_idx:start_idx + BATCH_SIZE]))
        batch_id += 1
    total_batches = len(batches)

    done = load_checkpoints()
    pending = [b for b in batches if b[0] not in done]

    print(
        f"Batches: {total_batches} total, {len(done)} already checkpointed, {len(pending)} remaining.",
        flush=True,
    )

    t_sweep_start = time.perf_counter()
    completed_this_run = 0
    parents_this_run = 0

    if pending:
        with open(CHECKPOINT_FILE, "a") as ckpt_f:
            with Pool(processes=MAX_WORKERS) as pool:
                for rec in pool.imap_unordered(_worker_batch_n11, pending):
                    done[rec["batch_id"]] = rec
                    ckpt_f.write(json.dumps(rec) + "\n")
                    ckpt_f.flush()
                    os.fsync(ckpt_f.fileno())

                    completed_this_run += 1
                    parents_this_run += rec["parents"]

                    if (
                        completed_this_run <= 3
                        or completed_this_run % 5 == 0
                        or len(done) == total_batches
                        or rec["uncolourable"]
                    ):
                        dt = time.perf_counter() - t_sweep_start
                        rate = parents_this_run / dt if dt > 0 else 0.0
                        done_parents = sum(r["parents"] for r in done.values())
                        rem_parents = EXPECTED_N10_CLASSES - done_parents
                        eta_s = rem_parents / rate if rate > 0 else 0.0
                        tot_ext_so_far = sum(r["extensions"] for r in done.values())
                        tot_uncol_so_far = sum(len(r["uncolourable"]) for r in done.values())
                        tot_bt_so_far = sum(r["bt_hits"] for r in done.values())
                        print(
                            f"[{len(done):3d}/{total_batches}] parents={done_parents:6d}/{EXPECTED_N10_CLASSES} "
                            f"({100.0 * done_parents / EXPECTED_N10_CLASSES:5.1f}%) | "
                            f"exts={tot_ext_so_far:11,d} | uncol={tot_uncol_so_far} | "
                            f"bt={100.0 * tot_bt_so_far / max(1, tot_ext_so_far):4.1f}% | "
                            f"rate={rate:6.1f} p/s | ETA={eta_s / 60.0:5.1f} min",
                            flush=True,
                        )
                        if rec["uncolourable"]:
                            print(
                                f"  !!! FOUND {len(rec['uncolourable'])} NON-3-COLOURABLE n=11 EXTENSION(S) "
                                f"IN BATCH {rec['batch_id']} !!!",
                                flush=True,
                            )

    t_sweep_wall = time.perf_counter() - t_sweep_start

    # Aggregate final statistics across all batches
    assert len(done) == total_batches, f"Missing batches: {len(done)} != {total_batches}"
    total_parents = 0
    total_extensions = 0
    total_direct = 0
    total_bt = 0
    total_verified = 0
    total_cpu_s = 0.0
    all_uncolourable = []

    for bid in range(total_batches):
        r = done[bid]
        total_parents += r["parents"]
        total_extensions += r["extensions"]
        total_direct += r["direct_hits"]
        total_bt += r["bt_hits"]
        total_verified += r["verified"]
        total_cpu_s += r["elapsed_s"]
        if r["uncolourable"]:
            all_uncolourable.extend(r["uncolourable"])

    assert total_parents == EXPECTED_N10_CLASSES, f"Parent count mismatch: {total_parents}"
    assert total_verified + len(all_uncolourable) == total_extensions, "Accounting mismatch!"

    t_wall_total = time.perf_counter() - t_wall_start

    # Write results_n11.txt
    lines_out = [
        "Projective Arrangement Graphs (n = 11): Exhaustive 3-Colourability Results",
        "=" * 84,
        "Method:",
        "  - Enumerate all 312,356 canonical simple projective arrangements of n = 10",
        "    pseudolines (OEIS A006248 exact match).",
        "  - Reconstruct each parent's S^2 cell complex and generate ALL antipodal",
        "    geodesic half-cycles (every single-element extension to n = 11; no",
        "    canonical deduplication needed since duplicates are harmless).",
        f"  - Decide 3-colourability of every 55-vertex, 4-regular n = 11 arrangement",
        f"    graph using K = {K_PARENT_COLS} independently verified parent colourings (bit-parallel",
        "    direct extension) + exact 55-bit backtracking solver on all remaining cases.",
        "  - Independently verify EVERY 3-colouring found (parent 90 edges + 30 new edges",
        "    for direct extensions; full 110 edges on `locs11` for all backtracking hits).",
        "  - Re-confirm any uncolourable extension from scratch using both reference",
        "    `solve_3_colouring` and `brute_force_is_3_colourable`.",
        "=" * 84,
        f"n = 10 canonical parents processed: {total_parents:,d}",
        f"n = 11 extensions tested:           {total_extensions:,d}",
        f"  Average extensions per parent:    {total_extensions / total_parents:.2f}",
        f"  3-colourable (independently ver): {total_verified:,d}",
        f"    - via direct parent extension:  {total_direct:,d} ({100.0 * total_direct / total_extensions:.2f}%)",
        f"    - via exact backtracking:       {total_bt:,d} ({100.0 * total_bt / total_extensions:.2f}%)",
        f"  NOT 3-colourable (confirmed):     {len(all_uncolourable):,d}",
        "=" * 84,
        f"Worker processes used:              {MAX_WORKERS}",
        f"n=10 generation time (this run):    {t_n10_gen:.2f}s",
        f"n=11 sweep CPU time (sum batches):  {total_cpu_s:.2f}s ({total_cpu_s / 60.0:.2f} min)",
        f"n=11 sweep wall time (this run):    {t_sweep_wall:.2f}s ({t_sweep_wall / 60.0:.2f} min)",
        f"Total wall time (this run):         {t_wall_total:.2f}s ({t_wall_total / 60.0:.2f} min)",
        "=" * 84,
    ]

    if all_uncolourable:
        lines_out.append(f"NON-3-COLOURABLE n = 11 ARRANGEMENTS ({len(all_uncolourable)} found):")
        for idx_u, item in enumerate(all_uncolourable, 1):
            lines_out.append(f"  Counterexample #{idx_u} (from n=10 parent index {item['parent_idx']}):")
            for li, seq in enumerate(item["locs11"]):
                lines_out.append(f"    line {li:2d}: {seq}")
    else:
        lines_out.append(
            "VERDICT: ALL simple projective arrangements of n = 11 pseudolines are properly 3-colourable "
            "(0 counterexamples across all single-element extensions of all 312,356 n = 10 classes)."
        )

    with open(RESULTS_FILE, "w") as f:
        f.write("\n".join(lines_out) + "\n")

    print("\n".join(lines_out), flush=True)
    print(f"Wrote {RESULTS_FILE}", flush=True)


if __name__ == "__main__":
    main()
