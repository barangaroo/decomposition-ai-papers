#!/usr/bin/env python3
"""
Independent exhaustive enumeration of simple projective arrangements of n pseudolines
for n = 3..10 via single-element extensions on the S^2 cell complex (tope polygons),
canonicalization via local sequences, and exact backtracking 3-colouring with
independent verification of every colouring found.

Uses Python standard library only.
"""

import sys as _sys
if not __debug__:
    _sys.exit("Verification requires assertions; do not run with python -O.")
import os
import time
from collections import deque
from multiprocessing import Pool


# ---------------------------------------------------------------------------
# 1. Cell complex on S^2 (double cover of RP^2) and single-element extensions
# ---------------------------------------------------------------------------

def base_arrangement_n2():
    """2 pseudolines on S^2: 4 digons with masks 0..3."""
    return {
        0: (0, 1),
        1: (0, 1),
        2: (0, 1),
        3: (0, 1),
    }


def verify_cell_complex(n, poly):
    """Verify antipodal symmetry, Euler count, and edge-adjacency consistency."""
    expected_cells = n * (n - 1) + 2
    assert len(poly) == expected_cells, f"Expected {expected_cells} cells, got {len(poly)}"
    full = (1 << n) - 1
    for mask, p in poly.items():
        anti = mask ^ full
        assert anti in poly, "Missing antipodal cell"
        pa = poly[anti]
        assert len(pa) == len(p), "Antipodal polygon length mismatch"
        rev = p[::-1]
        k = len(p)
        idx0 = pa.index(rev[0])
        for t in range(k):
            assert pa[(idx0 + t) % k] == rev[t], "Antipodal reversal mismatch"
        for idx, line in enumerate(p):
            nb = mask ^ (1 << line)
            assert nb in poly, "Missing neighbor across edge"
            pnb = poly[nb]
            nb_idx = pnb.index(line)
            prev_l = p[(idx - 1) % k]
            next_l = p[(idx + 1) % k]
            knb = len(pnb)
            assert pnb[(nb_idx - 1) % knb] == next_l, "Edge orientation mismatch (prev)"
            assert pnb[(nb_idx + 1) % knb] == prev_l, "Edge orientation mismatch (next)"


def extract_local_sequences(n, poly):
    """
    Extract for each line i in 0..n-1 the cyclic local sequence of length n-1
    in which line i meets the other n-1 lines.
    """
    starts = [None] * n
    remaining = n
    for mask, p in poly.items():
        for line in p:
            if starts[line] is None and ((mask >> line) & 1) == 0:
                starts[line] = mask
                remaining -= 1
                if remaining == 0:
                    break
        if remaining == 0:
            break

    full = (1 << n) - 1
    locs = []
    for i in range(n):
        c0 = starts[i]
        cur = c0
        seq = []
        for _ in range(n - 1):
            p = poly[cur]
            idx = p.index(i)
            nxt = p[(idx + 1) % len(p)]
            seq.append(nxt)
            cur ^= (1 << nxt)
        assert cur == ((c0 ^ full) ^ (1 << i)), "Local sequence walk did not close antipodally"
        locs.append(tuple(seq))
    return tuple(locs)


def build_extension(n, poly, path, lines):
    """
    Given an n-line cell complex `poly` and a geodesic half-cycle
    `path` = [c_0, c_1, ..., c_n = bar(c_0)] crossing `lines` = [l_0, ..., l_{n-1}],
    split the 2n cells of the cycle and assign signs to all remaining cells.
    Returns the (n+1)-line cell complex.
    """
    full = (1 << n) - 1
    new_bit = 1 << n

    half = path[:-1]
    cycle_cells = half + [c ^ full for c in half]
    cycle_lines = lines + lines
    in_cycle = set(cycle_cells)

    new_poly = {}
    side = {}
    queue = []
    two_n = 2 * n

    for t in range(two_n):
        c = cycle_cells[t]
        l_in = cycle_lines[t - 1]
        l_out = cycle_lines[t]
        p = poly[c]
        plen = len(p)
        ia = p.index(l_in)
        ib = p.index(l_out)

        left_edges = []
        k = (ib + 1) % plen
        while k != ia:
            e = p[k]
            left_edges.append(e)
            nb = c ^ (1 << e)
            if nb not in side:
                side[nb] = new_bit
                queue.append(nb)
            k = (k + 1) % plen
        new_poly[c | new_bit] = (l_out,) + tuple(left_edges) + (l_in, n)

        right_edges = []
        k = (ia + 1) % plen
        while k != ib:
            e = p[k]
            right_edges.append(e)
            nb = c ^ (1 << e)
            if nb not in side:
                side[nb] = 0
                queue.append(nb)
            k = (k + 1) % plen
        new_poly[c] = (l_in,) + tuple(right_edges) + (l_out, n)

    while queue:
        u = queue.pop()
        s = side[u]
        pu = poly[u]
        new_poly[u | s] = pu
        for e in pu:
            nb = u ^ (1 << e)
            if nb not in in_cycle and nb not in side:
                side[nb] = s
                queue.append(nb)

    return new_poly


def extend_local_sequences_direct(n, poly, parent_locs, path, lines):
    """
    Compute the (n+1) local sequences of an extension directly from the parent's
    cell complex `poly`, `parent_locs`, and half-cycle `(path, lines)` without
    building the (n+1)-line cell complex. Valid for n >= 4.
    """
    m1 = n - 1
    new_locs = [None] * (n + 1)
    for t in range(n):
        i = lines[t]
        p = poly[path[t]]
        idx = p.index(i)
        a = p[idx - 1]
        b = p[(idx + 1) % len(p)]
        seq = parent_locs[i]
        ia = seq.index(a)
        ib = seq.index(b)
        if (ia + 1) % m1 == ib:
            pos = ia + 1
        else:
            pos = ib + 1
        new_locs[i] = seq[:pos] + (n,) + seq[pos:]
    new_locs[n] = tuple(lines)
    return tuple(new_locs)


def generate_extension_paths(n, poly):
    """
    Yield every geodesic half-cycle `(path, lines)` corresponding to a
    single-element extension of `poly`, generating each unoriented pseudoline once.
    """
    full = (1 << n) - 1
    starts = []
    for c0, p in poly.items():
        if (c0 & 1) == 0 and 0 in p:
            partner = (c0 ^ full) ^ 1
            if c0 < partner:
                starts.append(c0)

    for c0 in starts:
        target = c0 ^ full
        c1 = c0 ^ 1
        path = [c0, c1]
        lines = [0]

        def dfs(u):
            if u == target:
                yield list(path), list(lines)
                return
            diff = u ^ target
            for l in poly[u]:
                if (diff >> l) & 1:
                    nxt = u ^ (1 << l)
                    path.append(nxt)
                    lines.append(l)
                    yield from dfs(nxt)
                    path.pop()
                    lines.pop()

        yield from dfs(c1)


# ---------------------------------------------------------------------------
# 2. Canonical form from local sequences
# ---------------------------------------------------------------------------

def canonical_form_from_cell_complex(n, poly):
    """
    Reference canonical form computed directly by walking the S^2 cell complex
    from all 4*n*(n-1) oriented flags (cell c, edge idx in poly[c]).
    Used to cross-check the fast local-sequence canonicalizer on small n.
    """
    if n == 3:
        return ((2,), (1,))
    best = None
    for c, p in poly.items():
        plen = len(p)
        for idx in range(plen):
            l0 = p[idx]
            l1 = p[idx - 1]
            inv = [l0, l1]
            c_before = [None] * n
            c_before[1] = c ^ (1 << l1)
            cur = c
            for k in range(2, n):
                pk = poly[cur]
                i0 = pk.index(l0)
                lk = pk[(i0 + 1) % len(pk)]
                inv.append(lk)
                c_before[k] = cur
                cur = cur ^ (1 << lk)
            rank = [0] * n
            for k in range(1, n):
                rank[inv[k]] = k
            seqs = []
            for k in range(1, n):
                lk = inv[k]
                u = c_before[k]
                seq = []
                for _ in range(n - 2):
                    pu = poly[u]
                    ik = pu.index(lk)
                    nxt = pu[(ik + 1) % len(pu)]
                    seq.append(rank[nxt])
                    u = u ^ (1 << nxt)
                seqs.append(tuple(seq))
            cand = tuple(seqs)
            if best is None or cand < best:
                best = cand
    return best


def canonical_form(n, locs):
    """
    Exact canonical form of a simple projective arrangement of n pseudolines
    computed purely from its local sequences `locs` (tuple of n cyclic tuples).
    Returns the lexicographically minimum tuple (seq_1, ..., seq_{n-1}) over all
    4*n*(n-1) relabellings induced by choosing a start line l0, start crossing l1,
    direction along l0, and direction along l1.

    Uses exact triangle-first pruning: any flag where (l0, l1, l2) forms a triangle
    has s1[0] == 2 (the absolute minimum possible value of s1[0]), so non-triangle
    flags can never beat a triangle flag. Falls back to all flags if none exist.
    """
    if n == 3:
        return ((2,), (1,))

    m1 = n - 1
    pos_in = []
    for i in range(n):
        d = [0] * n
        for idx, x in enumerate(locs[i]):
            d[x] = idx
        pos_in.append(d)

    best = None
    best0 = None
    rank = [0] * n
    pos1 = [0] * n

    # Fast pass: only flags where (l0, l1, l2) forms a triangle (so s1[0] == 2).
    for triangle_only in (True, False):
        if not triangle_only and best is not None:
            break
        for l0 in range(n):
            loc0 = locs[l0]
            for d_sign in (1, -1):
                for start in range(m1):
                    l1 = loc0[start]
                    l2 = loc0[(start + d_sign) % m1]
                    loc1 = locs[l1]
                    p10 = pos_in[l1][l0]
                    fwd_next = loc1[(p10 + 1) % m1]
                    rev_next = loc1[(p10 - 1) % m1]

                    if triangle_only:
                        has_fwd = (fwd_next == l2)
                        has_rev = (rev_next == l2)
                        if not (has_fwd or has_rev):
                            continue
                        dirs = ()
                        if has_fwd and has_rev:
                            dirs = (1, -1)
                        elif has_fwd:
                            dirs = (1,)
                        else:
                            dirs = (-1,)
                    else:
                        dirs = (1, -1)

                    # Build inv and rank for this (l0, start, d_sign)
                    inv = [l0]
                    if d_sign == 1:
                        for t in range(m1):
                            x = loc0[(start + t) % m1]
                            inv.append(x)
                            rank[x] = t + 1
                    else:
                        for t in range(m1):
                            x = loc0[(start - t) % m1]
                            inv.append(x)
                            rank[x] = t + 1
                    rank[l0] = 0

                    inv2 = inv[2]
                    inv3 = inv[3]

                    for direction_idx in dirs:
                        if direction_idx == 1:
                            s1 = tuple(rank[loc1[(p10 + t) % m1]] for t in range(1, m1))
                        else:
                            s1 = tuple(rank[loc1[(p10 - t) % m1]] for t in range(1, m1))

                        if best0 is not None and s1 > best0:
                            continue

                        equal_so_far = (best0 is not None and s1 == best0)
                        for idx_v, v in enumerate(s1):
                            pos1[v] = idx_v

                        cand = [s1]
                        worse = False
                        p1_2 = pos1[2]
                        p1_3 = pos1[3]

                        for k in range(2, n):
                            lk = inv[k]
                            lock = locs[lk]
                            pk0 = pos_in[lk][l0]
                            if k == 2:
                                m_inv = inv3
                                want_1_before_m = (p1_2 < p1_3)
                            else:
                                m_inv = inv2
                                want_1_before_m = (p1_2 < pos1[k])

                            o1 = (pos_in[lk][l1] - pk0) % m1
                            om = (pos_in[lk][m_inv] - pk0) % m1
                            if (o1 < om) == want_1_before_m:
                                sk = tuple(rank[lock[(pk0 + t) % m1]] for t in range(1, m1))
                            else:
                                sk = tuple(rank[lock[(pk0 - t) % m1]] for t in range(1, m1))

                            if equal_so_far:
                                bk = best[k - 1]
                                if sk > bk:
                                    worse = True
                                    break
                                elif sk < bk:
                                    equal_so_far = False
                            cand.append(sk)

                        if not worse:
                            best = tuple(cand)
                            best0 = best[0]

    return best


def pack_canon(canon):
    """Pack canonical tuple of (n-1) tuples of length (n-2) into compact bytes."""
    buf = bytearray()
    for s in canon:
        buf.extend(s)
    return bytes(buf)


def unpack_canon_to_locs(n, b):
    """Unpack compact bytes back into full canonical local sequences of length n."""
    m2 = n - 2
    locs = [tuple(range(1, n))]
    off = 0
    for _ in range(n - 1):
        locs.append((0,) + tuple(b[off:off + m2]))
        off += m2
    return tuple(locs)


# ---------------------------------------------------------------------------
# 3. Projective arrangement graph and exact 3-colouring solver
# ---------------------------------------------------------------------------

def build_arrangement_graph(n, locs):
    """
    Build the projective arrangement graph from local sequences.
    Vertices: 0 .. n(n-1)/2 - 1 corresponding to unordered pairs (i, j), i < j.
    """
    pair_to_vid = {}
    vid_to_pair = []
    vid = 0
    for i in range(n):
        for j in range(i + 1, n):
            pair_to_vid[(i, j)] = vid
            vid_to_pair.append((i, j))
            vid += 1

    adj_sets = [set() for _ in range(vid)]
    for i in range(n):
        seq = locs[i]
        m = len(seq)
        for t in range(m):
            a = seq[t]
            b = seq[(t + 1) % m]
            u = pair_to_vid[(i, a) if i < a else (a, i)]
            v = pair_to_vid[(i, b) if i < b else (b, i)]
            if u != v:
                adj_sets[u].add(v)
                adj_sets[v].add(u)

    adj = [tuple(sorted(s)) for s in adj_sets]
    return vid, adj, pair_to_vid, vid_to_pair


BIT_TO_COLORS = (
    (),
    (0,),
    (1,),
    (0, 1),
    (2,),
    (0, 2),
    (1, 2),
    (0, 1, 2),
)
POPCOUNT = (0, 1, 1, 2, 1, 2, 2, 3)


def solve_3_colouring(num_v, adj):
    """
    Exact backtracking 3-colouring solver with bitmask forward checking,
    unit propagation, triangle symmetry breaking, and MRV+DSATUR branching.
    Returns a list of colours in {0, 1, 2} of length num_v, or None if uncolourable.
    """
    if num_v == 0:
        return []

    avail = [7] * num_v
    color = [-1] * num_v

    tri = None
    for u in range(num_v):
        au = adj[u]
        au_set = set(au)
        for v in au:
            if v > u:
                for w in adj[v]:
                    if w > v and w in au_set:
                        tri = (u, v, w)
                        break
            if tri is not None:
                break
        if tri is not None:
            break

    trail_avail = []
    trail_color = []

    def assign_and_propagate(start_pairs):
        mark_a = len(trail_avail)
        mark_c = len(trail_color)
        queue = list(start_pairs)
        qhead = 0
        while qhead < len(queue):
            u, c = queue[qhead]
            qhead += 1
            if color[u] != -1:
                if color[u] != c:
                    while len(trail_color) > mark_c:
                        color[trail_color.pop()] = -1
                    while len(trail_avail) > mark_a:
                        w, old_m = trail_avail.pop()
                        avail[w] = old_m
                    return None
                continue
            bit = 1 << c
            if not (avail[u] & bit):
                while len(trail_color) > mark_c:
                    color[trail_color.pop()] = -1
                while len(trail_avail) > mark_a:
                    w, old_m = trail_avail.pop()
                    avail[w] = old_m
                return None
            color[u] = c
            trail_color.append(u)
            for nb in adj[u]:
                if color[nb] != -1:
                    if color[nb] == c:
                        while len(trail_color) > mark_c:
                            color[trail_color.pop()] = -1
                        while len(trail_avail) > mark_a:
                            w, old_m = trail_avail.pop()
                            avail[w] = old_m
                        return None
                    continue
                m = avail[nb]
                if m & bit:
                    nm = m ^ bit
                    trail_avail.append((nb, m))
                    avail[nb] = nm
                    if nm == 0:
                        while len(trail_color) > mark_c:
                            color[trail_color.pop()] = -1
                        while len(trail_avail) > mark_a:
                            w, old_m = trail_avail.pop()
                            avail[w] = old_m
                        return None
                    if nm == 1:
                        queue.append((nb, 0))
                    elif nm == 2:
                        queue.append((nb, 1))
                    elif nm == 4:
                        queue.append((nb, 2))
        return (mark_a, mark_c)

    def rollback(marks):
        mark_a, mark_c = marks
        while len(trail_color) > mark_c:
            color[trail_color.pop()] = -1
        while len(trail_avail) > mark_a:
            w, old_m = trail_avail.pop()
            avail[w] = old_m

    if tri is not None:
        init_pairs = [(tri[0], 0), (tri[1], 1), (tri[2], 2)]
    else:
        init_pairs = [(0, 0), (adj[0][0], 1)] if adj[0] else [(0, 0)]

    if assign_and_propagate(init_pairs) is None:
        return None

    def backtrack():
        best_v = -1
        best_dom = 4
        best_sat = -1
        for v in range(num_v):
            if color[v] == -1:
                d = POPCOUNT[avail[v]]
                if d < best_dom:
                    best_dom = d
                    best_v = v
                    sat = 0
                    for nb in adj[v]:
                        if color[nb] != -1:
                            sat += 1
                    best_sat = sat
                elif d == best_dom:
                    sat = 0
                    for nb in adj[v]:
                        if color[nb] != -1:
                            sat += 1
                    if sat > best_sat:
                        best_sat = sat
                        best_v = v
        if best_v == -1:
            return True

        m = avail[best_v]
        for c in BIT_TO_COLORS[m]:
            marks = assign_and_propagate([(best_v, c)])
            if marks is not None:
                if backtrack():
                    return True
                rollback(marks)
        return False

    if backtrack():
        return list(color)
    return None


def verify_3_colouring_independent(n, locs, colouring_by_pair):
    """
    Completely independent verifier for a 3-colouring of the projective
    arrangement graph defined by `locs`.
    `colouring_by_pair` maps (i, j) with 0 <= i < j < n to a colour in {0, 1, 2}.
    """
    expected_v = n * (n - 1) // 2
    if len(colouring_by_pair) != expected_v:
        return False
    for i in range(n):
        for j in range(i + 1, n):
            if colouring_by_pair.get((i, j), None) not in (0, 1, 2):
                return False

    if len(locs) != n:
        return False
    for i in range(n):
        seq = locs[i]
        if len(seq) != n - 1:
            return False
        if set(seq) != set(range(n)) - {i}:
            return False
        for t in range(n - 1):
            a = seq[t]
            b = seq[(t + 1) % (n - 1)]
            p1 = (i, a) if i < a else (a, i)
            p2 = (i, b) if i < b else (b, i)
            if colouring_by_pair[p1] == colouring_by_pair[p2]:
                return False
    return True


def brute_force_is_3_colourable(num_v, adj):
    """
    Dead-simple second exact solver (no unit propagation) used to independently
    confirm every UNCOLOURABLE verdict.
    """
    color = [-1] * num_v
    order = []
    seen = [False] * num_v
    for start in range(num_v):
        if not seen[start]:
            q = deque([start])
            seen[start] = True
            while q:
                u = q.popleft()
                order.append(u)
                for nb in adj[u]:
                    if not seen[nb]:
                        seen[nb] = True
                        q.append(nb)

    def rec(idx):
        if idx == num_v:
            return True
        u = order[idx]
        max_c = 1 if idx == 0 else 3
        for c in range(max_c):
            ok = True
            for nb in adj[u]:
                if color[nb] == c:
                    ok = False
                    break
            if ok:
                color[u] = c
                if rec(idx + 1):
                    return True
                color[u] = -1
        return False

    return rec(0)


# ---------------------------------------------------------------------------
# 4. Multiprocessing workers for n=9 and n=10
# ---------------------------------------------------------------------------

def _worker_extend_n10(parent_batch):
    """Worker: generate all n=10 canonical forms (packed bytes) from a batch of n=9 parents."""
    local_seen = set()
    ext_count = 0
    for poly, parent_locs in parent_batch:
        for path, lines in generate_extension_paths(9, poly):
            ext_count += 1
            locs10 = extend_local_sequences_direct(9, poly, parent_locs, path, lines)
            canon10 = canonical_form(10, locs10)
            local_seen.add(pack_canon(canon10))
    return ext_count, local_seen


def _worker_colour_batch(args):
    """Worker: solve & independently verify 3-colourability for a batch of packed canonical forms."""
    n, packed_list = args
    col_ok = 0
    ver_ok = 0
    uncol = []
    for b in packed_list:
        locs = unpack_canon_to_locs(n, b)
        num_v, adj, _, vid_to_pair = build_arrangement_graph(n, locs)
        col = solve_3_colouring(num_v, adj)
        if col is not None:
            col_by_pair = {vid_to_pair[v]: col[v] for v in range(num_v)}
            if not verify_3_colouring_independent(n, locs, col_by_pair):
                raise AssertionError(f"Independent verifier FAILED at n={n}!")
            col_ok += 1
            ver_ok += 1
        else:
            if brute_force_is_3_colourable(num_v, adj):
                raise AssertionError(f"Brute-force solver found colouring missed by main solver at n={n}!")
            uncol.append(b)
    return col_ok, ver_ok, uncol


# ---------------------------------------------------------------------------
# 5. Main enumeration loop for n = 3..10
# ---------------------------------------------------------------------------

def main():
    t_total = time.perf_counter()
    literature = {3: 1, 4: 1, 5: 1, 6: 4, 7: 11, 8: 135, 9: 4382, 10: 312356}
    ncpu = os.cpu_count() or 1

    current_classes = [(base_arrangement_n2(), None)]
    report_lines = []
    report_lines.append("Projective Arrangement Graphs: Enumeration & 3-Colourability Results")
    report_lines.append("Method: Single-element extensions on S^2 cell complex + local-sequence canonical form")
    report_lines.append("        Exact backtracking 3-colouring with independent verification of every colouring")
    report_lines.append("=" * 84)

    for n in range(3, 10):
        t0 = time.perf_counter()
        seen = {}  # canon -> (poly, locs)
        total_ext = 0
        for poly, parent_locs in current_classes:
            for path, lines in generate_extension_paths(n - 1, poly):
                total_ext += 1
                new_poly = build_extension(n - 1, poly, path, lines)
                if n <= 6:
                    verify_cell_complex(n, new_poly)
                locs = extract_local_sequences(n, new_poly)
                # Cross-check direct local-sequence update against cell-complex extraction
                if n >= 5 and n <= 7:
                    locs_direct = extend_local_sequences_direct(n - 1, poly, parent_locs, path, lines)
                    assert canonical_form(n, locs_direct) == canonical_form(n, locs), (
                        f"Direct local-sequence update mismatch at n={n}!"
                    )
                canon = canonical_form(n, locs)
                if n <= 6:
                    canon_ref = canonical_form_from_cell_complex(n, new_poly)
                    assert canon == canon_ref, f"Canonical form mismatch at n={n}!"
                if canon not in seen:
                    seen[canon] = (new_poly, locs)
        t_enum = time.perf_counter() - t0

        count = len(seen)
        exp = literature[n]
        assert count == exp, f"Count mismatch at n={n}: got {count}, expected {exp}"

        t1 = time.perf_counter()
        colourable = 0
        uncolourable = 0
        uncolourable_list = []
        verified_count = 0

        for canon in sorted(seen.keys()):
            poly_c, locs = seen[canon]
            num_v, adj, _, vid_to_pair = build_arrangement_graph(n, locs)
            col = solve_3_colouring(num_v, adj)
            if col is not None:
                col_by_pair = {vid_to_pair[v]: col[v] for v in range(num_v)}
                assert verify_3_colouring_independent(n, locs, col_by_pair), (
                    f"Independent colouring check FAILED at n={n}!"
                )
                colourable += 1
                verified_count += 1
            else:
                assert not brute_force_is_3_colourable(num_v, adj), (
                    f"Brute-force solver found colouring missed by main solver at n={n}!"
                )
                uncolourable += 1
                uncolourable_list.append((canon, locs))

        t_col = time.perf_counter() - t1

        line = (
            f"n={n:2d}: classes={count:6d} (lit={exp:6d}, MATCH) | "
            f"extensions={total_ext:7d} | "
            f"3-colourable={colourable:6d} (verified={verified_count:6d}), "
            f"NOT 3-colourable={uncolourable:2d} | "
            f"enum={t_enum:.2f}s, col={t_col:.2f}s"
        )
        print(line, flush=True)
        report_lines.append(line)

        if uncolourable_list:
            report_lines.append(f"  Non-3-colourable classes for n={n}:")
            for idx_u, (canon, locs) in enumerate(uncolourable_list, 1):
                canon_locs = (tuple(range(1, n)),) + tuple((0,) + s for s in canon)
                nv2, adj2, _, _ = build_arrangement_graph(n, canon_locs)
                assert solve_3_colouring(nv2, adj2) is None
                report_lines.append(f"    Class #{idx_u} (canonical local sequences):")
                for li, seq in enumerate(canon_locs):
                    report_lines.append(f"      line {li}: {list(seq)}")

        current_classes = [seen[k] for k in sorted(seen.keys())]

    # Now n = 10 using parallel workers + direct local-sequence update
    n = 10
    print(f"Starting n=10 enumeration from {len(current_classes)} parents on {ncpu} CPU cores...", flush=True)
    t0 = time.perf_counter()
    batch_size = max(1, len(current_classes) // (ncpu * 8))
    batches = [current_classes[i:i + batch_size] for i in range(0, len(current_classes), batch_size)]

    seen10 = set()
    total_ext10 = 0
    with Pool(processes=ncpu) as pool:
        for ext_c, local_set in pool.imap_unordered(_worker_extend_n10, batches):
            total_ext10 += ext_c
            seen10.update(local_set)
    t_enum10 = time.perf_counter() - t0

    count10 = len(seen10)
    exp10 = literature[10]
    assert count10 == exp10, f"Count mismatch at n=10: got {count10}, expected {exp10}"
    print(f"n=10 enumeration done in {t_enum10:.2f}s: {count10} classes (lit={exp10}, MATCH), {total_ext10} extensions", flush=True)

    # Solve and independently verify 3-colourability for all 312,356 n=10 classes in parallel
    t1 = time.perf_counter()
    packed_all = list(seen10)
    c_batch_size = max(1, len(packed_all) // (ncpu * 8))
    c_batches = [(10, packed_all[i:i + c_batch_size]) for i in range(0, len(packed_all), c_batch_size)]

    col10 = 0
    ver10 = 0
    uncol10 = []
    with Pool(processes=ncpu) as pool:
        for c_ok, v_ok, u_list in pool.imap_unordered(_worker_colour_batch, c_batches):
            col10 += c_ok
            ver10 += v_ok
            uncol10.extend(u_list)
    t_col10 = time.perf_counter() - t1

    line10 = (
        f"n={n:2d}: classes={count10:6d} (lit={exp10:6d}, MATCH) | "
        f"extensions={total_ext10:7d} | "
        f"3-colourable={col10:6d} (verified={ver10:6d}), "
        f"NOT 3-colourable={len(uncol10):2d} | "
        f"enum={t_enum10:.2f}s, col={t_col10:.2f}s"
    )
    print(line10, flush=True)
    report_lines.append(line10)

    if uncol10:
        report_lines.append(f"  Non-3-colourable classes for n=10:")
        for idx_u, b in enumerate(sorted(uncol10), 1):
            canon_locs = unpack_canon_to_locs(10, b)
            report_lines.append(f"    Class #{idx_u} (canonical local sequences):")
            for li, seq in enumerate(canon_locs):
                report_lines.append(f"      line {li}: {list(seq)}")

    elapsed = time.perf_counter() - t_total
    summary = f"Total time for n=3..10: {elapsed:.2f}s (using {ncpu} CPU cores for n=10)"
    print(summary, flush=True)
    report_lines.append("=" * 84)
    report_lines.append(summary)

    with open("results.txt", "w") as f:
        f.write("\n".join(report_lines) + "\n")
    print("Wrote results.txt", flush=True)


if __name__ == "__main__":
    main()
