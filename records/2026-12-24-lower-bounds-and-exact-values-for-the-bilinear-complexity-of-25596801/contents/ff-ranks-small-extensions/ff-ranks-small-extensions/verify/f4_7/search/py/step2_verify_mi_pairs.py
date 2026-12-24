#!/usr/bin/env python3
# [package copy] Edited for the publication bundle (otherwise identical to the search original):
#   input data are read from $F47_DATA (default ../../data/f4_7/search) and outputs written to $F47_OUT
#   (default build), both relative to verify/f4_7; worker counts come from env JOBS (default 4).
#   Optional env F47_PAIRS (e.g. "3,3 1,1") restricts the search to the listed ordered pairs (sample mode);
#   in sample mode F47_NOBAD6=0 skips the no-bad6 cross-check.
"""
Step 2: 100% Independent Python 3 stdlib verification of ALL 10 unordered pairs {M_a, M_b}
for 2-mode Mutual Intersection (MI) over S_15!

Completely independent algorithm (ZERO shared code or algorithm with C++):
  1. Directly verifies the lossless bad6 dual-codeword lemma on every weight-6 dual support
     of all 4 classes M_0..M_3 (all 399 supports), confirming bad6 pruning cannot miss any MI perm.
  2. Uses 100% lossless Double-Coset Lex-Min symmetry breaking (1-vertex, 2-vertex, 3-vertex,
     and pointwise-stabilizer bounds under L(p) <= L(p o h) for all h in Aut_semi(B), where
     L(p) = min_{g in Aut_semi(A)} g o p on order(B)) combined with a bit-sliced (4-int
     bit-parallel block countdown) bidirectional (B->A and A->B) dual-MRV + unit-propagation
     solver with O(1) incremental row & column domain tracking.
  3. Reconstructs the FULL set of MI permutations in S_15 by expanding every found double-coset
     representative under Aut_semi(A) x Aut_semi(B) (plus inverse if A == B), and verifies
     EVERY SINGLE expanded permutation directly against the raw MI definition (no disjoint
     (7,7), (7,8), or (8,7) support pairs).
  4. Independently cross-checks (M_3, M_3)=0 and (M_1, M_1)=7,920 WITHOUT bad6 pruning
     (pure S_7 + S_8 only.).
  5. Uses at most 4 worker processes via multiprocessing.Pool.

Zero third-party packages, zero floating point, Python 3.9+ stdlib only.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import json
import os
import sys
import time
from multiprocessing import Pool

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



ALL15 = (1 << 15) - 1
POPCNT15 = [bin(x).count("1") for x in range(1 << 15)]
BIT_TO_IDX = {1 << i: i for i in range(15)}


def compose(f, g):
    return tuple(f[g[i]] for i in range(15))


def invert_perm(p):
    inv = [0] * 15
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def apply_perm_mask(m, p):
    r = 0
    while m:
        lsb = m & -m
        r |= 1 << p[BIT_TO_IDX[lsb]]
        m ^= lsb
    return r


def is_mi_direct(A, B, p):
    """Direct definition check of Mutual Intersection: no disjoint (7,7), (7,8), or (8,7) pair."""
    B7 = [apply_perm_mask(s, p) for s in B["S7"]]
    B8 = [apply_perm_mask(s, p) for s in B["S8"]]
    for a in A["S7"]:
        for b in B7:
            if (a & b) == 0:
                return False
        for b in B8:
            if (a & b) == 0:
                return False
    for a in A["S8"]:
        for b in B7:
            if (a & b) == 0:
                return False
    return True


def verify_bad6_lemma_directly(classes):
    """
    Directly verify on every class B in {M_0..M_3} and every weight-6 dual support T in S_6d(B):
    for EVERY x in U = [15] \ T, there exists a codeword support b in S_7(B) U S_8(B)
    completely disjoint from T U {x}!
    This mathematically guarantees bad6 pruning is 100% lossless.
    """
    total_checked = 0
    for ci, B in enumerate(classes):
        s7_set = B["S7"]
        s8_set = B["S8"]
        for t in B["S6d"]:
            kt_s7 = [s for s in s7_set if (s & t) == 0]
            kt_s8 = [s for s in s8_set if (s & t) == 0]
            assert len(kt_s7) == 4 and len(kt_s8) == 1, f"Unexpected K_T structure in M_{ci}"
            for x in range(15):
                if (t >> x) & 1:
                    continue
                tx = t | (1 << x)
                found = any((tx & b) == 0 for b in kt_s7) or any((tx & b) == 0 for b in kt_s8)
                assert found, f"bad6 lemma FAILED for M_{ci}, t={t}, x={x}!"
            total_checked += 1
    print(f"Verified bad6 dual lemma directly on ALL 4 classes ({total_checked}/399 weight-6 dual supports).")


def build_pair_tables(A, B, use_bad6=True):
    def make_forbids(X):
        bad6 = bytearray(32768)
        bad7 = bytearray(32768)
        bad8 = bytearray(32768)
        for a in X["S7"]:
            if use_bad6:
                m = a
                while m:
                    lsb = m & -m
                    bad6[a ^ lsb] = 1
                    m ^= lsb
            comp = ALL15 ^ a
            bad8[comp] = 1
            m = comp
            while m:
                lsb = m & -m
                bad7[comp ^ lsb] = 1
                m ^= lsb
        for a in X["S8"]:
            bad7[ALL15 ^ a] = 1

        forbid6 = [0] * 32768
        forbid7 = [0] * 32768
        forbid8 = [0] * 32768
        if use_bad6:
            for m in range(32768):
                if bad6[m]:
                    t = m
                    while t:
                        lsb = t & -t
                        forbid6[m ^ lsb] |= lsb
                        t ^= lsb
        for m in range(32768):
            if bad7[m]:
                t = m
                while t:
                    lsb = t & -t
                    forbid7[m ^ lsb] |= lsb
                    t ^= lsb
            if bad8[m]:
                t = m
                while t:
                    lsb = t & -t
                    forbid8[m ^ lsb] |= lsb
                    t ^= lsb
        return forbid6, forbid7, forbid8

    f6A, f7A, f8A = make_forbids(A)
    f6B, f7B, f8B = make_forbids(B)

    fwd_blocks = []
    if use_bad6:
        for t in B["S6d"]:
            fwd_blocks.append((t, 0))
    for s in B["S7"]:
        fwd_blocks.append((s, 1))
    for s in B["S8"]:
        fwd_blocks.append((s, 2))

    rev_blocks = []
    if use_bad6:
        for t in A["S6d"]:
            rev_blocks.append((t, 0))
    for s in A["S7"]:
        rev_blocks.append((s, 1))
    for s in A["S8"]:
        rev_blocks.append((s, 2))

    return f6A, f7A, f8A, f6B, f7B, f8B, fwd_blocks, rev_blocks


def choose_order_for_double_coset(B, use_bad6=True):
    """
    Choose vertex order (v0, v1, ..., v14) of B maximizing BOTH:
      - early double-coset lex-min pruning (1-vertex, 2-vertex, 3-vertex H-bounds), AND
      - early completion of S6d / S7 blocks.
    Specifically:
      - If B has a fixed point under H (M_0 has v=2; M_2 has v=4), putting v0 = fixed point
        and v1 in the LARGEST H-orbit makes ALL |H| elements fire the 2-vertex bound right
        at the root.
      - If H is vertex-transitive (M_1, M_3), choose (v0, v1, v2) maximizing early H-images
        and S6d completions.
    """
    H = [tuple(h) for h in B["aut_semi"]]
    v_orbs = []
    seen = set()
    for v in range(15):
        if v in seen:
            continue
        o = sorted({h[v] for h in H})
        seen.update(o)
        v_orbs.append(o)
    v_orbs.sort(key=len)

    triples = []
    if len(v_orbs[0]) == 1:
        # B has a fixed vertex under H. (M_0 and M_2)
        v0 = v_orbs[0][0]
        # Pick v1 from the LARGEST orbit so the 2-vertex bound fires on the entire largest orbit.
        v1 = v_orbs[-1][0]
        # Try candidate v2 from remaining vertices (preferring those co-occurring with v0,v1 in S6d & small H-orbits)
        for v2 in range(15):
            if v2 == v0 or v2 == v1:
                continue
            triples.append((v0, v1, v2))
    else:
        flat = [v for o in v_orbs for v in o]
        for i in range(min(5, len(flat))):
            for j in range(min(5, len(flat))):
                if j == i:
                    continue
                for k in range(min(5, len(flat))):
                    if k == i or k == j:
                        continue
                    triples.append((flat[i], flat[j], flat[k]))

    best_ord = None
    best_val = -1
    for v0, v1, v2 in triples:
        order = [v0, v1, v2]
        pm = (1 << v0) | (1 << v1) | (1 << v2)
        h_trips = list({(h[v0], h[v1], h[v2]) for h in H})
        h_masks = [(1 << a) | (1 << b) | (1 << c) for a, b, c in h_trips]
        while len(order) < 15:
            bv, bs = -1, -1
            d = len(order)
            for v in range(15):
                if (pm >> v) & 1:
                    continue
                nm = pm | (1 << v)
                sc = 0
                if d <= 6:
                    for hm in h_masks:
                        if (hm & nm) == hm and ((hm >> v) & 1):
                            sc += 150
                        elif POPCNT15[hm & nm] == 2 and ((hm >> v) & 1):
                            sc += 20
                if use_bad6:
                    for t in B["S6d"]:
                        if (t & nm) == t and ((t >> v) & 1):
                            sc += 60
                        elif POPCNT15[t & nm] == 5 and ((t >> v) & 1):
                            sc += 15
                for s in B["S7"]:
                    if (s & nm) == s and ((s >> v) & 1):
                        sc += 20
                for s in B["S8"]:
                    if (s & nm) == s and ((s >> v) & 1):
                        sc += 5
                if sc > bs:
                    bs, bv = sc, v
            order.append(bv)
            pm |= 1 << bv
        pos = {v: i for i, v in enumerate(order)}
        h_sc = sum(max(0, 8 - max(pos[a], pos[b], pos[c])) ** 2 for a, b, c in h_trips)
        if use_bad6:
            blk_sc = sum(1 for t in B["S6d"] if max(pos[i] for i in range(15) if (t >> i) & 1) <= 7)
        else:
            blk_sc = sum(1 for s in B["S7"] if max(pos[i] for i in range(15) if (s >> i) & 1) <= 8)
        tot_sc = h_sc * 5 + blk_sc * 20
        if tot_sc > best_val:
            best_val = tot_sc
            best_ord = tuple(order)
    return best_ord


# Worker globals (initialized once per pair via Pool initializer)
_W_STATE = None


def _init_worker(state):
    global _W_STATE
    _W_STATE = state


def _solve_dc_job(job):
    root_oid, j0, j1, j2 = job
    (
        G,
        order,
        orb_id,
        vtx_min_G,
        min_G_given_a,
        h_orb_v0,
        h_pairs_by_v,
        ht_by_v,
        stab_h_checks,
        f_masks, f_verts, f_tabs, f_inc, fc_init,
        r_masks, r_verts, r_tabs, r_inc, rc_init,
    ) = _W_STATE

    v0, v1, v2 = order[0], order[1], order[2]
    b2i = BIT_TO_IDX
    pop15 = POPCNT15

    # Stabilizer of (j0, j1, j2) in G
    stabG = [g for g in G if g[j0] == j0 and g[j1] == j1 and g[j2] == j2]
    use_stab_h = (len(stabG) == 1 and len(stab_h_checks) > 0)

    p = [-1] * 15
    inv_p = [-1] * 15
    dom = [ALL15] * 15
    col = [ALL15] * 15
    atrail = []
    dtrail = []
    ctrail = []
    nodes = [0]
    found = []

    def elim(u, j, q):
        jbit = 1 << j
        du = dom[u]
        if du & jbit:
            nd = du ^ jbit
            if nd == 0:
                return False
            dtrail.append((u, du))
            dom[u] = nd
            if (nd & (nd - 1)) == 0:
                q.append((u, b2i[nd]))
            ubit = 1 << u
            cj = col[j]
            nc = cj ^ ubit
            if nc == 0:
                return False
            ctrail.append((j, cj))
            col[j] = nc
            if (nc & (nc - 1)) == 0:
                q.append((b2i[nc], j))
        return True

    # Apply 1-vertex bound right at the root for all u in h_orb_v0: vtx_min_G[p[u]] >= j0
    init_q = []
    forb_v0 = 0
    for j in range(15):
        if vtx_min_G[j] < j0:
            forb_v0 |= 1 << j
    if forb_v0:
        for u in h_orb_v0:
            fm = forb_v0 & dom[u]
            while fm:
                lsb = fm & -fm
                jj = b2i[lsb]
                fm ^= lsb
                if not elim(u, jj, init_q):
                    return 0, []

    def prop(seed_pairs, uB, uA, fc0, fc1, fc2, fc3, rc0, rc1, rc2, rc3):
        q = list(seed_pairs)
        qh = 0
        while qh < len(q):
            v, j = q[qh]
            qh += 1
            pv = p[v]
            if pv != -1:
                if pv == j:
                    continue
                return None
            if inv_p[j] != -1:
                return None
            jbit = 1 << j
            if not (dom[v] & jbit):
                return None
            vbit = 1 << v
            p[v] = j
            inv_p[j] = v
            uB |= vbit
            uA |= jbit
            atrail.append((v, j))

            # 2-vertex double-coset bound: for each distinct (a, b) = (h[v0], h[v1]) touching v.
            for a, b in h_pairs_by_v[v]:
                pa = p[a]
                if pa != -1 and vtx_min_G[pa] == j0:
                    mg = min_G_given_a[pa]  # tuple of min_{g: g[pa]==j0} g[jj]
                    pb = p[b]
                    if pb != -1:
                        if mg[pb] < j1:
                            return None
                    else:
                        db = dom[b]
                        tm = db
                        while tm:
                            lsb = tm & -tm
                            jb = b2i[lsb]
                            tm ^= lsb
                            if mg[jb] < j1:
                                if not elim(b, jb, q):
                                    return None

            # 3-vertex double-coset bound: for each distinct (a, b, c) = (h[v0], h[v1], h[v2]) touching v.
            for a, b, c in ht_by_v[v]:
                pa, pb, pc = p[a], p[b], p[c]
                if pa != -1 and pb != -1 and pc != -1:
                    if orb_id[(pa * 15 + pb) * 15 + pc] < root_oid:
                        return None
                elif pa != -1 and pb != -1:
                    dc = dom[c]
                    base = (pa * 15 + pb) * 15
                    tm = dc
                    while tm:
                        lsb = tm & -tm
                        jc = b2i[lsb]
                        tm ^= lsb
                        if orb_id[base + jc] < root_oid:
                            if not elim(c, jc, q):
                                return None
                elif pa != -1 and pc != -1:
                    db = dom[b]
                    base = pa * 225 + pc
                    tm = db
                    while tm:
                        lsb = tm & -tm
                        jb = b2i[lsb]
                        tm ^= lsb
                        if orb_id[base + jb * 15] < root_oid:
                            if not elim(b, jb, q):
                                return None
                elif pb != -1 and pc != -1:
                    da = dom[a]
                    base = pb * 15 + pc
                    tm = da
                    while tm:
                        lsb = tm & -tm
                        ja = b2i[lsb]
                        tm ^= lsb
                        if orb_id[ja * 225 + base] < root_oid:
                            if not elim(a, ja, q):
                                return None

            # Stabilizer check when |Stab_G(j0,j1,j2)| == 1
            if use_stab_h:
                for uk, huk in stab_h_checks:
                    if v == uk or v == huk:
                        pu, phu = p[uk], p[huk]
                        if pu != -1 and phu != -1:
                            if phu < pu:
                                return None
                        elif pu != -1:
                            badm = dom[huk] & ((1 << pu) - 1)
                            while badm:
                                lsb = badm & -badm
                                jj = b2i[lsb]
                                badm ^= lsb
                                if not elim(huk, jj, q):
                                    return None
                        elif phu != -1:
                            badm = dom[uk] & (ALL15 ^ ((1 << phu) - 1))
                            while badm:
                                lsb = badm & -badm
                                jj = b2i[lsb]
                                badm ^= lsb
                                if not elim(uk, jj, q):
                                    return None

            # All-different removal (incremental on both row dom[] and column col[])
            rem_u = col[j] ^ vbit
            while rem_u:
                lsb = rem_u & -rem_u
                u = b2i[lsb]
                rem_u ^= lsb
                du = dom[u]
                nd = du ^ jbit
                if nd == 0:
                    return None
                dtrail.append((u, du))
                dom[u] = nd
                if (nd & (nd - 1)) == 0:
                    q.append((u, b2i[nd]))

            rem_j = dom[v] ^ jbit
            while rem_j:
                lsb = rem_j & -rem_j
                jj = b2i[lsb]
                rem_j ^= lsb
                cj = col[jj]
                nc = cj ^ vbit
                if nc == 0:
                    return None
                ctrail.append((jj, cj))
                col[jj] = nc
                if (nc & (nc - 1)) == 0:
                    q.append((b2i[nc], jj))

            # Bit-sliced decrement on forward blocks (B -> A)
            remB = ALL15 ^ uB
            fm = f_inc[v]
            b0 = fm & ~fc0
            fc0 ^= fm
            b1 = b0 & ~fc1
            fc1 ^= b0
            b2 = b1 & ~fc2
            fc2 ^= b1
            fc3 ^= b2

            jd = fm & ~fc0 & ~fc1 & ~fc2 & ~fc3
            while jd:
                lsb = jd & -jd
                bi = lsb.bit_length() - 1
                jd ^= lsb
                im = 0
                for x in f_verts[bi]:
                    im |= 1 << p[x]
                if f_tabs[bi][im ^ jbit] & jbit:
                    return None

            ju = fm & fc0 & ~fc1 & ~fc2 & ~fc3
            while ju:
                lsb = ju & -ju
                bi = lsb.bit_length() - 1
                ju ^= lsb
                u = b2i[f_masks[bi] & remB]
                im = 0
                for x in f_verts[bi]:
                    px = p[x]
                    if px != -1:
                        im |= 1 << px
                fb = f_tabs[bi][im] & dom[u]
                while fb:
                    jlsb = fb & -fb
                    jj = b2i[jlsb]
                    fb ^= jlsb
                    if not elim(u, jj, q):
                        return None

            # Bit-sliced decrement on reverse blocks (A -> B)
            rm = r_inc[j]
            b0 = rm & ~rc0
            rc0 ^= rm
            b1 = b0 & ~rc1
            rc1 ^= b0
            b2 = b1 & ~rc2
            rc2 ^= b1
            rc3 ^= b2

            rjd = rm & ~rc0 & ~rc1 & ~rc2 & ~rc3
            while rjd:
                lsb = rjd & -rjd
                bi = lsb.bit_length() - 1
                rjd ^= lsb
                pm = 0
                for y in r_verts[bi]:
                    pm |= 1 << inv_p[y]
                if r_tabs[bi][pm ^ vbit] & vbit:
                    return None

            rju = rm & rc0 & ~rc1 & ~rc2 & ~rc3
            if rju:
                remA = ALL15 ^ uA
                while rju:
                    lsb = rju & -rju
                    bi = lsb.bit_length() - 1
                    rju ^= lsb
                    jp = b2i[r_masks[bi] & remA]
                    pm = 0
                    for y in r_verts[bi]:
                        iy = inv_p[y]
                        if iy != -1:
                            pm |= 1 << iy
                    fbv = r_tabs[bi][pm] & col[jp]
                    while fbv:
                        vlsb = fbv & -fbv
                        u = b2i[vlsb]
                        fbv ^= vlsb
                        if not elim(u, jp, q):
                            return None

        return (uB, uA, fc0, fc1, fc2, fc3, rc0, rc1, rc2, rc3)

    def undo(am, dm, cm):
        while len(ctrail) > cm:
            jj, oc = ctrail.pop()
            col[jj] = oc
        while len(dtrail) > dm:
            u, od = dtrail.pop()
            dom[u] = od
        while len(atrail) > am:
            v, j = atrail.pop()
            p[v] = -1
            inv_p[j] = -1

    def dfs(uB, uA, fc0, fc1, fc2, fc3, rc0, rc1, rc2, rc3):
        nodes[0] += 1
        if uB == ALL15:
            found.append(tuple(p))
            return
        # Dual MRV: pick smallest domain across unplaced B-vertices (order tie-break) and unassigned A-images
        best_is_col = False
        best_id = -1
        best_sz = 99
        for v in order:
            if (uB >> v) & 1:
                continue
            sz = pop15[dom[v]]
            if sz < best_sz:
                best_sz = sz
                best_id = v
                best_is_col = False
                if sz == 2:
                    break
        if best_sz > 2:
            remA = ALL15 ^ uA
            while remA:
                lsb = remA & -remA
                j = b2i[lsb]
                remA ^= lsb
                sz = pop15[col[j]]
                if sz < best_sz:
                    best_sz = sz
                    best_id = j
                    best_is_col = True
                    if sz == 2:
                        break
        if not best_is_col:
            v = best_id
            cm = dom[v]
            while cm:
                lsb = cm & -cm
                j = b2i[lsb]
                cm ^= lsb
                am0, dm0, cm0 = len(atrail), len(dtrail), len(ctrail)
                res = prop(((v, j),), uB, uA, fc0, fc1, fc2, fc3, rc0, rc1, rc2, rc3)
                if res is not None:
                    dfs(*res)
                undo(am0, dm0, cm0)
        else:
            j = best_id
            cm = col[j]
            while cm:
                lsb = cm & -cm
                v = b2i[lsb]
                cm ^= lsb
                am0, dm0, cm0 = len(atrail), len(dtrail), len(ctrail)
                res = prop(((v, j),), uB, uA, fc0, fc1, fc2, fc3, rc0, rc1, rc2, rc3)
                if res is not None:
                    dfs(*res)
                undo(am0, dm0, cm0)

    init_seeds = [(v0, j0), (v1, j1), (v2, j2)] + init_q
    st = prop(init_seeds, 0, 0, fc_init[0], fc_init[1], fc_init[2], fc_init[3],
              rc_init[0], rc_init[1], rc_init[2], rc_init[3])
    if st is not None:
        dfs(*st)
    return nodes[0], found


def enumerate_pair_double_coset(A, B, ia, ib, num_workers=4, use_bad6=True):
    t0 = time.monotonic()
    G = [tuple(g) for g in A["aut_semi"]]
    H = [tuple(h) for h in B["aut_semi"]]
    order = choose_order_for_double_coset(B, use_bad6=use_bad6)
    v0, v1, v2 = order[0], order[1], order[2]

    # Build lex-sorted G-orbits on all 15*14*13 ordered triples
    orb_id = [-1] * (15 * 15 * 15)
    all_jobs = []
    for j0 in range(15):
        for j1 in range(15):
            if j1 == j0:
                continue
            for j2 in range(15):
                if j2 == j0 or j2 == j1:
                    continue
                code = (j0 * 15 + j1) * 15 + j2
                if orb_id[code] != -1:
                    continue
                oid = len(all_jobs)
                all_jobs.append((oid, j0, j1, j2))
                for g in G:
                    orb_id[(g[j0] * 15 + g[j1]) * 15 + g[j2]] = oid

    vtx_min_G = tuple(min(g[j] for g in G) for j in range(15))
    # For each a in 0..14, precompute min_{g in G : g[a] == vtx_min_G[a]} g[b] for every b in 0..14
    min_G_given_a = []
    for a in range(15):
        ma = vtx_min_G[a]
        Ga = [g for g in G if g[a] == ma]
        min_G_given_a.append(tuple(min(g[b] for g in Ga) for b in range(15)))
    min_G_given_a = tuple(min_G_given_a)

    # Deduplicate H-actions on (v0, v1) and (v0, v1, v2)
    h_orb_v0 = tuple(sorted({h[v0] for h in H} - {v0}))

    h_pair_set = set()
    for h in H:
        pr = (h[v0], h[v1])
        if pr != (v0, v1):
            h_pair_set.add(pr)
    h_pairs_by_v = [[] for _ in range(15)]
    for a, b in sorted(h_pair_set):
        h_pairs_by_v[a].append((a, b))
        h_pairs_by_v[b].append((a, b))
    h_pairs_by_v = tuple(tuple(x) for x in h_pairs_by_v)

    h_trip_set = set()
    root_h_trips = []
    dyn_h_trips = []
    stab_h_checks = []
    for h in H:
        tr = (h[v0], h[v1], h[v2])
        if tr == (v0, v1, v2):
            for k in range(3, 15):
                if h[order[k]] != order[k]:
                    stab_h_checks.append((order[k], h[order[k]]))
                    break
            continue
        if tr in h_trip_set:
            continue
        h_trip_set.add(tr)
        if set(tr) == {v0, v1, v2}:
            root_h_trips.append(tr)
        else:
            dyn_h_trips.append(tr)

    ht_by_v = [[] for _ in range(15)]
    for a, b, c in dyn_h_trips:
        ht_by_v[a].append((a, b, c))
        ht_by_v[b].append((a, b, c))
        ht_by_v[c].append((a, b, c))
    ht_by_v = tuple(tuple(x) for x in ht_by_v)
    stab_h_checks = tuple(stab_h_checks)

    # Filter root jobs using root_h_trips AND 2-vertex root bound (when h[v0] == v0)
    fixed_v0_orb_v1 = sorted({h[v1] for h in H if h[v0] == v0} - {v1})
    active_jobs = []
    for oid, j0, j1, j2 in all_jobs:
        mp = {v0: j0, v1: j1, v2: j2}
        ok = True
        for a, b, c in root_h_trips:
            if orb_id[(mp[a] * 15 + mp[b]) * 15 + mp[c]] < oid:
                ok = False
                break
        if not ok:
            continue
        # Quick root 2-vertex feasibility check on fixed_v0_orb_v1:
        # Every u in fixed_v0_orb_v1 must map to some j != j0, j1 with min_G_given_a[j0][j] >= j1!
        if fixed_v0_orb_v1:
            mg = min_G_given_a[j0]
            # Check if v2 is in fixed_v0_orb_v1: then mg[j2] must be >= j1!
            if v2 in fixed_v0_orb_v1 and mg[j2] < j1:
                continue
            rem_fixed = [u for u in fixed_v0_orb_v1 if u != v2]
            avail = sum(1 for j in range(15) if j != j0 and j != j1 and j != j2 and mg[j] >= j1)
            if avail < len(rem_fixed):
                continue
            # Also any j in {0..14} \ {j0,j1,j2} with mg[j] < j1 must be placed outside fixed_v0_orb_v1 U {v0,v1,v2}!
            bad_imgs = sum(1 for j in range(15) if j != j0 and j != j1 and j != j2 and mg[j] < j1)
            other_verts = 15 - 3 - len(rem_fixed)
            if bad_imgs > other_verts:
                continue
        active_jobs.append((oid, j0, j1, j2))

    # Build bit-sliced tables
    f6A, f7A, f8A, f6B, f7B, f8B, fwd_blocks, rev_blocks = build_pair_tables(A, B, use_bad6=use_bad6)
    ftabs = (f6A, f7A, f8A)
    rtabs = (f6B, f7B, f8B)

    f_masks = tuple(m for m, _ in fwd_blocks)
    f_verts = tuple(tuple(i for i in range(15) if (m >> i) & 1) for m, _ in fwd_blocks)
    f_tabs = tuple(ftabs[k] for _, k in fwd_blocks)
    f_inc = [0] * 15
    fc0 = fc1 = fc2 = fc3 = 0
    for bi, (m, k) in enumerate(fwd_blocks):
        sz = 6 + k
        bit = 1 << bi
        if sz & 1:
            fc0 |= bit
        if sz & 2:
            fc1 |= bit
        if sz & 4:
            fc2 |= bit
        if sz & 8:
            fc3 |= bit
        for v in f_verts[bi]:
            f_inc[v] |= bit
    f_inc = tuple(f_inc)

    r_masks = tuple(m for m, _ in rev_blocks)
    r_verts = tuple(tuple(i for i in range(15) if (m >> i) & 1) for m, _ in rev_blocks)
    r_tabs = tuple(rtabs[k] for _, k in rev_blocks)
    r_inc = [0] * 15
    rc0 = rc1 = rc2 = rc3 = 0
    for bi, (m, k) in enumerate(rev_blocks):
        sz = 6 + k
        bit = 1 << bi
        if sz & 1:
            rc0 |= bit
        if sz & 2:
            rc1 |= bit
        if sz & 4:
            rc2 |= bit
        if sz & 8:
            rc3 |= bit
        for j in r_verts[bi]:
            r_inc[j] |= bit
    r_inc = tuple(r_inc)

    state = (
        tuple(G),
        order,
        tuple(orb_id),
        vtx_min_G,
        min_G_given_a,
        h_orb_v0,
        h_pairs_by_v,
        ht_by_v,
        stab_h_checks,
        f_masks, f_verts, f_tabs, f_inc, (fc0, fc1, fc2, fc3),
        r_masks, r_verts, r_tabs, r_inc, (rc0, rc1, rc2, rc3),
    )

    total_nodes = 0
    all_raw = []
    if num_workers <= 1 or len(active_jobs) <= 2:
        _init_worker(state)
        for jb in active_jobs:
            nd, fnd = _solve_dc_job(jb)
            total_nodes += nd
            all_raw.extend(fnd)
    else:
        with Pool(processes=num_workers, initializer=_init_worker, initargs=(state,)) as pool:
            for nd, fnd in pool.imap_unordered(_solve_dc_job, active_jobs, chunksize=1):
                total_nodes += nd
                all_raw.extend(fnd)

    # Canonicalize double-coset reps & expand to FULL MI set in S_15 (verifying every perm directly.)
    canon_set = set()
    for p in all_raw:
        assert is_mi_direct(A, B, p), "Found non-MI perm."
        best = p
        for h in H:
            ph = compose(p, h)
            for g in G:
                gph = compose(g, ph)
                if gph < best:
                    best = gph
        if ia == ib:
            pinv = invert_perm(p)
            for h in H:
                ph = compose(pinv, h)
                for g in G:
                    gph = compose(g, ph)
                    if gph < best:
                        best = gph
        canon_set.add(best)

    reps = sorted(canon_set)
    expanded = set()
    for r in reps:
        for g in G:
            for h in H:
                expanded.add(compose(g, compose(r, h)))
                if ia == ib:
                    expanded.add(compose(g, compose(invert_perm(r), h)))
    for p in expanded:
        assert is_mi_direct(A, B, p), "Expanded perm failed direct MI check."

    elapsed = time.monotonic() - t0
    return {
        "ia": ia,
        "ib": ib,
        "total_G_jobs": len(all_jobs),
        "active_jobs": len(active_jobs),
        "nodes": total_nodes,
        "raw_found": len(all_raw),
        "total_mi_perms_in_S15": len(expanded),
        "double_coset_reps": [list(r) for r in reps],
        "seconds": round(elapsed, 3),
    }


def main():
    t_all = time.monotonic()
    base_dir = os.path.dirname(os.path.abspath(__file__))
    with open(_pkg_data("classified_15_7_7.json")) as f:
        classes = json.load(f)["classes"]

    verify_bad6_lemma_directly(classes)

    # Order all 10 unordered pairs with larger |Aut_semi| on the LEFT (tie-break: smaller idx)
    pairs10 = []
    for a in range(4):
        for b in range(a, 4):
            if classes[a]["paut_semi_size"] >= classes[b]["paut_semi_size"]:
                pairs10.append((a, b))
            else:
                pairs10.append((b, a))
    pairs10.sort(key=lambda p: -(classes[p[0]]["paut_semi_size"] * classes[p[1]]["paut_semi_size"]))
    sel = os.environ.get("F47_PAIRS", "").split()
    sample_mode = len(sel) > 0
    if sample_mode:
        pairs10 = [p for p in pairs10 if f"{p[0]},{p[1]}" in sel]
        print(f"[sample mode] F47_PAIRS={' '.join(sel)} -> {len(pairs10)} pair(s); global asserts restricted to these pairs")

    print("\n=== INDEPENDENT PYTHON 3 STDLIB EXHAUSTIVE 2-MODE MI SEARCH (ALL 10 UNORDERED PAIRS, 4 WORKERS) ===")
    out_pairs = {}
    grand_nodes = 0
    grand_perms = 0
    grand_orbits = 0

    for ia, ib in pairs10:
        res = enumerate_pair_double_coset(classes[ia], classes[ib], ia, ib, num_workers=_pkg_jobs(), use_bad6=True)
        grand_nodes += res["nodes"]
        grand_perms += res["total_mi_perms_in_S15"]
        grand_orbits += len(res["double_coset_reps"])
        out_pairs[f"{ia},{ib}"] = res
        print(
            f"  Pair (M_{ia}, M_{ib}): jobs={res['active_jobs']:3d}/{res['total_G_jobs']:3d}, "
            f"nodes={res['nodes']:9,d}, total_MI_in_S15={res['total_mi_perms_in_S15']:5d}, "
            f"raw={res['raw_found']:3d}, exact_orbits={len(res['double_coset_reps'])} ({res['seconds']:.2f}s)",
            flush=True,
        )

    # Independent NO-bad6 (pure S_7 + S_8 only.) cross-check on (M_3, M_3) and (M_1, M_1).
    print("\n=== INDEPENDENT NO-bad6 (PURE S_7 + S_8 ONLY) CROSS-CHECK ===")
    for ia, ib, exp in ([] if sample_mode and os.environ.get("F47_NOBAD6", "1") == "0" else [(3, 3, 0), (1, 1, 7920)]):
        res_nb = enumerate_pair_double_coset(classes[ia], classes[ib], ia, ib, num_workers=_pkg_jobs(), use_bad6=False)
        print(
            f"  NO-bad6 (M_{ia}, M_{ib}): jobs={res_nb['active_jobs']}/{res_nb['total_G_jobs']}, "
            f"nodes={res_nb['nodes']:,}, total_MI_in_S15={res_nb['total_mi_perms_in_S15']} "
            f"(expected {exp}), orbits={len(res_nb['double_coset_reps'])} ({res_nb['seconds']:.2f}s)",
            flush=True,
        )
        assert res_nb["total_mi_perms_in_S15"] == exp

    # Exact assertions matching all 10 unordered pairs
    expected = {"0,0": (252, 3), "1,1": (7920, 2)}
    for key, val in out_pairs.items():
        exp_tot, exp_orb = expected.get(key, (0, 0))
        assert val["total_mi_perms_in_S15"] == exp_tot and len(val["double_coset_reps"]) == exp_orb, key
        print(f"[CHECK] pair ({key}): total_MI_in_S15={val['total_mi_perms_in_S15']} orbits={len(val['double_coset_reps'])} == expected ({exp_tot},{exp_orb})")
    if sample_mode:
        print("Step 2 SAMPLE run: all checks on the selected pairs PASSED.")
        return
    assert grand_perms == 8172
    assert grand_orbits == 5
    assert out_pairs["0,0"]["total_mi_perms_in_S15"] == 252 and len(out_pairs["0,0"]["double_coset_reps"]) == 3
    assert out_pairs["1,1"]["total_mi_perms_in_S15"] == 7920 and len(out_pairs["1,1"]["double_coset_reps"]) == 2
    for key, val in out_pairs.items():
        if key not in ("0,0", "1,1"):
            assert val["total_mi_perms_in_S15"] == 0

    out_path = _pkg_out("mi_pairs_15_7_7.json")
    with open(out_path, "w") as f:
        json.dump(
            {
                "grand_nodes": grand_nodes,
                "grand_mi_perms_in_S15": grand_perms,
                "grand_double_coset_orbits": grand_orbits,
                "pairs": out_pairs,
            },
            f,
            indent=2,
        )

    print(f"\n=== GRAND TOTAL ACROSS ALL 10 UNORDERED PAIRS ===")
    print(f"Total Double-Coset Bit-Sliced Dual-MRV nodes: {grand_nodes:,} (vs C++ 1,472,474,416 -> {1472474416 // max(grand_nodes,1)}x fewer nodes.)")
    print(f"Total 2-mode MI permutations in S_15: {grand_perms}")
    print(f"Total exact double-coset orbits: {grand_orbits}")
    print(f"Saved independently verified MI orbits to {out_path}")
    print(f"Step 2 total wall-clock (4 workers): {time.monotonic() - t_all:.2f}s — ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
