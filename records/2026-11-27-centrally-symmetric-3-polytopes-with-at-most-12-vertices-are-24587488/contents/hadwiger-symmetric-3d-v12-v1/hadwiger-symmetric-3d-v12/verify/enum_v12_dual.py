#!/usr/bin/env python3
"""
enum_v12_dual.py — Dual Independent Combinatorial Enumerators for the |V(P)| <= 12 Theorem (X-60).

Verifies twice with ZERO shared helper functions (Enumerator Alpha: integer bitmasks;
Enumerator Beta: cycle-composition / explicit set-graph structures) all four finite
combinatorial reductions of the |V(P)| <= 12 Centrally Symmetric Illumination Theorem:
  1. 6-Class Graph Dichotomy (all 2^15 = 32,768 simple graphs on 6 classes):
     Every graph G with alpha(G) <= 3 and nu(G) <= 2 either has an isolated vertex (Fam I/II),
     is a disconnected (3,3)-split (Fam III), or has a degree-1 leaf vertex (Fam IV).
  2. Family IV-b Exclusion (all 512 breakpoint sets on 9-cycle gamma_+ with T_+, T_-):
     116 complexes satisfy the polytope facet-intersection rule; 0 yield Family IV.
  3. Family I Exclusion & Family II Polar Cyclic-Interval Cover (Z_10 equator, |B| >= 3):
     223 breakpoint sets satisfy the polytope rule; 0 have a second isolated class (Fam I = 0);
     ALL 223/223 admit 2 nonempty proper cyclic intervals on Z_{|B|} covering all 5 equator
     classes (proving c(P) <= c_pm(P) = 6 across every geometric realization of Family II).
  4. Consistency & Extension Table across m = 4 (|V|=8), m = 5 (|V|=10), m = 7 (|V|=14):
     - m = 4: 15 proper sets; the ONLY 2 failing 2-interval equator cover are {0,2,4} & {1,3,5} (cube!).
     - m = 5: 65 proper sets; 0 hit the triangle exception; 65/65 satisfy 2-interval cover.
     - m = 7: 705 proper sets; 705/705 satisfy 2-interval cover.
"""

import itertools
import json
import sys


# ============================================================================
# ENUMERATOR ALPHA: Pure Integer Bitmask Implementation
# ============================================================================
def run_enumerator_alpha():
    out = {}

    # 1. All 32,768 graphs on 6 vertices encoded as 15-bit masks
    pairs6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    indep4_masks = []
    for quad in itertools.combinations(range(6), 4):
        qset = set(quad)
        em = 0
        for bit, (i, j) in enumerate(pairs6):
            if i in qset and j in qset:
                em |= (1 << bit)
        indep4_masks.append(em)

    match3_masks = []
    for p in itertools.permutations(range(6)):
        if p[0] < p[1] and p[2] < p[3] and p[4] < p[5] and p[0] < p[2] < p[4]:
            edges3 = {(p[0], p[1]), (p[2], p[3]), (p[4], p[5])}
            em = 0
            for bit, pr in enumerate(pairs6):
                if pr in edges3:
                    em |= (1 << bit)
            match3_masks.append(em)

    split33_masks = []
    for trip in itertools.combinations(range(6), 3):
        if 0 not in trip:
            continue
        tset = set(trip)
        cross_m = 0
        for bit, (i, j) in enumerate(pairs6):
            if (i in tset) != (j in tset):
                cross_m |= (1 << bit)
        split33_masks.append(cross_m)

    n_alpha_le3 = 0
    n_nu_le2 = 0
    n_iso = 0
    n_split33 = 0
    n_leaf1 = 0
    unclassified = 0

    for gmask in range(1 << 15):
        if any((gmask & im) == 0 for im in indep4_masks):
            continue  # alpha(G) >= 4
        n_alpha_le3 += 1
        if any((gmask & mm) == mm for mm in match3_masks):
            continue  # nu(G) == 3 -> immediate c_pm <= 6
        n_nu_le2 += 1

        degs = [0] * 6
        for bit, (i, j) in enumerate(pairs6):
            if (gmask >> bit) & 1:
                degs[i] += 1
                degs[j] += 1
        if 0 in degs:
            n_iso += 1
        elif any((gmask & sm) == 0 for sm in split33_masks):
            n_split33 += 1
        elif 1 in degs:
            n_leaf1 += 1
        else:
            unclassified += 1

    out["graphs_m6"] = {
        "alpha_le_3": n_alpha_le3,
        "alpha_le_3_and_nu_le_2": n_nu_le2,
        "fam_i_ii_isolated": n_iso,
        "fam_iii_split33": n_split33,
        "fam_iv_leaf1": n_leaf1,
        "unclassified": unclassified,
    }

    # 2. Family IV-b bitmask check on 9-cycle (0..8) + T_+={7,8,0}, T_-={3,9,4}, +v0=10, -v0=11
    neg12 = [4, 5, 6, 7, 0, 1, 2, 3, 9, 8, 11, 10]
    anti_pairs12 = [(u, neg12[u]) for u in range(12) if u < neg12[u]]
    base_e = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7),
        (7, 8), (8, 0), (7, 0), (3, 9), (9, 4),
    ]
    t_pos = (1 << 7) | (1 << 8) | (1 << 0)
    t_neg = (1 << 3) | (1 << 9) | (1 << 4)

    iv_proper = 0
    iv_comb_hits = 0
    iv_proper_hits = 0
    for bmask in range(1 << 9):
        bs = [i for i in range(9) if (bmask >> i) & 1]
        if len(bs) < 3:
            continue
        fmasks = [t_pos, t_neg]
        k = len(bs)
        for r in range(k):
            s0 = bs[r]
            s1 = bs[(r + 1) % k]
            ln = (s1 - s0) % 9 or 9
            um = (1 << 10)
            lm = (1 << 11)
            for step in range(ln + 1):
                v = (s0 + step) % 9
                um |= (1 << v)
                lm |= (1 << neg12[v])
            fmasks.append(um)
            fmasks.append(lm)

        if any(((fm >> u) & 1) and ((fm >> v) & 1) for fm in fmasks for u, v in anti_pairs12):
            continue

        edge_masks = {(1 << u) | (1 << v) for u, v in base_e}
        for v in bs:
            edge_masks.add((1 << 10) | (1 << v))
            edge_masks.add((1 << 11) | (1 << neg12[v]))

        ok_p = True
        for i in range(len(fmasks)):
            for j in range(i + 1, len(fmasks)):
                inter = fmasks[i] & fmasks[j]
                cnt = bin(inter).count("1")
                if cnt > 2 or (cnt == 2 and inter not in edge_masks):
                    ok_p = False
                    break
            if not ok_p:
                break
        if ok_p:
            iv_proper += 1

        reps = [0, 1, 2, 3, 8, 10]
        g6 = 0
        for bit, (ci, cj) in enumerate(pairs6):
            u, v = reps[ci], reps[cj]
            uv_sh = any(((fm >> u) & 1) and ((fm >> v) & 1) for fm in fmasks)
            unv_sh = any(((fm >> u) & 1) and ((fm >> neg12[v]) & 1) for fm in fmasks)
            if not (uv_sh and unv_sh):
                g6 |= (1 << bit)

        alpha_ok = not any((g6 & im) == 0 for im in indep4_masks)
        nu_le2 = not any((g6 & mm) == mm for mm in match3_masks)
        degs6 = [0] * 6
        for bit, (ci, cj) in enumerate(pairs6):
            if (g6 >> bit) & 1:
                degs6[ci] += 1
                degs6[cj] += 1
        if alpha_ok and nu_le2 and (0 not in degs6):
            iv_comb_hits += 1
            if ok_p:
                iv_proper_hits += 1

    out["family_iv_b"] = {
        "proper_complexes": iv_proper,
        "comb_hits": iv_comb_hits,
        "proper_hits": iv_proper_hits,
    }

    # 3. Equator breakpoint + polar cyclic-interval cover for m = 4, 5, 6, 7
    eq_tables = {}
    for m in (4, 5, 6, 7):
        N = 2 * m - 2
        hN = m - 1
        n_prop = 0
        n_extra_iso = 0
        n_m5_tri = 0
        n_cpm6 = 0
        fail_masks = []
        for bmask in range(1 << N):
            bs = [i for i in range(N) if (bmask >> i) & 1]
            k = len(bs)
            if k < 3:
                continue
            up = []
            low = []
            anti_bad = False
            for r in range(k):
                s0 = bs[r]
                s1 = bs[(r + 1) % k]
                ln = (s1 - s0) % N or N
                if ln >= hN:
                    anti_bad = True
                    break
                um = 0
                lm = 0
                for step in range(ln + 1):
                    v = (s0 + step) % N
                    um |= (1 << v)
                    lm |= (1 << ((v + hN) % N))
                up.append(um)
                low.append(lm)
            if anti_bad:
                continue

            adj_pairs = {(1 << i) | (1 << ((i + 1) % N)) for i in range(N)}
            ok_p = True
            for um in up:
                for lm in low:
                    inter = um & lm
                    c_int = bin(inter).count("1")
                    if c_int > 2 or (c_int == 2 and inter not in adj_pairs):
                        ok_p = False
                        break
                if not ok_p:
                    break
            if not ok_p:
                continue
            n_prop += 1

            all_f = up + low
            # Link graph on equator classes 0..hN-1
            eq_adj = [0] * hN
            for p in range(hN):
                for q in range(p + 1, hN):
                    qp = (q + hN) % N
                    sh1 = any(((fm >> p) & 1) and ((fm >> q) & 1) for fm in all_f)
                    sh2 = any(((fm >> p) & 1) and ((fm >> qp) & 1) for fm in all_f)
                    if not (sh1 and sh2):
                        eq_adj[p] |= (1 << q)
                        eq_adj[q] |= (1 << p)

            if any(eq_adj[p] == 0 for p in range(hN)):
                n_extra_iso += 1
                if m == 5:
                    # Check triangle on remaining 3 classes
                    isos = [p for p in range(4) if eq_adj[p] == 0]
                    for iso in isos:
                        rest = [q for q in range(4) if q != iso]
                        if all((eq_adj[a] >> b) & 1 for a, b in itertools.combinations(rest, 2)):
                            n_m5_tri += 1

            # Polar convex k-gon cyclic intervals on Z_k
            ipos = [0] * N
            ineg = [0] * N
            for r in range(k):
                for j in range(N):
                    if (up[r] >> j) & 1:
                        ipos[j] |= (1 << r)
                    if (up[r] >> ((j + hN) % N)) & 1:
                        ineg[j] |= (1 << r)

            cmasks = set()
            for r0 in range(k):
                for lj in range(1, k):
                    jm = 0
                    for t in range(lj):
                        jm |= (1 << ((r0 + t) % k))
                    cm = 0
                    for j in range(N):
                        if (ipos[j] & jm) == ipos[j] and (ineg[j] & jm) == 0:
                            cm |= (1 << (j % hN))
                    if cm:
                        cmasks.add(cm)

            full_ec = (1 << hN) - 1
            clist = list(cmasks)
            ok_2pair = any((a | b) == full_ec for a in clist for b in clist)
            if ok_2pair:
                n_cpm6 += 1
            else:
                fail_masks.append(bs)

        eq_tables[str(m)] = {
            "proper": n_prop,
            "second_isolated_proper": n_extra_iso,
            "m5_triangle_proper": n_m5_tri,
            "cpm_eq_6_via_2_intervals": n_cpm6,
            "failures": fail_masks,
        }

    out["equator_tables"] = eq_tables
    return out


# ============================================================================
# ENUMERATOR BETA: Cycle Compositions & Explicit Adjacency Sets (Zero Bitmasks)
# ============================================================================
def compositions_of(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(1, total - parts + 2):
        for tail in compositions_of(total - first, parts - 1):
            yield (first,) + tail


def run_enumerator_beta():
    out = {}

    # 1. All subsets of 15 edges on range(6) via explicit set adjacency
    all_possible_edges = [(u, v) for u in range(6) for v in range(u + 1, 6)]
    cnt_a3 = cnt_nu2 = cnt_iso = cnt_s33 = cnt_l1 = cnt_unc = 0

    for r_ed in range(16):
        for edge_subset in itertools.combinations(all_possible_edges, r_ed):
            adj = {v: set() for v in range(6)}
            for u, v in edge_subset:
                adj[u].add(v)
                adj[v].add(u)
            # Check independence number <= 3
            has_i4 = False
            for q in itertools.combinations(range(6), 4):
                if all(b not in adj[a] for a, b in itertools.combinations(q, 2)):
                    has_i4 = True
                    break
            if has_i4:
                continue
            cnt_a3 += 1

            # Check 3-matching
            has_m3 = False
            for e1, e2, e3 in itertools.combinations(edge_subset, 3):
                if len({e1[0], e1[1], e2[0], e2[1], e3[0], e3[1]}) == 6:
                    has_m3 = True
                    break
            if has_m3:
                continue
            cnt_nu2 += 1

            if any(len(adj[v]) == 0 for v in range(6)):
                cnt_iso += 1
            else:
                # Connected components via DFS
                vis = set()
                comps = []
                for v in range(6):
                    if v not in vis:
                        comp = set()
                        stk = [v]
                        while stk:
                            cur = stk.pop()
                            if cur not in vis:
                                vis.add(cur)
                                comp.add(cur)
                                stk.extend(adj[cur] - vis)
                        comps.append(comp)
                if sorted(len(c) for c in comps) == [3, 3]:
                    cnt_s33 += 1
                elif any(len(adj[v]) == 1 for v in range(6)):
                    cnt_l1 += 1
                else:
                    cnt_unc += 1

    out["graphs_m6"] = {
        "alpha_le_3": cnt_a3,
        "alpha_le_3_and_nu_le_2": cnt_nu2,
        "fam_i_ii_isolated": cnt_iso,
        "fam_iii_split33": cnt_s33,
        "fam_iv_leaf1": cnt_l1,
        "unclassified": cnt_unc,
    }

    # 2. Family IV-b via compositions of length 9
    def opp(x):
        if x in range(8):
            return (x + 4) % 8
        return {8: 9, 9: 8, 10: 11, 11: 10}[x]

    seen_iv = set()
    iv_prop = iv_comb = iv_phit = 0
    for k in range(3, 10):
        for comp in compositions_of(9, k):
            for start in range(9):
                pts = []
                cur = start
                for step_len in comp:
                    pts.append(cur)
                    cur = (cur + step_len) % 9
                key = tuple(sorted(pts))
                if key in seen_iv:
                    continue
                seen_iv.add(key)

                facets = [{7, 8, 0}, {3, 9, 4}]
                for idx, step_len in enumerate(comp):
                    s0 = pts[idx]
                    arc = {(s0 + s) % 9 for s in range(step_len + 1)}
                    uf = arc | {10}
                    lf = {opp(z) for z in uf}
                    facets.append(uf)
                    facets.append(lf)

                if any(opp(z) in f for f in facets for z in f):
                    continue

                skel = {
                    frozenset([0, 1]), frozenset([1, 2]), frozenset([2, 3]), frozenset([3, 4]),
                    frozenset([4, 5]), frozenset([5, 6]), frozenset([6, 7]),
                    frozenset([7, 8]), frozenset([8, 0]), frozenset([7, 0]),
                    frozenset([3, 9]), frozenset([9, 4]),
                }
                for v in key:
                    skel.add(frozenset([10, v]))
                    skel.add(frozenset([11, opp(v)]))

                valid_poly = all(
                    len(f1 & f2) <= 1 or (len(f1 & f2) == 2 and frozenset(f1 & f2) in skel)
                    for f1, f2 in itertools.combinations(facets, 2)
                )
                if valid_poly:
                    iv_prop += 1

                reps = [0, 1, 2, 3, 8, 10]
                gedges = []
                for ci in range(6):
                    for cj in range(ci + 1, 6):
                        u, v = reps[ci], reps[cj]
                        c1 = any(u in f and v in f for f in facets)
                        c2 = any(u in f and opp(v) in f for f in facets)
                        if not (c1 and c2):
                            gedges.append((ci, cj))

                es = set(gedges)
                a_ok = not any(
                    all((min(a, b), max(a, b)) not in es for a, b in itertools.combinations(q, 2))
                    for q in itertools.combinations(range(6), 4)
                )
                m3_ok = any(
                    len({e1[0], e1[1], e2[0], e2[1], e3[0], e3[1]}) == 6
                    for e1, e2, e3 in itertools.combinations(gedges, 3)
                )
                has_deg0 = any(all(ci not in e for e in gedges) for ci in range(6))
                if a_ok and (not m3_ok) and (not has_deg0):
                    iv_comb += 1
                    if valid_poly:
                        iv_phit += 1

    out["family_iv_b"] = {
        "proper_complexes": iv_prop,
        "comb_hits": iv_comb,
        "proper_hits": iv_phit,
    }

    # 3. Equator cycle compositions for m = 4, 5, 6, 7
    eq_tables = {}
    for m in (4, 5, 6, 7):
        N = 2 * m - 2
        hN = m - 1
        seen_b = set()
        n_prop = n_iso2 = n_tri5 = n_ok6 = 0
        fails = []
        for k in range(3, N + 1):
            for comp in compositions_of(N, k):
                if any(step_len >= hN for step_len in comp):
                    continue
                for start in range(N):
                    pts = []
                    cur = start
                    for step_len in comp:
                        pts.append(cur)
                        cur = (cur + step_len) % N
                    bkey = tuple(sorted(pts))
                    if bkey in seen_b:
                        continue
                    seen_b.add(bkey)

                    # Re-order arcs starting at bkey[0] for canonical comparison
                    up_arcs = []
                    for r in range(k):
                        a0 = bkey[r]
                        a1 = bkey[(r + 1) % k]
                        ln = (a1 - a0) % N or N
                        up_arcs.append({(a0 + s) % N for s in range(ln + 1)})
                    low_arcs = [{(z + hN) % N for z in arc} for arc in up_arcs]

                    good = True
                    for ua in up_arcs:
                        for la in low_arcs:
                            inter = sorted(ua & la)
                            if len(inter) > 2 or (len(inter) == 2 and (inter[1] - inter[0]) not in (1, N - 1)):
                                good = False
                                break
                        if not good:
                            break
                    if not good:
                        continue
                    n_prop += 1

                    all_arcs = up_arcs + low_arcs
                    eq_links = set()
                    for p in range(hN):
                        for q in range(p + 1, hN):
                            s1 = any(p in a and q in a for a in all_arcs)
                            s2 = any(p in a and ((q + hN) % N) in a for a in all_arcs)
                            if not (s1 and s2):
                                eq_links.add((p, q))

                    iso_classes = [p for p in range(hN) if all(p not in e for e in eq_links)]
                    if iso_classes:
                        n_iso2 += 1
                        if m == 5:
                            for ic in iso_classes:
                                rem = [x for x in range(4) if x != ic]
                                if all((min(a, b), max(a, b)) in eq_links for a, b in itertools.combinations(rem, 2)):
                                    n_tri5 += 1

                    # Polar cyclic intervals on 0..k-1
                    cov_sets = []
                    for r0 in range(k):
                        for lj in range(1, k):
                            jset = {(r0 + t) % k for t in range(lj)}
                            covered = set()
                            for v in range(N):
                                up_v = {r for r in range(k) if v in up_arcs[r]}
                                dn_v = {r for r in range(k) if ((v + hN) % N) in up_arcs[r]}
                                if up_v.issubset(jset) and dn_v.isdisjoint(jset):
                                    covered.add(v % hN)
                            if covered:
                                cov_sets.append(frozenset(covered))

                    target = frozenset(range(hN))
                    if any((c1 | c2) == target for c1 in cov_sets for c2 in cov_sets):
                        n_ok6 += 1
                    else:
                        fails.append(list(bkey))

        fails.sort()
        eq_tables[str(m)] = {
            "proper": n_prop,
            "second_isolated_proper": n_iso2,
            "m5_triangle_proper": n_tri5,
            "cpm_eq_6_via_2_intervals": n_ok6,
            "failures": fails,
        }

    out["equator_tables"] = eq_tables
    return out


def main():
    alpha = run_enumerator_alpha()
    beta = run_enumerator_beta()
    if alpha != beta:
        print("MISMATCH BETWEEN ENUMERATOR ALPHA AND BETA!", file=sys.stderr)
        print("Alpha:", json.dumps(alpha, indent=2), file=sys.stderr)
        print("Beta:", json.dumps(beta, indent=2), file=sys.stderr)
        sys.exit(1)

    assert alpha["graphs_m6"]["unclassified"] == 0
    assert alpha["family_iv_b"]["proper_hits"] == 0
    assert alpha["equator_tables"]["4"]["failures"] == [[0, 2, 4], [1, 3, 5]]
    assert alpha["equator_tables"]["5"]["m5_triangle_proper"] == 0
    assert alpha["equator_tables"]["5"]["failures"] == []
    assert alpha["equator_tables"]["6"]["second_isolated_proper"] == 0
    assert alpha["equator_tables"]["6"]["failures"] == []
    assert alpha["equator_tables"]["7"]["failures"] == []

    if len(sys.argv) > 1:
        with open(sys.argv[1], "w", encoding="utf-8") as fh:
            json.dump(alpha, fh, indent=2)

    print("[enum_v12_dual] 100% AGREEMENT between Enumerator Alpha (bitmasks) and Enumerator Beta (compositions):")
    print(f"  - m=6 graphs (32,768 total): alpha<=3: {alpha['graphs_m6']['alpha_le_3']}, nu<=2: {alpha['graphs_m6']['alpha_le_3_and_nu_le_2']} -> iso={alpha['graphs_m6']['fam_i_ii_isolated']}, split33={alpha['graphs_m6']['fam_iii_split33']}, leaf1={alpha['graphs_m6']['fam_iv_leaf1']}, unclassified={alpha['graphs_m6']['unclassified']}")
    print(f"  - Family IV-b (512 masks): proper={alpha['family_iv_b']['proper_complexes']}, comb_hits={alpha['family_iv_b']['comb_hits']}, proper_hits={alpha['family_iv_b']['proper_hits']}")
    for m_str in ("4", "5", "6", "7"):
        row = alpha["equator_tables"][m_str]
        print(f"  - Equator m={m_str} (|V|={2*int(m_str)}): proper={row['proper']}, iso2={row['second_isolated_proper']}, c_pm=6_by_2int={row['cpm_eq_6_via_2_intervals']}, failures={row['failures']}")


if __name__ == "__main__":
    main()
