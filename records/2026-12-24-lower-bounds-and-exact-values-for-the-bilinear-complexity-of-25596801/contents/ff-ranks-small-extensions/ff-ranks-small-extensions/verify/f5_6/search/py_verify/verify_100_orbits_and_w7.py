#!/usr/bin/env python3
# PACKAGING NOTE (ff-ranks-small-extensions bundle): this is a copy of the search's script with
# hard-coded absolute paths replaced: input data is read from ../../../../data/f5_6/ (relative to
# this file) and the log is written to the current working directory. Nothing else changed.
"""
Independent Pure-Python 3 Standard-Library Cross-Check of ALL 100 Stratified MI Pair Orbits
and ALL 28,003 S_3-Reduced 3-Mode Triples for Target A (F_{5^6}/F_5 >= 13):

  1. Independent Dual Codomain-Stabilizer Coset Self-Test on M_30 (725,760 == 12!/660)
     and Full 2-Mode MI Enumeration on (M_30, M_30) (4,940 exact MI cosets).
  2. Exact 3-Mode Enumeration across ALL 100 stratified orbits (all 31 classes M_0..M_30):
     - For u = 0..28 (94 orbits, |PAut(M_a)| >= 4):
       Enumerates MI cosets sig * A_a against targets w in [min_v(u)..30] using unrolled
       bitmask scanners, then applies exact inversion symmetry tau = h * sig^{-1} screened
       via single-instruction 924-bit Python integer bitwise AND:
           bitset(sig^{-1}(S_6(M_c))) & bitset((h^{-1} * sig_oi)(S_6(M_b))^c) == 0,
       deduplicating cosets mod A_c and applying exact S_3 tie-breaking when w == v.
     - For u = 29..30 (6 orbits, all having v = 30 -> w = 30 = M_19 only):
       Direct 6-bit-parallel forward scan of M_19 against all 6 forbidden unions F_i.
     - Verifies 100/100 DIGIT-FOR-DIGIT match to stratified_100_orbits.txt (28,003 triples.).
  3. Independent 256-Way Bit-Parallel Weight-7 Hyperplane Avoidance Solver across ALL 28,003 triples:
     - 4-variable 256-bit Python integer LUT ALLOW256[625][5] (Block 1 = vars 1..3,
       Block 2 = vars 4..7 in 256-bit int &, Block 3 = vars 8..11 in 256-bit int &),
       100% independent from C++'s 64-way ALLOW64 (Verifier A) and scalar DFS (Verifier B).
     - Exact 3,906-codeword 6x6 Gaussian determinant check on every Weight-7 survivor.
     - Verifies 100/100 DIGIT-FOR-DIGIT match to bench_100_checksums.txt and exact 64-bit checksum.

STRICT INDEPENDENCE: 100% Python 3 stdlib ONLY, zero floats, zero shared C++ code.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import argparse
import multiprocessing as mp
import os
import time

INV5 = (0, 1, 3, 2, 4)
POP12 = tuple(bin(m).count("1") for m in range(4096))


def gf5_det6(A):
    m = [list(row) for row in A]
    det = 1
    for col in range(6):
        pv = -1
        for r in range(col, 6):
            if m[r][col]:
                pv = r
                break
        if pv == -1:
            return 0
        if pv != col:
            m[col], m[pv] = m[pv], m[col]
            det = (-det) % 5
        piv = m[col][col]
        det = (det * piv) % 5
        ip = INV5[piv]
        rc = m[col]
        for r in range(col + 1, 6):
            val = m[r][col]
            if val:
                f = (val * ip) % 5
                rr = m[r]
                for j in range(col, 6):
                    rr[j] = (rr[j] - f * rc[j]) % 5
    return det


def direct_det_G1_diag_G2(G1, G2, w):
    M = [[0] * 6 for _ in range(6)]
    for c in range(12):
        wc = w[c]
        if not wc:
            continue
        for i in range(6):
            g1w = (G1[i][c] * wc) % 5
            if not g1w:
                continue
            for j in range(6):
                if G2[j][c]:
                    M[i][j] = (M[i][j] + g1w * G2[j][c]) % 5
    return gf5_det6(M)


def apply_perm(G, pi):
    out = [[0] * 12 for _ in range(6)]
    for r in range(6):
        for j in range(12):
            out[r][pi[j]] = G[r][j]
    return out


def invert_perm(a):
    r = [0] * 12
    for i, v in enumerate(a):
        r[v] = i
    return tuple(r)


def compose_perm(a, b):
    return tuple(a[b[i]] for i in range(12))


def canon_coset_key(sig, aut):
    best = (1 << 48) - 1
    for u in aut:
        k = 0
        for ui in u:
            k = (k << 4) | sig[ui]
        if k < best:
            best = k
    return best


def min_double_orbit_key(sig, aut_a, aut_b):
    best = (1 << 48) - 1
    for g in aut_a:
        gs = [g[sig[i]] for i in range(12)]
        for u in aut_b:
            k = 0
            for ui in u:
                k = (k << 4) | gs[ui]
            if k < best:
                best = k
    return best


def build_allow256_table():
    xs = [(1 + (b & 3), 1 + ((b >> 2) & 3), 1 + ((b >> 4) & 3), 1 + ((b >> 6) & 3)) for b in range(256)]
    full = (1 << 256) - 1
    table = []
    for c0 in range(5):
        for c1 in range(5):
            for c2 in range(5):
                for c3 in range(5):
                    forb_masks = [0, 0, 0, 0, 0]
                    for b, (x0, x1, x2, x3) in enumerate(xs):
                        sp_bad = (-(c0 * x0 + c1 * x1 + c2 * x2 + c3 * x3)) % 5
                        forb_masks[sp_bad] |= (1 << b)
                    table.append(tuple(full ^ fm for fm in forb_masks))
    assert len(table) == 625
    return tuple(table)


def load_classes(cpp_dir):
    with open(os.path.join(cpp_dir, "classes_31.txt"), "r") as f:
        toks = f.read().split()
    pos = 0
    K = int(toks[pos]); pos += 1
    assert K == 31

    sub6 = []
    mask_to_idx = [-1] * 4096
    for m in range(4096):
        if POP12[m] == 6:
            mask_to_idx[m] = len(sub6)
            sub6.append(m)
    assert len(sub6) == 924

    classes = []
    for i in range(K):
        cid = int(toks[pos]); ns6 = int(toks[pos+1]); sc = int(toks[pos+2])
        paut_sz = int(toks[pos+3]); dw = int(toks[pos+4]); dsd = int(toks[pos+5]); esd = int(toks[pos+6])
        pos += 7
        G = [[int(toks[pos + r*12 + c]) for c in range(12)] for r in range(6)]
        pos += 72
        S6 = [int(toks[pos + j]) for j in range(ns6)]
        pos += ns6
        paut = [tuple(int(toks[pos + e*12 + c]) for c in range(12)) for e in range(paut_sz)]
        pos += paut_sz * 12

        base_minors = [0] * 924
        for idx, m in enumerate(sub6):
            cols = [c for c in range(12) if (m >> c) & 1]
            sub = [[G[r][c] for c in cols] for r in range(6)]
            base_minors[idx] = gf5_det6(sub)

        all_proj_cw = []
        w7_words = []
        for lead in range(6):
            base = G[lead]
            rem = G[lead + 1:]
            stack = [(0, list(base))]
            while stack:
                idx_r, vec = stack.pop()
                if idx_r == len(rem):
                    tvec = tuple(vec)
                    all_proj_cw.append(tvec)
                    nz = [(j, INV5[v]) for j, v in enumerate(tvec) if v]
                    if len(nz) == 7:
                        w7_words.append((tuple(j for j, _ in nz), tuple(iv for _, iv in nz)))
                else:
                    row = rem[idx_r]
                    stack.append((idx_r + 1, vec))
                    v = list(vec)
                    for _ in range(4):
                        v = [(a + b) % 5 for a, b in zip(v, row)]
                        stack.append((idx_r + 1, v))
        assert len(all_proj_cw) == 3906

        inS6 = [False] * 4096
        S6_pts = []
        for b in S6:
            inS6[b] = True
            S6_pts.append(tuple(bit for bit in range(12) if (b >> bit) & 1))

        classes.append({
            "id": cid, "num_s6": ns6, "self_comp": sc, "paut_sz": paut_sz,
            "G": G, "S6": S6, "S6_pts": S6_pts, "inS6": inS6, "paut": paut,
            "base_minors": base_minors, "w7_words": w7_words, "all_proj_cw": all_proj_cw
        })

    order = sorted(range(31), key=lambda x: (-classes[x]["paut_sz"], x))
    return classes, order, sub6, mask_to_idx


def permute_minors6(base_minors, pi, sub6, mask_to_idx):
    inv_pi = [0] * 12
    for j, pj in enumerate(pi):
        inv_pi[pj] = j
    out = [0] * 924
    for idx, s in enumerate(sub6):
        src = []
        pre = 0
        tmp = s
        while tmp:
            lsb = tmp & -tmp
            c = lsb.bit_length() - 1
            tmp ^= lsb
            sc = inv_pi[c]
            src.append(sc)
            pre |= (1 << sc)
        d = base_minors[mask_to_idx[pre]]
        if not d:
            continue
        inv_cnt = 0
        for i in range(6):
            si = src[i]
            for j in range(i + 1, 6):
                if si > src[j]:
                    inv_cnt += 1
        out[idx] = (5 - d) if (inv_cnt & 1) else d
    return out


def build_best_plan(cc):
    picked = [False] * 12
    stab = list(cc["paut"])
    p = []
    while len(stab) > 1 and len(p) < 12:
        bv = max((v for v in range(12) if not picked[v]), key=lambda v: len({g[v] for g in stab}))
        p.append(bv)
        picked[bv] = True
        stab = [g for g in stab if g[bv] == bv]
    cur = sum(1 << v for v in p)
    if len(p) < 6:
        best_b = max(cc["S6"], key=lambda b: POP12[b & cur])
        for v in range(12):
            if ((best_b >> v) & 1) and not picked[v]:
                p.append(v)
                picked[v] = True
                cur |= (1 << v)
    while len(p) < 12:
        def sc(v):
            nm = cur | (1 << v)
            s = 0
            for b in cc["S6"]:
                if (b & cur) == b:
                    continue
                if (b & nm) == b:
                    s += 10000
                elif b & (1 << v):
                    ov = POP12[b & nm]
                    if ov == 5: s += 400
                    elif ov == 4: s += 30
            return s
        bv = max((v for v in range(12) if not picked[v]), key=sc)
        p.append(bv)
        picked[bv] = True
        cur |= (1 << bv)

    ip = [0] * 12
    for i, v in enumerate(p):
        ip[v] = i
    lt = [[False] * 12 for _ in range(12)]
    for u in cc["paut"]:
        for i in range(12):
            if u[p[i]] != p[i]:
                lt[i][ip[u[p[i]]]] = True
                break
    for k in range(12):
        for i in range(12):
            if lt[i][k]:
                for j in range(12):
                    if lt[k][j]:
                        lt[i][j] = True
    pm = [tuple(i for i in range(k) if lt[i][k]) for k in range(12)]
    dc = [sum(1 for j in range(k + 1, 12) if lt[k][j]) for k in range(12)]
    ba5 = [[] for _ in range(12)]
    for b in cc["S6"]:
        pts = tuple(i for i in range(12) if (b >> p[i]) & 1)
        ba5[pts[5]].append(pts[:5])
    return p, pm, dc, ba5


def make_unrolled_scanner(pm, dc, ba5):
    lines = ["def scan(am, init_alive, pop12, fixed_v0):"]
    lines.append("    hits = []")
    lines.append("    un0 = 0xFFF")
    lines.append("    al0 = init_alive")
    for k in range(12):
        ind = "    " * (k + 1)
        if k == 0:
            lines.append(f"{ind}if fixed_v0 >= 0:")
            lines.append(f"{ind}    av0 = 1 << fixed_v0")
            lines.append(f"{ind}else:")
            if dc[0]:
                lines.append(f"{ind}    av0 = un0 & ((1 << {12 - dc[0]}) - 1)")
            else:
                lines.append(f"{ind}    av0 = un0")
        elif k == 11:
            lines.append(f"{ind}l11 = un11")
            if pm[11]:
                conds = " and ".join(f"l11 > l{i}" for i in pm[11])
                lines.append(f"{ind}if not ({conds}): continue")
            lines.append(f"{ind}al12 = al11")
            b11 = ba5[11]
            for bi in range(0, len(b11), 4):
                chunk = " & ".join(
                    f"am[l{b0}|l{b1}|l{b2}|l{b3}|l{b4}|l11]"
                    for b0, b1, b2, b3, b4 in b11[bi:bi + 4]
                )
                lines.append(f"{ind}al12 &= {chunk}")
                lines.append(f"{ind}if not al12: continue")
            lines.append(f"{ind}hits.append((al12, (l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11)))")
            continue
        else:
            if pm[k]:
                if len(pm[k]) == 1:
                    lines.append(f"{ind}av{k} = un{k} & ~((l{pm[k][0]} << 1) - 1)")
                else:
                    mx = "max(" + ",".join(f"l{i}" for i in pm[k]) + ")"
                    lines.append(f"{ind}av{k} = un{k} & ~((" + mx + " << 1) - 1)")
            else:
                lines.append(f"{ind}av{k} = un{k}")

        for bi, (b0, b1, b2, b3, b4) in enumerate(ba5[k]):
            lines.append(f"{ind}m{k}_{bi} = l{b0}|l{b1}|l{b2}|l{b3}|l{b4}")
        lines.append(f"{ind}while av{k}:")
        indw = ind + "    "
        lines.append(f"{indw}l{k} = av{k} & -av{k}; av{k} ^= l{k}")
        if dc[k]:
            lines.append(f"{indw}if pop12[un{k} & ~((l{k} << 1) - 1)] < {dc[k]}: break")
        if ba5[k]:
            if len(ba5[k]) <= 4:
                expr = f"al{k}" + "".join(f" & am[m{k}_{bi}|l{k}]" for bi in range(len(ba5[k])))
                lines.append(f"{indw}al{k+1} = {expr}")
                lines.append(f"{indw}if not al{k+1}: continue")
            else:
                lines.append(f"{indw}al{k+1} = al{k}")
                for bi in range(0, len(ba5[k]), 3):
                    chunk = " & ".join(f"am[m{k}_{j}|l{k}]" for j in range(bi, min(bi + 3, len(ba5[k]))))
                    lines.append(f"{indw}al{k+1} &= {chunk}")
                    lines.append(f"{indw}if not al{k+1}: continue")
        else:
            lines.append(f"{indw}al{k+1} = al{k}")
        lines.append(f"{indw}un{k+1} = un{k} ^ l{k}")
    lines.append("    return hits")
    src = "\n".join(lines)
    ns = {}
    exec(compile(src, "<scanner>", "exec"), ns)
    return ns["scan"]


def test_dual_codomain_coset_selftest(classes, log):
    t0 = time.perf_counter()
    c30 = classes[30]
    fact = [1] * 13
    for i in range(1, 13):
        fact[i] = fact[i - 1] * i
    cnt = [0]

    def count_c(k, unused, stab):
        if len(stab) == 1:
            cnt[0] += fact[12 - k]
            return
        tmp = unused
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            if all(g[v] >= v for g in stab):
                count_c(k + 1, unused ^ lsb, [g for g in stab if g[v] == v])

    count_c(0, 0xFFF, c30["paut"])
    assert cnt[0] == 725760

    p, pm, dc, ba5 = build_best_plan(c30)
    am_30 = [1] * 4096
    for blk in c30["S6"]:
        am_30[0xFFF ^ blk] = 0
    scan30 = make_unrolled_scanner(pm, dc, ba5)
    mi_hits_30 = scan30(am_30, 1, POP12, -1)
    assert len(mi_hits_30) == 4940
    ckeys = set()
    for _, lvec in mi_hits_30:
        tau = [0] * 12
        for i in range(12):
            tau[p[i]] = lvec[i].bit_length() - 1
        ckeys.add(canon_coset_key(tau, c30["paut"]))
    assert len(ckeys) == 4940
    log(f"[PASS] Dual codomain-stabilizer coset test on M_30: {cnt[0]:,} == 12!/660; "
        f"(M_30, M_30) MI cosets = {len(ckeys):,} ({time.perf_counter()-t0:.2f}s).")


def solve_triple_w7_256way(prod12, G1, G2, cls_c, tau, mask_to_idx, allow256):
    raw_rows = []
    low_deg = [0] * 12
    low_masks = []

    for pos7, inv7 in cls_c["w7_words"]:
        mp0 = tau[pos7[0]]; mp1 = tau[pos7[1]]; mp2 = tau[pos7[2]]; mp3 = tau[pos7[3]]
        mp4 = tau[pos7[4]]; mp5 = tau[pos7[5]]; mp6 = tau[pos7[6]]
        mmask = (1 << mp0) | (1 << mp1) | (1 << mp2) | (1 << mp3) | (1 << mp4) | (1 << mp5) | (1 << mp6)
        mps = (mp0, mp1, mp2, mp3, mp4, mp5, mp6)
        terms = []
        nzm = 0
        for m in range(7):
            p = mps[m]
            pd = prod12[mask_to_idx[mmask ^ (1 << p)]]
            if pd:
                terms.append((p, (pd * inv7[m]) % 5))
                nzm |= (1 << p)
        wt = len(terms)
        if wt == 0:
            return 1, 0, 0
        if wt == 1:
            continue
        raw_rows.append((terms, nzm))
        if wt <= 5:
            low_masks.append(nzm)
            sc = 1000 if wt == 2 else (200 if wt == 3 else (30 if wt == 4 else 4))
            for p, _ in terms:
                low_deg[p] += sc

    v0 = max(range(12), key=lambda v: low_deg[v])
    ord_v = [v0]
    pmask = 1 << v0
    for _ in range(1, 8):
        best_v = -1
        best_sc = -1
        for v in range(12):
            if (pmask >> v) & 1:
                continue
            nm = pmask | (1 << v)
            sc = 0
            for rm in low_masks:
                if (rm & pmask) == rm:
                    continue
                if (rm & nm) == rm:
                    sc += 2000
                elif rm & (1 << v):
                    rem = POP12[rm & ~nm]
                    if rem == 1: sc += 120
                    elif rem == 2: sc += 12
                    else: sc += 1
            if sc > best_sc:
                best_sc = sc
                best_v = v
        ord_v.append(best_v)
        pmask |= (1 << best_v)
    for v in range(12):
        if not ((pmask >> v) & 1):
            ord_v.append(v)
    inv_ord = [0] * 12
    for o, v in enumerate(ord_v):
        inv_ord[v] = o

    at_k = [[], [], [], []]
    blk2 = []
    blk3 = []
    for terms, _ in raw_rows:
        mapped = [(inv_ord[p], val) for p, val in terms]
        max_p = max(o for o, _ in mapped)
        if max_p <= 3:
            c_last = 0
            for o, val in mapped:
                if o == max_p:
                    c_last = val
                    break
            neg_inv_l = (-INV5[c_last]) % 5
            at_k[max_p].append(tuple((o, (val * neg_inv_l) % 5) for o, val in mapped if o != max_p))
        elif max_p <= 7:
            c4 = c5 = c6 = c7 = 0
            p0 = p1 = p2 = p3 = 0
            for o, val in mapped:
                if o == 4: c4 = val
                elif o == 5: c5 = val
                elif o == 6: c6 = val
                elif o == 7: c7 = val
                elif o == 0: p0 = val
                elif o == 1: p1 = val
                elif o == 2: p2 = val
                else: p3 = val
            blk2.append((allow256[c4 * 125 + c5 * 25 + c6 * 5 + c7], p0, p1, p2, p3))
        else:
            c8 = c9 = c10 = c11 = 0
            pref = []
            for o, val in mapped:
                if o == 8: c8 = val
                elif o == 9: c9 = val
                elif o == 10: c10 = val
                elif o == 11: c11 = val
                else: pref.append((o, val))
            blk3.append((allow256[c8 * 125 + c9 * 25 + c10 * 5 + c11], tuple(pref)))

    full256 = (1 << 256) - 1
    w7_surv = 0
    div_alg = 0

    def get_al(k, xv):
        al = 0x1E
        for eq in at_k[k]:
            s = 0
            for o, cn in eq:
                s += cn * xv[o]
            al &= ~(1 << (s % 5))
            if not al:
                return 0
        return al

    x = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    al1 = get_al(1, x)
    for x1 in (1, 2, 3, 4):
        if not ((al1 >> x1) & 1):
            continue
        x[1] = x1
        al2 = get_al(2, x)
        if not al2:
            continue
        for x2 in (1, 2, 3, 4):
            if not ((al2 >> x2) & 1):
                continue
            x[2] = x2
            al3 = get_al(3, x)
            if not al3:
                continue
            for x3 in (1, 2, 3, 4):
                if not ((al3 >> x3) & 1):
                    continue
                x[3] = x3
                alive2 = full256
                for lut, p0, p1, p2, p3 in blk2:
                    alive2 &= lut[(p0 + p1 * x1 + p2 * x2 + p3 * x3) % 5]
                    if not alive2:
                        break
                while alive2:
                    lsb2 = alive2 & -alive2
                    b2 = lsb2.bit_length() - 1
                    alive2 ^= lsb2
                    x[4] = 1 + (b2 & 3)
                    x[5] = 1 + ((b2 >> 2) & 3)
                    x[6] = 1 + ((b2 >> 4) & 3)
                    x[7] = 1 + ((b2 >> 6) & 3)
                    alive3 = full256
                    for lut, pref in blk3:
                        s = 0
                        for o, val in pref:
                            s += val * x[o]
                        alive3 &= lut[s % 5]
                        if not alive3:
                            break
                    while alive3:
                        lsb3 = alive3 & -alive3
                        b3 = lsb3.bit_length() - 1
                        alive3 ^= lsb3
                        w7_surv += 1
                        x[8] = 1 + (b3 & 3)
                        x[9] = 1 + ((b3 >> 2) & 3)
                        x[10] = 1 + ((b3 >> 4) & 3)
                        x[11] = 1 + ((b3 >> 6) & 3)
                        d = [0] * 12
                        for o in range(12):
                            d[ord_v[o]] = INV5[x[o]]
                        all_ok = True
                        for cw in cls_c["all_proj_cw"]:
                            dw = [0] * 12
                            for j in range(12):
                                tj = tau[j]
                                dw[tj] = (d[tj] * cw[j]) % 5
                            if direct_det_G1_diag_G2(G1, G2, dw) == 0:
                                all_ok = False
                                break
                        if all_ok:
                            div_alg += 1
                            return 0, w7_surv, div_alg

    return 0, w7_surv, div_alg


G_SHARED = None


def build_924_bitset_of_perm_S6(S6_pts, pi, mask_to_idx, complement=False):
    bs = 0
    for p0, p1, p2, p3, p4, p5 in S6_pts:
        nb = (1 << pi[p0]) | (1 << pi[p1]) | (1 << pi[p2]) | (1 << pi[p3]) | (1 << pi[p4]) | (1 << pi[p5])
        if complement:
            nb ^= 0xFFF
        bs |= (1 << mask_to_idx[nb])
    return bs


def run_inv_u_job(job):
    """
    Job for u in 0..28: enumerate MI cosets sig * A_a (a = order[u]) against targets w >= min_v(u),
    then invert tau = h * sig^{-1} and screen all orbits at rank u via 924-bit int bitwise AND.
    """
    u, fixed_v0 = job
    classes, order, orbs, by_u_orbs, am_31, sig_min_okey, sub6, mask_to_idx, allow256, plans, rank_of = G_SHARED
    a = order[u]
    cls_a = classes[a]
    aut_a = cls_a["paut"]
    oidxs = by_u_orbs[u]
    min_v = min(orbs[oi][1] for oi in oidxs)

    # Target class bitmask: all c = order[w] for w in [min_v .. 30]
    tmask = 0
    for w in range(min_v, 31):
        tmask |= (1 << order[w])

    # Precompute forb_b_h[k][hi] = 924-bit bitset of (h^{-1} * sig_oi)(S_6(M_b))^c for each orbit at rank u.
    # Also store (oi, v_oi, b_oi)
    orb_meta = []
    for oi in oidxs:
        _, v_oi, a_oi, b_oi, sig_oi, _ = orbs[oi]
        assert a_oi == a
        s6_b_pts = classes[b_oi]["S6_pts"]
        fb_list = []
        for h in aut_a:
            h_inv = invert_perm(h)
            pi_hb = compose_perm(h_inv, sig_oi)
            fb_list.append(build_924_bitset_of_perm_S6(s6_b_pts, pi_hb, mask_to_idx, complement=True))
        orb_meta.append((oi, v_oi, b_oi, fb_list))

    # Run unrolled bitmask scanner for M_a against tmask.
    p, pm, dc, ba5 = plans[a]
    scan = make_unrolled_scanner(pm, dc, ba5)
    raw_hits = scan(am_31, tmask, POP12, fixed_v0)

    # For each raw hit (alive_c, lvec), invert sig -> rho = sig^{-1}, and for each c in alive_c:
    # build s6_bs = bitset(rho(S_6(M_c))) ONCE, then test s6_bs & fb == 0 for every (oi, h).
    out = []  # (oi, w, c, canon_key, tau_tuple)
    for al_c, lvec in raw_hits:
        # sig[p[i]] = val[i] => rho[val[i]] = p[i]
        rho = [0] * 12
        for i in range(12):
            rho[lvec[i].bit_length() - 1] = p[i]
        trho = tuple(rho)

        tmp = al_c
        while tmp:
            lsb = tmp & -tmp
            c = lsb.bit_length() - 1
            tmp ^= lsb
            w = rank_of[c]
            cls_c = classes[c]
            s6_bs = build_924_bitset_of_perm_S6(cls_c["S6_pts"], trho, mask_to_idx, complement=False)
            for oi, v_oi, b_oi, fb_list in orb_meta:
                if w < v_oi:
                    continue
                for h_idx, fb in enumerate(fb_list):
                    if not (s6_bs & fb):
                        h = aut_a[h_idx]
                        tau = tuple(h[trho[j]] for j in range(12))
                        ck = canon_coset_key(tau, cls_c["paut"])
                        out.append((oi, w, c, ck, tau))
    return ("inv", u, fixed_v0, out)


def run_direct_m19_job(fixed_v0):
    """
    Job for u in {29, 30} (the 6 orbits 94..99, ALL having v = 30 -> w = 30 = M_19 only.):
    Direct 6-bit-parallel forward scan of M_19 against the 6 forbidden unions F_94..F_99!
    """
    classes, order, orbs, by_u_orbs, am_31, sig_min_okey, sub6, mask_to_idx, allow256, plans, rank_of = G_SHARED
    target_ois = [oi for oi in range(len(orbs)) if orbs[oi][0] >= 29]
    n6 = len(target_ois)
    all6 = (1 << n6) - 1
    am6 = [all6] * 4096
    for k, oi in enumerate(target_ois):
        _, _, a, b, sig, _ = orbs[oi]
        bit = 1 << k
        for blk in classes[a]["S6"]:
            am6[0xFFF ^ blk] &= ~bit
        for blk in classes[b]["S6"]:
            nb = 0
            for j in range(12):
                if (blk >> j) & 1:
                    nb |= (1 << sig[j])
            am6[0xFFF ^ nb] &= ~bit

    c19 = order[30]
    p, pm, dc, ba5 = plans[c19]
    scan = make_unrolled_scanner(pm, dc, ba5)
    raw_hits = scan(am6, all6, POP12, fixed_v0)

    out = []
    for al6, lvec in raw_hits:
        tau = [0] * 12
        for i in range(12):
            tau[p[i]] = lvec[i].bit_length() - 1
        ttau = tuple(tau)
        ck = canon_coset_key(ttau, classes[c19]["paut"])
        tmp = al6
        while tmp:
            lsb = tmp & -tmp
            k = lsb.bit_length() - 1
            tmp ^= lsb
            oi = target_ois[k]
            out.append((oi, 30, c19, ck, ttau))
    return ("m19", 30, fixed_v0, out)


def run_w7_orbit_job(args):
    oi, triples_list = args
    classes, order, orbs, by_u_orbs, am_31, sig_min_okey, sub6, mask_to_idx, allow256, plans, rank_of = G_SHARED
    u, v, a, b, sig, exp_tri = orbs[oi]
    G1 = classes[a]["G"]
    G2 = apply_perm(classes[b]["G"], sig)
    det2 = permute_minors6(classes[b]["base_minors"], sig, sub6, mask_to_idx)
    prod12 = [(d1 * d2) % 5 for d1, d2 in zip(classes[a]["base_minors"], det2)]

    zk = ws = da = 0
    for c, tau in triples_list:
        z, w7s, d_a = solve_triple_w7_256way(prod12, G1, G2, classes[c], tau, mask_to_idx, allow256)
        zk += z
        ws += w7s
        da += d_a
    return oi, len(triples_list), zk, ws, da


def main():
    global G_SHARED
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=12)
    args = parser.parse_args()

    t0 = time.perf_counter()
    cpp_dir = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "..", "data", "f5_6"))
    out_dir = os.getcwd()
    os.makedirs(out_dir, exist_ok=True)

    lines = []
    def log(msg=""):
        print(msg, flush=True)
        lines.append(msg)

    log("=" * 80)
    log("INDEPENDENT PURE-PYTHON 3 STDLIB 100-ORBIT & 256-WAY WEIGHT-7 CROSS-CHECK")
    log(f"Zero floats, zero third-party packages, zero shared C++ code ({args.workers} workers)")
    log("=" * 80)

    classes, order, sub6, mask_to_idx = load_classes(cpp_dir)
    rank_of = [0] * 31
    for w, cid in enumerate(order):
        rank_of[cid] = w
    allow256 = build_allow256_table()
    test_dual_codomain_coset_selftest(classes, log)

    strat_path = os.path.join(cpp_dir, "stratified_100_orbits.txt")
    chk_path = os.path.join(cpp_dir, "bench_100_checksums.txt")
    orbs = []
    with open(strat_path, "r") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            p = list(map(int, s.split()))
            orbs.append((p[0], p[1], p[2], p[3], tuple(p[4:16]), p[16]))
    assert len(orbs) == 100

    ref_chk = {}
    with open(chk_path, "r") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            p = list(map(int, s.split()))
            ref_chk[(p[0], p[1], p[2], p[3], tuple(p[4:16]))] = (p[16], p[17], p[18])
    assert len(ref_chk) == 100

    # Direct 2-mode MI verification on all 100 orbits + group by u
    by_u_orbs = {}
    sig_min_okey = []
    for oi, (u, v, a, b, sig, _) in enumerate(orbs):
        assert order[u] == a and order[v] == b
        by_u_orbs.setdefault(u, []).append(oi)
        for blk in classes[b]["S6"]:
            nb = 0
            for j in range(12):
                if (blk >> j) & 1:
                    nb |= (1 << sig[j])
            assert not classes[a]["inS6"][0xFFF ^ nb], f"Orbit {oi} not MI."
        sig_min_okey.append(min_double_orbit_key(sig, classes[a]["paut"], classes[b]["paut"]))

    # 31-bit allow_mask: bit c is 1 iff 6-subset m NOT in S_6(M_c)^c
    ALL31 = (1 << 31) - 1
    am_31 = [ALL31] * 4096
    for c in range(31):
        bit = 1 << c
        for blk in classes[c]["S6"]:
            am_31[0xFFF ^ blk] &= ~bit

    plans = [build_best_plan(classes[c]) for c in range(31)]
    G_SHARED = (classes, order, orbs, by_u_orbs, am_31, sig_min_okey, sub6, mask_to_idx, allow256, plans, rank_of)

    # Build Phase 1 jobs:
    # - u = 0..28 via exact inversion symmetry + 924-bit int screening (split depth 0 if |PAut| <= 12)
    # - u = 29..30 (6 orbits, all w=30 only) via 12 split direct M_19 jobs.
    inv_jobs = []
    for u in range(28, -1, -1):
        a = order[u]
        dc0 = plans[a][2][0]
        if classes[a]["paut_sz"] <= 12 and dc0 < 11:
            for v0 in range(12 - dc0):
                inv_jobs.append((u, v0))
        else:
            inv_jobs.append((u, -1))

    m19_jobs = list(range(12))

    log(f"[STEP 1] Launching exact 3-mode enumeration ({len(inv_jobs)} inv jobs + {len(m19_jobs)} M_19 jobs, {args.workers} workers)...")
    t_scan = time.perf_counter()
    ctx = mp.get_context("fork")

    # Deduplicate cosets per (oi, w) using dict[ck] = tau.
    orbit_cosets = [{} for _ in range(100)]

    with ctx.Pool(processes=args.workers) as pool:
        # Launch m19_jobs first (longest individual jobs ~30s each) so workers pack optimally.
        f_m19 = [pool.apply_async(run_direct_m19_job, (v0,)) for v0 in m19_jobs]
        f_inv = [pool.apply_async(run_inv_u_job, (jb,)) for jb in inv_jobs]

        done_m19 = 0
        for fut in f_m19:
            _, _, v0, out = fut.get()
            done_m19 += 1
            for oi, w, c, ck, tau in out:
                orbit_cosets[oi][(w, ck)] = (c, tau)
        log(f"  [progress] 12/12 M_19 (u=29..30) subjobs done in {time.perf_counter()-t_scan:.2f}s")

        done_inv = 0
        for fut in f_inv:
            _, u, v0, out = fut.get()
            done_inv += 1
            for oi, w, c, ck, tau in out:
                orbit_cosets[oi][(w, ck)] = (c, tau)
            if done_inv % 40 == 0 or done_inv == len(f_inv):
                log(f"  [progress] {done_inv}/{len(f_inv)} inversion subjobs done ({time.perf_counter()-t_scan:.2f}s)")

    scan_dt = time.perf_counter() - t_scan

    # Apply exact S_3 tie-breaker (w == v_oi => min_double_orbit_key(tau) >= sig_min_okey[oi])
    # and verify 100/100 DIGIT-FOR-DIGIT match to stratified_100_orbits.txt.
    orbit_triples = [[] for _ in range(100)]
    tot_tri = 0
    for oi, (u, v, a, b, sig, exp_tri) in enumerate(orbs):
        for (w, ck), (c, tau) in orbit_cosets[oi].items():
            if w == v:
                if min_double_orbit_key(tau, classes[a]["paut"], classes[b]["paut"]) < sig_min_okey[oi]:
                    continue
            orbit_triples[oi].append((c, tau))
        got = len(orbit_triples[oi])
        assert got == exp_tri, f"TRIPLE COUNT MISMATCH on orb {oi} (u={u},v={v},M_{a},M_{b}): py={got} != cpp={exp_tri}"
        tot_tri += got
    log(f"[PASS 1] 100/100 orbits matched EXACT S_3-reduced triple counts ({tot_tri:,} total triples) in {scan_dt:.2f}s.")

    # Phase 2: Independent 256-way Weight-7 Hyperplane Avoidance Solver across ALL 28,003 triples.
    log(f"[STEP 2] Running independent 256-way Weight-7 solver across ALL {tot_tri:,} triples ({args.workers} workers)...")
    t_w7 = time.perf_counter()
    w7_jobs = [(oi, orbit_triples[oi]) for oi in range(100)]
    with ctx.Pool(processes=args.workers) as pool:
        w7_res = pool.map(run_w7_orbit_job, w7_jobs)
    w7_dt = time.perf_counter() - t_w7
    w7_res.sort(key=lambda r: r[0])

    # Verify 100/100 EXACT match against bench_100_checksums.txt and exact 64-bit checksum.
    by_u = {}
    for oi, tri_cnt, zk, ws, da in w7_res:
        by_u.setdefault(orbs[oi][0], []).append((oi, tri_cnt, zk, ws, da))

    tot_zk = 0
    tot_w7 = 0
    tot_div = 0
    checksum = 0
    for u in sorted(by_u.keys()):
        for oi, tri_cnt, zk, ws, da in by_u[u]:
            u_, v, a, b, sig, exp_tri = orbs[oi]
            rt, rw7, rda = ref_chk[(u_, v, a, b, sig)]
            assert tri_cnt == rt == exp_tri and ws == rw7 and da == rda, \
                f"MISMATCH orb {oi}: py=({tri_cnt},{ws},{da}) != cpp=({rt},{rw7},{rda})"
            tot_zk += zk
            tot_w7 += ws
            tot_div += da
            checksum = ((checksum * 1315423911) & 0xFFFFFFFFFFFFFFFF) ^ (tri_cnt << 16) ^ ws
            if oi % 10 == 0 or ws > 0 or oi == 99:
                log(f"  orb {oi:2d} (u={u_:2d},v={v:2d},M_{a:2d},M_{b:2d}): "
                    f"s3_tri={tri_cnt:4d}, zk={zk:2d}, w7_surv={ws}, div={da} [EXACT MATCH]")

    assert tot_tri == 28003 and tot_zk == 0 and tot_w7 == 0 and tot_div == 0
    assert checksum == 0x62d194baa3a70000, f"Checksum mismatch: 0x{checksum:x} != 0x62d194baa3a70000"

    log("\n" + "=" * 80)
    log(f"100-ORBIT PURE-PYTHON CROSS-CHECK COMPLETE (3-mode: {scan_dt:.2f}s, W7: {w7_dt:.2f}s, total: {time.perf_counter()-t0:.2f}s)")
    log(f"  Orbits verified           : 100 / 100 (across all 31 classes M_0..M_30)")
    log(f"  Total S_3-reduced triples : {tot_tri:,} (100/100 EXACT MATCH to C++ & CUDA A/B)")
    log(f"  Total instant 0-row kills : {tot_zk:,} (EXACT MATCH)")
    log(f"  Total Weight-7 survivors  : {tot_w7:,} (100/100 EXACT MATCH)")
    log(f"  Total division algebras   : {tot_div} (100/100 EXACT MATCH)")
    log(f"  Exact 64-bit checksum     : 0x{checksum:x} == 0x62d194baa3a70000 (BIT-FOR-BIT EXACT.)")
    log("=" * 80)

    out_path = os.path.join(out_dir, "verify_100_orbits_and_w7.log")
    with open(out_path, "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"[SAVED] {out_path}")


if __name__ == "__main__":
    main()
