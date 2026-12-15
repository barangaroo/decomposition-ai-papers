#!/usr/bin/env python3
"""
emit_lean_shards.py — Convert certs/c15_proof.cert into 16 balanced pure-kernel Lean 4
certificate shard modules (CertShard00..CertShard15) + AllComps.lean, each verified by
pure kernel `by decide` (ZERO `native_decide`).
"""
import math
import os
import sys

ROOT = os.environ.get("C15_ROOT") or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CERT_PATH = f"{ROOT}/certs/c15_proof.cert"
OUT_DIR = f"{ROOT}/lean/Circles15"

SCALE = 16777216
QR = 65536
R15_SCALE = 100000000
R15_HI_N = 352135697
PI_LO_N = 52707167
TWO_PI_HI_N = 105414369
U_TH0_N = 4764417

def cdiv(a, b):
    return (a + b - 1) // b

def p8_lo(u):
    u2 = (u * u) // SCALE
    p0 = 2 * u
    u3 = (u * u2) // SCALE;   p1 = u3 // 3
    u5 = (u3 * u2) // SCALE;  p2 = (3 * u5) // 20
    u7 = (u5 * u2) // SCALE;  p3 = (5 * u7) // 56
    u9 = (u7 * u2) // SCALE;  p4 = (35 * u9) // 576
    u11 = (u9 * u2) // SCALE; p5 = (63 * u11) // 1408
    u13 = (u11 * u2) // SCALE; p6 = (231 * u13) // 6656
    u15 = (u13 * u2) // SCALE; p7 = (143 * u15) // 5120
    return p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7

def p8_hi(v):
    v2 = cdiv(v * v, SCALE)
    p0 = 2 * v
    v3 = cdiv(v * v2, SCALE);   p1 = cdiv(v3, 3)
    v5 = cdiv(v3 * v2, SCALE);  p2 = cdiv(3 * v5, 20)
    v7 = cdiv(v5 * v2, SCALE);  p3 = cdiv(5 * v7, 56)
    v9 = cdiv(v7 * v2, SCALE);  p4 = cdiv(35 * v9, 576)
    v11 = cdiv(v9 * v2, SCALE); p5 = cdiv(63 * v11, 1408)
    v13 = cdiv(v11 * v2, SCALE); p6 = cdiv(231 * v13, 6656)
    v15 = cdiv(v13 * v2, SCALE); p7 = cdiv(143 * v15, 5120)
    v17 = cdiv(v15 * v2, SCALE); p8 = cdiv(v17, 20)
    return p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8

TH0_LO_N = p8_lo(U_TH0_N)

def check_theta_pos_corner(a, b, u):
    d = abs(a - b)
    if d >= 2 * QR:
        return u == 0
    if a + b <= 2 * QR:
        return u <= SCALE
    return 4 * a * b * u * u <= (4 * QR * QR - d * d) * SCALE * SCALE

def check_theta_neg_corner(a, b, v):
    if a + b <= 2 * QR:
        return True
    apb = a + b
    return (apb * apb - 4 * QR * QR) * SCALE * SCALE <= 4 * a * b * v * v

def check_psi_hint(a, u):
    if R15_HI_N * QR <= a * R15_SCALE:
        return False
    d = R15_HI_N * QR - a * R15_SCALE
    if d >= 2 * QR * R15_SCALE:
        return u == 0
    return (4 * a * R15_HI_N * QR * R15_SCALE * u * u <=
            (4 * (QR * R15_SCALE) * (QR * R15_SCALE) - d * d) * SCALE * SCALE)

def u_theta(a, b):
    d = abs(a - b)
    if d >= 2 * QR:
        return 0
    if a + b <= 2 * QR:
        return SCALE
    u = math.isqrt(((4 * QR * QR - d * d) * SCALE * SCALE) // (4 * a * b))
    while not check_theta_pos_corner(a, b, u):
        u -= 1
    return u

def v_theta(a, b):
    if a + b <= 2 * QR:
        return 0
    apb = a + b
    num = (apb * apb - 4 * QR * QR) * SCALE * SCALE
    den = 4 * a * b
    v = math.isqrt(cdiv(num, den))
    while v * v * den < num:
        v += 1
    assert check_theta_neg_corner(a, b, v)
    return v

def u_psi(a):
    d = R15_HI_N * QR - a * R15_SCALE
    if d >= 2 * QR * R15_SCALE:
        return 0
    num = (4 * (QR * R15_SCALE) ** 2 - d * d) * SCALE * SCALE
    den = 4 * a * R15_HI_N * QR * R15_SCALE
    u = math.isqrt(num // den)
    while not check_psi_hint(a, u):
        u -= 1
    return u

def propagate_lower(lo, hi):
    n = len(lo)
    out = []
    for j in range(n):
        acc = lo[j]
        for i in range(n):
            if i != j:
                b = max(0, 2 * QR - hi[i])
                if b > acc:
                    acc = b
        out.append(acc)
    return out

def main():
    with open(CERT_PATH) as f:
        tokens = f.read().split()

    assert tokens[0] == "C15_CERT_V1"
    qr, d15_hi, c316, c14, cone, alo, ahi, n5, n6, n7 = [int(x) for x in tokens[1:11]]
    assert qr == QR and d15_hi == 156332 and c316 == 12288 and c14 == 16384 and cone == 65536
    assert alo == 109449 and ahi == 113544
    idx = 11

    cases5, cases6, cases7 = [], [], []
    min_margin = 10**18
    total_leaves = 0
    total_edges = 0
    neg_edges = 0

    for _ in range(n5 + n6 + n7):
        assert tokens[idx] == "CASE"; idx += 1
        n_in, n_out = int(tokens[idx]), int(tokens[idx + 1]); idx += 2
        comp = [int(tokens[idx + j]) for j in range(n_in)]; idx += n_in
        nodes = []
        oi = 0
        for k in range(n_in):
            nodes.append((False, k))
            for _s in range(comp[k]):
                nodes.append((True, oi)); oi += 1
        assert len(nodes) == 15 and oi == n_out

        if n_in == 5:
            lo = [c316] * 5; hi = [d15_hi] * 5
            is22222 = (comp == [2, 2, 2, 2, 2])
        elif n_in == 6:
            lo = [c316] * 6; hi = [d15_hi] * 6
            is22222 = False
        else:
            lo = [c14] + [cone] * 6; hi = [cone] + [d15_hi] * 6
            is22222 = False

        leaf_count = 0

        def parse_tree(lo, hi):
            nonlocal idx, leaf_count, total_leaves, total_edges, neg_edges, min_margin
            tok = tokens[idx]; idx += 1
            if tok == "S":
                dim, cut = int(tokens[idx]), int(tokens[idx + 1]); idx += 2
                assert lo[dim] < cut < hi[dim]
                hiL = list(hi); hiL[dim] = cut
                left = parse_tree(lo, hiL)
                loR = list(lo); loR[dim] = cut
                right = parse_tree(loR, hi)
                return ("S", dim, cut, left, right)
            assert tok == "L"
            kind = tokens[idx]; idx += 1
            leaf_count += 1
            total_leaves += 1
            if kind == "A":
                assert is22222 and all(109449 <= lo[k] and hi[k] <= 113544 for k in range(5))
                return ("A",)
            if kind == "Y":
                assert is22222
                assert any(hi[0] < lo[k] for k in range(1, 5)) or hi[4] < lo[1]
                return ("Y",)
            if kind == "P":
                pi, pj = int(tokens[idx]), int(tokens[idx + 1]); idx += 2
                # Find any pair with hi[i] + hi[j] <= 2*QR
                if hi[pi] + hi[pj] <= 2 * QR:
                    return ("P", pi, pj)
                for i in range(n_in):
                    for j in range(i + 1, n_in):
                        if hi[i] + hi[j] <= 2 * QR:
                            return ("P", i, j)
                raise RuntimeError("No empty pair found for L P")
            assert kind == "C"
            clen = int(tokens[idx]); idx += 1
            cnodes, ets = [], []
            for _s in range(clen):
                cnodes.append(int(tokens[idx])); ets.append(int(tokens[idx + 1])); idx += 2
            # If box is empty under pair sum, emit ("P", i, j) directly!
            for i in range(n_in):
                for j in range(i + 1, n_in):
                    if hi[i] + hi[j] <= 2 * QR:
                        return ("P", i, j)
            l = propagate_lower(lo, hi)
            steps = []
            sum_lb = 0
            wind = 0
            for s in range(clen):
                u = cnodes[s]
                v = cnodes[(s + 1) % clen]
                et = ets[s]
                if not (u < v):
                    wind += 1
                tu, iu = nodes[u]
                tv, iv = nodes[v]
                if et == 0:
                    steps.append((u, "z"))
                    w = 0
                elif et == 1:
                    assert (not tu) and (not tv) and iu != iv
                    lu, hu = l[iu], hi[iu]
                    lv, hv = l[iv], hi[iv]
                    corners = [(lu, lv), (lu, hv), (hu, lv), (hu, hv)]
                    all_neg = all(a * a + b * b < 4 * QR * QR for a, b in corners)
                    if all_neg:
                        vh = max(v_theta(a, b) for a, b in corners)
                        assert 2 * vh * vh <= SCALE * SCALE
                        assert all(check_theta_neg_corner(a, b, vh) for a, b in corners)
                        w = max(0, PI_LO_N - p8_hi(vh))
                        steps.append((u, "n", vh))
                        neg_edges += 1
                    else:
                        uh = min(u_theta(a, b) for a, b in corners)
                        assert all(check_theta_pos_corner(a, b, uh) for a, b in corners)
                        w = p8_lo(uh)
                        steps.append((u, "p", uh))
                    total_edges += 1
                elif et == 2:
                    assert tu and tv and iu != iv
                    cnt = (iv + n_out - iu) % n_out
                    assert 0 < cnt < n_out
                    w = cnt * TH0_LO_N
                    steps.append((u, "o"))
                elif et == 3:
                    ii = iu if (not tu and tv) else iv
                    uh = u_psi(l[ii])
                    assert check_psi_hint(l[ii], uh)
                    w = p8_lo(uh)
                    steps.append((u, "s", uh))
                    total_edges += 1
                else:
                    raise RuntimeError(f"Unknown et {et}")
                sum_lb += w
            assert wind >= 1 and wind * TWO_PI_HI_N < sum_lb, f"Cycle failed: {sum_lb} <= {wind * TWO_PI_HI_N}"
            margin = sum_lb - wind * TWO_PI_HI_N
            if margin < min_margin:
                min_margin = margin
            return ("C", steps)

        tree = parse_tree(lo, hi)
        entry = (n_in, n_out, comp, leaf_count, tree)
        if n_in == 5:
            cases5.append(entry)
        elif n_in == 6:
            cases6.append(entry)
        else:
            cases7.append(entry)

    assert idx == len(tokens)
    print(f"Parsed & verified 100% of cert: {len(cases5)} + {len(cases6)} + {len(cases7)} = {len(cases5)+len(cases6)+len(cases7)} comps")
    print(f"Total leaves={total_leaves}, total_edges={total_edges} (neg_edges={neg_edges}), min_margin={min_margin} ({min_margin/SCALE:.7f} rad)")

    # Format a CertTree compactly using local short constructors!
    def fmt_step(st):
        u, tag = st[0], st[1]
        if tag == "z": return f"({u}, hz)"
        if tag == "o": return f"({u}, ho)"
        if tag == "p": return f"({u}, hp {st[2]})"
        if tag == "n": return f"({u}, hn {st[2]})"
        if tag == "s": return f"({u}, hs {st[2]})"
        raise ValueError(tag)

    def fmt_tree(t):
        tag = t[0]
        if tag == "S":
            return f"(S {t[1]} {t[2]} {fmt_tree(t[3])} {fmt_tree(t[4])})"
        if tag == "A": return "LA"
        if tag == "Y": return "LY"
        if tag == "P": return f"(LP {t[1]} {t[2]})"
        if tag == "C":
            st = ", ".join(fmt_step(x) for x in t[1])
            return f"(LC [{st}])"
        raise ValueError(tag)

    # Balance across 16 shards:
    # Shard 00: (5,10) [2,2,2,2,2] alone (3,821 leaves)
    # Shards 01..03: remaining (5,10) (3 shards)
    # Shards 04..10: (6,9) (7 shards)
    # Shards 11..15: (7,8) (5 shards)
    def greedy_pack(items, n_buckets):
        buckets = [[] for _ in range(n_buckets)]
        weights = [0] * n_buckets
        for it in sorted(items, key=lambda x: -x[3]):
            bi = min(range(n_buckets), key=lambda k: weights[k])
            buckets[bi].append(it)
            weights[bi] += it[3]
        return buckets

    c5_222 = [x for x in cases5 if x[2] == [2, 2, 2, 2, 2]]
    c5_rest = [x for x in cases5 if x[2] != [2, 2, 2, 2, 2]]
    shards = [c5_222] + greedy_pack(c5_rest, 3) + greedy_pack(cases6, 7) + greedy_pack(cases7, 5)
    assert len(shards) == 16

    for si, bucket in enumerate(shards):
        mod_name = f"CertShard{si:02d}"
        leaves_s = sum(x[3] for x in bucket)
        n_in0 = bucket[0][0]
        print(f"  {mod_name}: n_in={n_in0}, comps={len(bucket)}, leaves={leaves_s}")
        lines = [
            "import Circles15.TreeChecker",
            "",
            "namespace Circles15",
            "",
            "private abbrev S := CertTree.split",
            "private abbrev LA := CertTree.anal",
            "private abbrev LY := CertTree.sym",
            "private abbrev LP := CertTree.pair",
            "private abbrev LC := CertTree.cycle",
            "private abbrev hz := EdgeHint.zero",
            "private abbrev hp := EdgeHint.thPos",
            "private abbrev hn := EdgeHint.thNeg",
            "private abbrev ho := EdgeHint.outer",
            "private abbrev hs := EdgeHint.psi",
            "",
        ]
        # Group into sub-chunks of ~300 leaves each inside the shard so `by decide` never hits maxRecDepth!
        chunk_defs = []
        cur = []
        cur_w = 0
        # For Shard00 ([2,2,2,2,2]), single tree of 3821 leaves is checked directly.
        if n_in0 == 5:
            lo_s = "[12288, 12288, 12288, 12288, 12288]"
            hi_s = "[156332, 156332, 156332, 156332, 156332]"
            n_out0 = 10
        elif n_in0 == 6:
            lo_s = "[12288, 12288, 12288, 12288, 12288, 12288]"
            hi_s = "[156332, 156332, 156332, 156332, 156332, 156332]"
            n_out0 = 9
        else:
            lo_s = "[16384, 65536, 65536, 65536, 65536, 65536, 65536]"
            hi_s = "[65536, 156332, 156332, 156332, 156332, 156332, 156332]"
            n_out0 = 8

        def tree_size(t):
            if t[0] == "S":
                return tree_size(t[3]) + tree_size(t[4])
            return 1

        entries_s = []
        sub_counter = 0
        for ci, (_, _, comp, _, tree) in enumerate(bucket):
            cname = f"tree_{si:02d}_{ci}"
            if tree_size(tree) > 300:
                # Factor out subtrees of size <= 250 into separate defs so codegen never hits recursion depth!
                def emit_factored(t):
                    nonlocal sub_counter
                    if t[0] == "S" and tree_size(t) > 250:
                        l_expr = emit_factored(t[3])
                        r_expr = emit_factored(t[4])
                        return f"(S {t[1]} {t[2]} {l_expr} {r_expr})"
                    sname = f"sub_{si:02d}_{sub_counter}"
                    sub_counter += 1
                    lines.append(f"private def {sname} : CertTree :=")
                    lines.append(f"  {fmt_tree(t)}")
                    lines.append("")
                    return sname
                top_expr = emit_factored(tree)
                lines.append(f"private def {cname} : CertTree :=")
                lines.append(f"  {top_expr}")
                lines.append("")
            else:
                lines.append(f"private def {cname} : CertTree :=")
                lines.append(f"  {fmt_tree(tree)}")
                lines.append("")
            comp_s = "[" + ", ".join(str(x) for x in comp) + "]"
            entries_s.append(f"({comp_s}, {cname})")

        lines.append(f"def shard{si:02d}Entries : List (List Nat × CertTree) :=")
        lines.append("  [" + ",\n   ".join(entries_s) + "]")
        lines.append("")
        lines.append(f"def shard{si:02d}Keys : List (List Nat) := shard{si:02d}Entries.map Prod.fst")
        lines.append("")
        if n_in0 == 5:
            check_expr = f"shard{si:02d}Entries.all (fun p => checkTree p.1 5 10 (p.1 == [2, 2, 2, 2, 2]) {lo_s} {hi_s} p.2)"
            prop_s = f"∀ c ∈ shard{si:02d}Keys, IsEmpty (ConfigInBox c 5 10 (c == [2, 2, 2, 2, 2]) {lo_s} {hi_s})"
        else:
            check_expr = f"shard{si:02d}Entries.all (fun p => checkTree p.1 {n_in0} {n_out0} false {lo_s} {hi_s} p.2)"
            prop_s = f"∀ c ∈ shard{si:02d}Keys, IsEmpty (ConfigInBox c {n_in0} {n_out0} false {lo_s} {hi_s})"

        lines.append("set_option maxRecDepth 200000 in")
        lines.append("set_option maxHeartbeats 2000000 in")
        lines.append(f"theorem shard{si:02d}_check : {check_expr} = true := by decide")
        lines.append("")
        lines.append(f"theorem shard{si:02d}_sound : {prop_s} := by")
        lines.append("  intro c hc")
        lines.append(f"  rcases List.mem_map.mp hc with ⟨⟨c', t⟩, hmem, rfl⟩")
        lines.append(f"  exact checkTree_sound (List.all_eq_true.mp shard{si:02d}_check ⟨c', t⟩ hmem)")
        lines.append("")
        lines.append("end Circles15")
        lines.append("")

        out_path = f"{OUT_DIR}/{mod_name}.lean"
        with open(out_path, "w") as out_f:
            out_f.write("\n".join(lines))

    print(f"Wrote 16 shard files to {OUT_DIR}/CertShard00.lean .. CertShard15.lean!")

if __name__ == "__main__":
    main()
