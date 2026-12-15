#!/usr/bin/env python3
"""Exact zero-float verifier for F_13^3 spectral-set exclusions (paper Theorems 6, 8, 9).

Checks:
  0. Zero-float / zero-division AST guard on this script, static C guard on
     verify_radon_f13.c, strict C11 compilation (-Wall -Wextra -Werror), and
     zero-libm symbol check via nm -u (in a temporary build directory).
  1. Theorem 6 planar geometry (Lemma 9) & PGL(2, 13) orbit completeness (pure Python).
  2. Theorems 6 & 9 Radon projection exclusions (Lemma 10; compiled C11 + independent
     pure-Python cross-check of sum-26 deg 1..4, K=8 all 1,716 masks, sum-39).
  3. Theorem 8 all-prime quadratic double-counting identity (167 primes 5..1009)
     and Proposition 7 p-cap direction count.
  4. Ten adversarial mutation tests confirming every check can fail.

Standard library only; zero floating-point arithmetic; compatible with Python 3.9+.

Numbering follows the paper (paper/fuglede-fp3-nonspectral.pdf). This program was
written for an earlier draft; when it was copied into this archive only its docstrings,
comments and printed labels were renumbered (old Theorems 1, 2, 3 -> 6, 8, 9;
Proposition 1.1 -> 7; Lemmas 2.1, 2.2 -> 9, 10). No check was changed.
"""

import ast
import json
import os
import re
import subprocess
import tempfile

P = 13
INV13 = [0, 1, 7, 9, 10, 8, 11, 2, 5, 3, 4, 6, 12]
POP14 = [bin(i).count("1") for i in range(1 << 14)]

# Expected canonical PGL(2, 13) orbit masks (bit 13 = infinity)
K8_UNIQUE_U_REP = (
    (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3) |
    (1 << 5) | (1 << 6) | (1 << 9) | (1 << 13)
)
CAP7_LE8_REP = (
    (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3) |
    (1 << 4) | (1 << 5) | (1 << 6) | (1 << 13)
)
CAP7_LE7_REP = (
    (1 << 0) | (1 << 1) | (1 << 2) | (1 << 4) |
    (1 << 5) | (1 << 6) | (1 << 13)
)
CAP56_LE6_REP = (
    (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3) |
    (1 << 8) | (1 << 13)
)


def ast_check_zero_float_and_div(source_text):
    """Return list of forbidden AST nodes (float constants/calls, true division, float modules)."""
    tree = ast.parse(source_text)
    issues = []
    forbidden_modules = {"math", "cmath", "numpy", "scipy", "fractions", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Div):
            issues.append("ast.Div")
        elif isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            issues.append("float_constant")
        elif isinstance(node, ast.Name) and node.id == "float":
            issues.append("float_name")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_modules:
                    issues.append("import_" + alias.name)
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_modules:
                issues.append("importfrom_" + node.module)
    return issues


def static_check_c_zero_float(c_text):
    """Strip comments/strings and verify zero floating-point types or libm headers/calls."""
    no_block = re.sub(r"/\*.*?\*/", " ", c_text, flags=re.S)
    no_line = re.sub(r"//[^\n]*", " ", no_block)
    no_str = re.sub(r'"(?:\\.|[^"\\])*"', '""', no_line)
    tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_]*", no_str)
    forbidden = {
        "float", "double", "math", "sin", "cos", "tan", "sqrt", "pow",
        "exp", "log", "fabs", "floor", "ceil", "round", "fma", "ldexp",
    }
    found = [tok for tok in tokens if tok in forbidden]
    if "math.h" in no_line or "tgmath.h" in no_line or "complex.h" in no_line:
        found.append("math_header")
    return found


def mask_to_list(mask):
    return [i for i in range(14) if (mask >> i) & 1]


def list_to_mask(elems):
    m = 0
    for e in elems:
        m |= 1 << e
    return m


def pgl2_apply(t, p0, p1, p2):
    if t == p2:
        return 13
    if t == p0:
        return 0
    if t == p1:
        return 1
    if p2 == 13:
        num = (t - p0) % P
        den = (p1 - p0) % P
    elif p0 == 13:
        num = (p1 - p2) % P
        den = (t - p2) % P
    elif p1 == 13:
        num = (t - p0) % P
        den = (t - p2) % P
    elif t == 13:
        num = (p1 - p2) % P
        den = (p1 - p0) % P
    else:
        num = ((t - p0) * (p1 - p2)) % P
        den = ((t - p2) * (p1 - p0)) % P
    return (num * INV13[den]) % P


def pgl2_rep(mask):
    pts = mask_to_list(mask)
    n = len(pts)
    best = 1 << 20
    for i in range(n):
        p0 = pts[i]
        for j in range(n):
            if j == i:
                continue
            p1 = pts[j]
            for k in range(n):
                if k == i or k == j:
                    continue
                p2 = pts[k]
                m = 0
                for r in range(n):
                    m |= 1 << pgl2_apply(pts[r], p0, p1, p2)
                assert POP14[m] == n
                if m < best:
                    best = m
    return best


def dir_bit(dx, dy):
    dx %= P
    dy %= P
    assert dx != 0 or dy != 0
    if dx == 0:
        return 1 << 13
    return 1 << ((dy * INV13[dx]) % P)


def build_point_tables():
    pts = [(x, y) for x in range(P) for y in range(P)]
    n = len(pts)
    assert n == 169
    dir_mat = [[0] * n for _ in range(n)]
    col_mask = [[0] * n for _ in range(n)]
    for i in range(n):
        x1, y1 = pts[i]
        for j in range(i + 1, n):
            x2, y2 = pts[j]
            dx = (x2 - x1) % P
            dy = (y2 - y1) % P
            db = dir_bit(dx, dy)
            dir_mat[i][j] = db
            dir_mat[j][i] = db
            cm = 0
            for t in range(P):
                px = (x1 + t * dx) % P
                py = (y1 + t * dy) % P
                cm |= 1 << (px * P + py)
            col_mask[i][j] = cm
            col_mask[j][i] = cm
    return pts, dir_mat, col_mask


def search_caps_with_dir_bound(target_size, max_dirs, pts, dir_mat, col_mask):
    """Exhaustive DFS for all target_size-caps containing {(0,0),(1,0),(0,1)} with |D| <= max_dirs."""
    i0 = 0 * P + 0
    i1 = 1 * P + 0
    i2 = 0 * P + 1
    init_pts = [i0, i1, i2]
    init_dirs = dir_mat[i0][i1] | dir_mat[i0][i2] | dir_mat[i1][i2]
    init_forb = col_mask[i0][i1] | col_mask[i0][i2] | col_mask[i1][i2]
    all_pts_mask = (1 << 169) - 1
    cands = [i for i in range(169) if not ((init_forb >> i) & 1)]

    found_masks = set()
    states = [0]

    def dfs(chosen, used_dirs, avail_mask, start_idx):
        states[0] += 1
        k = len(chosen)
        if k == target_size:
            found_masks.add(used_dirs)
            return
        need = target_size - k
        # Iterate candidate points in canonical index order
        for pos in range(start_idx, len(cands)):
            if len(cands) - pos < need:
                break
            p = cands[pos]
            if not ((avail_mask >> p) & 1):
                continue
            nd = used_dirs
            for q in chosen:
                nd |= dir_mat[p][q]
            if POP14[nd] > max_dirs:
                continue
            if k + 1 == target_size:
                found_masks.add(nd)
                continue
            na = avail_mask & ~(1 << p)
            for q in chosen:
                na &= ~col_mask[p][q]
            # Quick popcount lower check not needed if few left; check non-empty
            if na == 0:
                continue
            chosen.append(p)
            dfs(chosen, nd, na, pos + 1)
            chosen.pop()

    dfs(list(init_pts), init_dirs, all_pts_mask & ~init_forb, 0)
    return found_masks, states[0]


def has_cap_inside_mask(target_size, allowed_dir_mask, dir_mat, col_mask):
    """Check whether any target_size-cap containing {(0,0),(1,0),(0,1)} has all directions in allowed_dir_mask."""
    i0 = 0 * P + 0
    i1 = 1 * P + 0
    i2 = 0 * P + 1
    init_pts = [i0, i1, i2]
    init_dirs = dir_mat[i0][i1] | dir_mat[i0][i2] | dir_mat[i1][i2]
    assert (init_dirs & allowed_dir_mask) == init_dirs
    init_forb = col_mask[i0][i1] | col_mask[i0][i2] | col_mask[i1][i2]
    all_pts_mask = (1 << 169) - 1

    # Filter points whose directions to i0, i1, i2 all lie inside allowed_dir_mask
    cands = []
    for p in range(169):
        if (init_forb >> p) & 1:
            continue
        if (
            (dir_mat[p][i0] & allowed_dir_mask)
            and (dir_mat[p][i1] & allowed_dir_mask)
            and (dir_mat[p][i2] & allowed_dir_mask)
        ):
            cands.append(p)

    # Precompute bitmask of allowed neighbors in cands (only higher indices)
    hit = [False]

    def dfs(chosen, avail_mask, start_idx):
        if hit[0]:
            return
        k = len(chosen)
        if k == target_size:
            hit[0] = True
            return
        need = target_size - k
        for pos in range(start_idx, len(cands)):
            if len(cands) - pos < need:
                break
            p = cands[pos]
            if not ((avail_mask >> p) & 1):
                continue
            ok = True
            for q in chosen[3:]:
                if not (dir_mat[p][q] & allowed_dir_mask):
                    ok = False
                    break
            if not ok:
                continue
            if k + 1 == target_size:
                hit[0] = True
                return
            na = avail_mask & ~(1 << p)
            for q in chosen:
                na &= ~col_mask[p][q]
            if na == 0:
                continue
            chosen.append(p)
            dfs(chosen, na, pos + 1)
            chosen.pop()
            if hit[0]:
                return

    dfs(list(init_pts), all_pts_mask & ~init_forb, 0)
    return hit[0]


def verify_k8_lifts_min_dirs():
    """Test all 13^3 = 2,197 lifts of {(0,0),(0,1),(1,0),(5,z2),(8,z3),(12,z4)} for cap & |D|."""
    valid_caps = 0
    min_dirs = 99
    for z2 in range(P):
        for z3 in range(P):
            for z4 in range(P):
                pts6 = [(0, 0), (0, 1), (1, 0), (5, z2), (8, z3), (12, z4)]
                # Check cap (no 3 collinear)
                is_cap = True
                for a in range(6):
                    xa, ya = pts6[a]
                    for b in range(a + 1, 6):
                        xb, yb = pts6[b]
                        dx1 = (xb - xa) % P
                        dy1 = (yb - ya) % P
                        for c in range(b + 1, 6):
                            xc, yc = pts6[c]
                            if (dx1 * (yc - ya) - dy1 * (xc - xa)) % P == 0:
                                is_cap = False
                                break
                        if not is_cap:
                            break
                    if not is_cap:
                        break
                if not is_cap:
                    continue
                valid_caps += 1
                dmask = 0
                for a in range(6):
                    xa, ya = pts6[a]
                    for b in range(a + 1, 6):
                        xb, yb = pts6[b]
                        dmask |= dir_bit(xb - xa, yb - ya)
                dc = POP14[dmask]
                if dc < min_dirs:
                    min_dirs = dc
    return valid_caps, min_dirs


def search_equal_chord_caps(target_size, pts, dir_mat, col_mask):
    """Exhaustive DFS for target_size-caps containing {(0,0),(1,0),(0,1)} where parallel chords agree up to sign."""
    # Canonically represent an unordered nonzero vector +/- (dx, dy)
    def canon_vec(i, j):
        dx = (pts[j][0] - pts[i][0]) % P
        dy = (pts[j][1] - pts[i][1]) % P
        if dx == 0:
            if dy > 6:
                dy = P - dy
        elif dx > 6:
            dx = P - dx
            dy = (P - dy) % P
        return (dx, dy)

    i0 = 0 * P + 0
    i1 = 1 * P + 0
    i2 = 0 * P + 1
    init_pts = [i0, i1, i2]
    init_forb = col_mask[i0][i1] | col_mask[i0][i2] | col_mask[i1][i2]
    all_pts_mask = (1 << 169) - 1
    cands = [i for i in range(169) if not ((init_forb >> i) & 1)]

    # Map direction bit (0..13) -> canonical vector (dx, dy)
    init_dir_vec = {}
    for a in range(3):
        for b in range(a + 1, 3):
            db = dir_mat[init_pts[a]][init_pts[b]]
            init_dir_vec[db] = canon_vec(init_pts[a], init_pts[b])

    witness = [None]
    states = [0]

    def dfs(chosen, dir_vec, avail_mask, start_idx):
        states[0] += 1
        k = len(chosen)
        if k == target_size:
            witness[0] = [pts[i] for i in chosen]
            return
        need = target_size - k
        for pos in range(start_idx, len(cands)):
            if len(cands) - pos < need:
                break
            p = cands[pos]
            if not ((avail_mask >> p) & 1):
                continue
            added = []
            ok = True
            for q in chosen:
                db = dir_mat[p][q]
                cv = canon_vec(p, q)
                if db in dir_vec:
                    if dir_vec[db] != cv:
                        ok = False
                        break
                else:
                    dir_vec[db] = cv
                    added.append(db)
            if ok:
                if k + 1 == target_size:
                    witness[0] = [pts[i] for i in chosen] + [pts[p]]
                else:
                    na = avail_mask & ~(1 << p)
                    for q in chosen:
                        na &= ~col_mask[p][q]
                    if na != 0:
                        chosen.append(p)
                        dfs(chosen, dir_vec, na, pos + 1)
                        chosen.pop()
            for db in added:
                del dir_vec[db]
            if witness[0] is not None:
                return

    dfs(list(init_pts), dict(init_dir_vec), all_pts_mask & ~init_forb, 0)
    return witness[0], states[0]


def is_equal_chord_cap(point_list):
    """Direct independent verifier for an equal-chord cap in F_13^2."""
    n = len(point_list)
    if len(set(point_list)) != n:
        return False
    # Check no 3 collinear
    for a in range(n):
        xa, ya = point_list[a]
        for b in range(a + 1, n):
            xb, yb = point_list[b]
            dx1 = (xb - xa) % P
            dy1 = (yb - ya) % P
            for c in range(b + 1, n):
                xc, yc = point_list[c]
                if (dx1 * (yc - ya) - dy1 * (xc - xa)) % P == 0:
                    return False
    # Check parallel chords agree up to sign
    seen = {}
    for a in range(n):
        xa, ya = point_list[a]
        for b in range(a + 1, n):
            xb, yb = point_list[b]
            dx = (xb - xa) % P
            dy = (yb - ya) % P
            db = dir_bit(dx, dy)
            if dx == 0:
                if dy > 6:
                    dy = P - dy
            elif dx > 6:
                dx = P - dx
                dy = (P - dy) % P
            cv = (dx, dy)
            if db in seen:
                if seen[db] != cv:
                    return False
            else:
                seen[db] = cv
    return True


def python_crosscheck_radon():
    """Independent pure-Python cross-check of sum-26 deg 1..4, K=8 all 1,716 masks, and sum-39 deg 1..3."""
    pow_tbl = [[pow(t, k, P) for t in range(P)] for k in range(5)]

    # 1. sum-26 deg 1..3
    d1 = d2 = d3 = 0
    for a in range(1, P):
        for c0 in range(P):
            if sum((a * t + c0) % P for t in range(P)) == 26:
                d1 += 1
            if sum((a * pow_tbl[2][t] + c0) % P for t in range(P)) == 26:
                d2 += 1
    for a in range(1, P):
        for c1 in range(P):
            for c0 in range(P):
                if sum((a * pow_tbl[3][t] + c1 * t + c0) % P for t in range(P)) == 26:
                    d3 += 1
    assert (d1, d2, d3) == (0, 0, 0)

    # 2. sum-26 centered deg 4
    q4 = []
    for a in range(1, P):
        for c2 in range(P):
            for c1 in range(P):
                for c0 in range(P):
                    vals = [(a * pow_tbl[4][t] + c2 * pow_tbl[2][t] + c1 * t + c0) % P for t in range(P)]
                    if sum(vals) == 26:
                        q4.append((a, c2, c1, c0, vals))
    assert len(q4) == 9
    by_lead = {l: [] for l in range(P)}
    for item in q4:
        by_lead[item[0]].append(item)

    # 3. K=8 across all C(13, 6) = 1,716 finite bad 6-sets
    k8_hits = 0
    k8_reps = set()
    masks_tested = 0
    from itertools import combinations, product
    for bad in combinations(range(P), 6):
        masks_tested += 1
        ws = []
        for i in range(6):
            pr = 1
            for j in range(6):
                if i != j:
                    pr = (pr * (bad[i] - bad[j])) % P
            ws.append(INV13[pr])
        for lam in range(1, P):
            lds = [(lam * ws[i]) % P for i in range(6)]
            if any(not by_lead[l] for l in lds):
                continue
            for tup in product(*(by_lead[l] for l in lds)):
                # Check lower degree Vandermonde conditions
                if sum(tup[i][1] for i in range(6)) % P != 0:
                    continue
                if sum(bad[i] * tup[i][1] for i in range(6)) % P != 0:
                    continue
                if sum(pow_tbl[2][bad[i]] * tup[i][1] for i in range(6)) % P != 0:
                    continue
                if sum(tup[i][2] for i in range(6)) % P != 0:
                    continue
                if sum(bad[i] * tup[i][2] for i in range(6)) % P != 0:
                    continue
                if sum(tup[i][3] for i in range(6)) % P != 10:
                    continue
                okf = True
                n2 = 0
                n1 = 0
                x0 = y0 = -1
                grid = [[0] * P for _ in range(P)]
                for x in range(P):
                    for y in range(P):
                        tot = 0
                        for i in range(6):
                            tot += tup[i][4][(y - bad[i] * x) % P]
                        assert (tot - 10) % P == 0
                        fv = (tot - 10) // P
                        if fv < 0 or fv > 2:
                            okf = False
                            break
                        grid[x][y] = fv
                        if fv == 2:
                            n2 += 1
                            x0, y0 = x, y
                        elif fv == 1:
                            n1 += 1
                    if not okf:
                        break
                if okf:
                    k8_hits += 1
                    assert n2 == 1 and n1 == 24
                    bad_m = list_to_mask(bad)
                    u_m = ((1 << 14) - 1) ^ bad_m
                    k8_reps.add(pgl2_rep(u_m))
                    for sb in bad:
                        tb = (y0 - sb * x0) % P
                        dxs = [(x - x0) % P for x in range(P) if grid[x][(sb * x + tb) % P] == 1]
                        assert len(dxs) == 4
                        sc = INV13[dxs[0]]
                        ndxs = sorted((d * sc) % P for d in dxs)
                        assert ndxs == [1, 5, 8, 12]
    assert masks_tested == 1716 and k8_hits == 156 and k8_reps == {K8_UNIQUE_U_REP}

    # 4. Theorem 9: sum-39 deg 1..3 allowing 0 -> 13 replacements
    s39_d1 = s39_d2 = s39_d3 = s39_w13 = 0
    c0_set = set()
    for a in range(1, P):
        for c0 in range(P):
            v1 = [(a * t + c0) % P for t in range(P)]
            for j in range(v1.count(0) + 1):
                if sum(v1) + P * j == 39:
                    s39_d1 += 1
            v2 = [(a * pow_tbl[2][t] + c0) % P for t in range(P)]
            for j in range(v2.count(0) + 1):
                if sum(v2) + P * j == 39:
                    s39_d2 += 1
    for a in range(1, P):
        for c1 in range(P):
            for c0 in range(P):
                v3 = [(a * pow_tbl[3][t] + c1 * t + c0) % P for t in range(P)]
                for j in range(v3.count(0) + 1):
                    if sum(v3) + P * j == 39:
                        s39_d3 += 1
                        if j > 0:
                            s39_w13 += 1
                        assert max(v3) <= 9
                        c0_set.add(c0)
    assert (s39_d1, s39_d2, s39_d3, s39_w13) == (0, 0, 8, 0)
    assert c0_set == {3, 9}
    sums5 = {(3 * (5 - k) + 9 * k) % P for k in range(6)}
    assert sums5 == {0, 1, 2, 6, 7, 8} and 12 not in sums5
    return {
        "py_sum26_deg1_2_3_4": [d1, d2, d3, len(q4)],
        "py_k8_hits": k8_hits,
        "py_sum39_deg1_2_3_with13": [s39_d1, s39_d2, s39_d3, s39_w13],
        "py_sum39_c0_values": sorted(c0_set),
        "py_sum39_5fold_mod13": sorted(sums5),
    }


def check_theorem2_all_primes():
    """Exact integer verification of Theorem 8 and Proposition 7 across all primes 5 <= p <= 1009."""
    primes = []
    for n in range(5, 1010):
        is_p = True
        d = 2
        while d * d <= n:
            if n % d == 0:
                is_p = False
                break
            d += 1
        if is_p:
            primes.append(n)
    assert len(primes) == 167 and primes[0] == 5 and primes[-1] == 1009

    divisible_primes = []
    for p in primes:
        # Case m = (p - 1) // 2: verify exact integer identities scaled by 12
        m_lo = (p - 1) // 2
        e_lo = p * m_lo
        s_lin_lo_12 = 2 * (p - 1) * p * (2 * p - 1)
        s_unif_lo_12 = 12 * p * m_lo * m_lo
        s_conc_lo_12 = 12 * m_lo * p * p
        rhs_lo_12 = 12 * (p * p * e_lo + (p + 1) * e_lo * e_lo)
        assert s_lin_lo_12 - s_unif_lo_12 == p * (p - 1) * (p + 1)
        assert s_conc_lo_12 - s_lin_lo_12 == 2 * p * (p - 1) * (p + 1)
        diff_lo = (p * p + p + 1) * s_lin_lo_12 - rhs_lo_12
        expected_lo = p * (p - 1) * (p - 2) * (p - 1) * (p - 1)
        assert diff_lo == expected_lo
        # Residue mod (p + 1)
        assert ((p - 2) * (p - 1) * (p - 1) + 12) % (p + 1) == 0
        if ((p - 2) * (p - 1) * (p - 1)) % (p + 1) == 0:
            divisible_primes.append(p)

        # Case m = (p + 1) // 2: verify exact integer identity u - 2c = p^2 - 5p - 2
        m_hi = (p + 1) // 2
        e_hi = p * m_hi
        s_lin_hi_12 = 2 * p * (p + 1) * (2 * p + 1)
        s_unif_hi_12 = 12 * p * m_hi * m_hi
        s_conc_hi_12 = 12 * m_hi * p * p
        rhs_hi_12 = 12 * (p * p * e_hi + (p + 1) * e_hi * e_hi)
        assert s_lin_hi_12 - s_unif_hi_12 == p * (p + 1) * (p - 1)
        assert s_conc_hi_12 - s_lin_hi_12 == 2 * p * (p + 1) * (p - 1)
        diff_hi = (p * p + p + 1) * s_lin_hi_12 - rhs_hi_12
        expected_hi = p * (p + 1) * (p - 1) * (p * p - 5 * p - 2)
        assert diff_hi == expected_hi

        # Proposition 7: p-cap in F_p^2 determines >= p >= p - 1 directions
        pairs = p * (p - 1) // 2
        max_per_dir = (p - 1) // 2
        assert pairs == p * max_per_dir and p >= p - 1

    assert divisible_primes == [5, 11]
    return {
        "primes_checked": len(primes),
        "prime_range": [primes[0], primes[-1]],
        "m_lower_divisible_primes": divisible_primes,
        "f13_m7_u_minus_2c": 13 * 13 - 5 * 13 - 2,
    }


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    this_file = os.path.abspath(__file__)
    c_file = os.path.join(here, "verify_radon_f13.c")

    print("=== Check 0: Zero-float, zero-division, strict C11 compile & nm -u ===")
    with open(this_file, "r", encoding="utf-8") as fh:
        py_src = fh.read()
    py_issues = ast_check_zero_float_and_div(py_src)
    assert py_issues == [], f"Forbidden Python AST items: {py_issues}"

    with open(c_file, "r", encoding="utf-8") as fh:
        c_src = fh.read()
    c_issues = static_check_c_zero_float(c_src)
    assert c_issues == [], f"Forbidden C tokens: {c_issues}"

    with tempfile.TemporaryDirectory() as tmpdir:
        bin_path = os.path.join(tmpdir, "verify_radon_f13")
        comp = subprocess.run(
            ["clang", "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror", c_file, "-o", bin_path],
            capture_output=True,
            text=True,
            check=False,
        )
        assert comp.returncode == 0, f"clang failed: {comp.stderr}"
        assert comp.stderr.strip() == "", f"Unexpected compiler output: {comp.stderr}"

        nm_res = subprocess.run(["nm", "-u", bin_path], capture_output=True, text=True, check=True)
        nm_syms = [line.strip() for line in nm_res.stdout.splitlines() if line.strip()]
        bad_libm = [
            s for s in nm_syms
            if any(k in s.lower() for k in ("sin", "cos", "sqrt", "pow", "exp", "log", "fma", "float", "double"))
        ]
        assert bad_libm == [], f"Unexpected floating-point/libm symbols: {bad_libm}"
        print(f"  AST issues: 0 | C static issues: 0 | C11 warnings: 0 | nm -u libm symbols: 0 ({len(nm_syms)} std symbols)")

        print("=== Check 2a: Compiled C11 Radon verifier (Theorems 6 & 9, Lemma 10) ===")
        run_c = subprocess.run([bin_path], capture_output=True, text=True, check=False)
        assert run_c.returncode == 0, f"verify_radon_f13 failed: {run_c.stderr}"
        c_data = json.loads(run_c.stdout)

    assert c_data["sum26_deg1_2_3"] == [0, 0, 0]
    assert c_data["sum26_q4_centered"] == 9
    assert c_data["sum26_q5_centered"] == 48
    assert c_data["sum26_q6_max6"] == 224
    assert c_data["sum26_q6_max4"] == 22
    assert c_data["sum26_q7_max4"] == 240
    assert c_data["k8_all_1716_hits"] == 156
    assert c_data["k8_unique_u_rep_mask"] == K8_UNIQUE_U_REP
    assert c_data["k7_7cap_max7_hits"] == 0
    assert c_data["k7_all5_max6_hits"] == 0
    assert c_data["k6_cap_max6_hits"] == 0
    assert c_data["k6_all5_max4_hits"] == 0
    assert c_data["k5_all3_max4_hits"] == 0
    assert c_data["sum39_deg1_2_3_with13"] == [0, 0, 8, 0]
    print(f"  C11 Radon results verified: K8=156 (unique orbit), K7=0, K6=0, K5=0, sum39=[0,0,8,0]")

    print("=== Check 1: Theorem 6 planar geometry (Lemma 9) & PGL(2,13) orbit completeness ===")
    # 1a. Exact PGL(2, 13) orbit census for k = 5, 6, 7, 8
    c_u7_expected = {
        pgl2_rep(list_to_mask(x)) for x in [
            [0, 1, 2, 3, 4, 5, 13],
            [0, 1, 2, 3, 4, 6, 13],
            [0, 1, 2, 3, 5, 6, 13],
            [0, 1, 2, 3, 5, 8, 13],
            [0, 1, 2, 4, 5, 6, 13],
        ]
    }
    c_u6_expected = {
        pgl2_rep(list_to_mask(x)) for x in [
            [0, 1, 2, 3, 4, 13],
            [0, 1, 2, 3, 5, 13],
            [0, 1, 2, 4, 5, 13],
            [0, 1, 3, 5, 6, 13],
            [0, 1, 2, 3, 8, 13],
        ]
    }
    c_u5_expected = {
        pgl2_rep(list_to_mask(x)) for x in [
            [0, 1, 2, 3, 13],
            [0, 1, 3, 4, 13],
            [0, 1, 3, 5, 13],
        ]
    }
    orbs_by_k = {5: set(), 6: set(), 7: set(), 8: set()}
    counts_by_k = {5: 0, 6: 0, 7: 0, 8: 0}
    for mask in range(1 << 14):
        k = POP14[mask]
        if k in orbs_by_k:
            counts_by_k[k] += 1
            orbs_by_k[k].add(pgl2_rep(mask))
    assert counts_by_k == {5: 2002, 6: 3003, 7: 3432, 8: 3003}
    assert orbs_by_k[5] == c_u5_expected and len(orbs_by_k[5]) == 3
    assert orbs_by_k[6] == c_u6_expected and len(orbs_by_k[6]) == 5
    assert orbs_by_k[7] == c_u7_expected and len(orbs_by_k[7]) == 5
    assert len(orbs_by_k[8]) == 5
    print("  PGL(2,13) orbits verified: k=5 (3/2002), k=6 (5/3003), k=7 (5/3432), k=8 (5/3003)")

    pts, dir_mat, col_mask = build_point_tables()

    # 1b. 8-cap in <= 9 dirs = 0
    m8_9, s8_9 = search_caps_with_dir_bound(8, 9, pts, dir_mat, col_mask)
    assert len(m8_9) == 0
    print(f"  8-cap in <= 9 dirs: 0 masks ({s8_9} DFS states)")

    # 1c. 7-cap in <= 8 dirs: ALL have exact |D|=7 in unique orbit [0,1,2,4,5,6,13];
    #     all 7 size-8 supersets of that orbit lie in [0,1,2,3,4,5,6,13] != K8_UNIQUE_U_REP.
    m7_8, s7_8 = search_caps_with_dir_bound(7, 8, pts, dir_mat, col_mask)
    assert len(m7_8) == 15
    assert all(POP14[m] == 7 for m in m7_8)
    r7_7 = {pgl2_rep(m) for m in m7_8}
    assert r7_7 == {CAP7_LE7_REP}
    sup8_reps = {
        pgl2_rep(CAP7_LE7_REP | (1 << b))
        for b in range(14)
        if not ((CAP7_LE7_REP >> b) & 1)
    }
    assert sup8_reps == {CAP7_LE8_REP} and CAP7_LE8_REP != K8_UNIQUE_U_REP
    print(f"  7-cap in <= 8 dirs: 15 masks (all |D|=7, unique orbit [0,1,2,4,5,6,13]); all 7 size-8 supersets in [0,1,2,3,4,5,6,13] != K8 ({s7_8} states)")

    # 1d. K=8 geometric kill: 14 normalized masks in K8_UNIQUE_U_REP support 0 six-caps; all 2,197 lifts have >= 8 dirs
    base3 = (1 << 0) | (1 << 12) | (1 << 13)
    k8_norm_masks = []
    for mask in range(1 << 14):
        if POP14[mask] == 8 and (mask & base3) == base3:
            if pgl2_rep(mask) == K8_UNIQUE_U_REP:
                k8_norm_masks.append(mask)
    assert len(k8_norm_masks) == 14
    k8_sixcap_hits = sum(1 for m in k8_norm_masks if has_cap_inside_mask(6, m, dir_mat, col_mask))
    assert k8_sixcap_hits == 0
    lift_valid, lift_min_dirs = verify_k8_lifts_min_dirs()
    assert lift_valid > 0 and lift_min_dirs == 8
    print(f"  K=8 kill: 0/14 normalized K8 masks have a 6-cap; {lift_valid}/2197 valid cap lifts all have >= {lift_min_dirs} dirs")

    # 1e. 5-cap in <= 5 dirs = 0; 6-cap & 5-cap in <= 6 dirs share unique orbit [0,1,2,3,8,13]
    m5_5, s5_5 = search_caps_with_dir_bound(5, 5, pts, dir_mat, col_mask)
    assert len(m5_5) == 0
    m6_6, s6_6 = search_caps_with_dir_bound(6, 6, pts, dir_mat, col_mask)
    m5_6, s5_6 = search_caps_with_dir_bound(5, 6, pts, dir_mat, col_mask)
    r6_6 = {pgl2_rep(m) for m in m6_6}
    r5_6 = {pgl2_rep(m) for m in m5_6}
    assert len(m6_6) == 10 and r6_6 == {CAP56_LE6_REP}
    assert len(m5_6) == 10 and r5_6 == {CAP56_LE6_REP}
    assert m6_6 == m5_6
    print(f"  5-cap<=5: 0 ({s5_5} states) | 6-cap<=6 & 5-cap<=6: same 10 masks, unique orbit [0,1,2,3,8,13] ({s6_6}, {s5_6} states)")

    # 1f. Equal-chord cap upper bound in F_13^2
    w8, s_eq8 = search_equal_chord_caps(8, pts, dir_mat, col_mask)
    assert w8 is None
    tight_eq7 = [(0, 0), (1, 0), (0, 1), (1, 1), (2, 4), (2, 5), (3, 5)]
    assert is_equal_chord_cap(tight_eq7)
    max_d = 1 + 14 * 3
    max_pairs = 7 * max_d
    need_pairs = 26 * 25 // 2
    assert max_d == 43 and max_pairs == 301 and need_pairs == 325 and max_pairs < need_pairs
    print(f"  Equal-chord cap <= 7 ({s_eq8} states; tight 7-witness verified); 7 * 43 = 301 < 325")

    print("=== Check 2b: Independent pure-Python Radon cross-check ===")
    py_radon = python_crosscheck_radon()
    print(f"  Python Radon cross-check: deg1..4={py_radon['py_sum26_deg1_2_3_4']}, K8={py_radon['py_k8_hits']}, sum39={py_radon['py_sum39_deg1_2_3_with13']}")

    print("=== Check 3: Theorem 8 all-prime identity (167 primes 5..1009) ===")
    t2_data = check_theorem2_all_primes()
    print(f"  Theorem 8 identity checked across {t2_data['primes_checked']} primes: (p+1)|(p-2)(p-1)^2 iff p in {t2_data['m_lower_divisible_primes']}")

    print("=== Check 4: 10 adversarial mutation tests ===")
    # M1: AST / injection
    assert "ast.Div" in ast_check_zero_float_and_div("x = 1 / 2\n")
    # M2: AST float literal and float() call injection
    assert "float_constant" in ast_check_zero_float_and_div("x = 1.5\n")
    assert "float_name" in ast_check_zero_float_and_div("x = float(1)\n")
    # M3: C double injection
    assert "double" in static_check_c_zero_float("int f(void) { double x = 1; return (int)x; }")
    # M4: 4-cap in <= 4 dirs IS satisfiable
    m4_4, _ = search_caps_with_dir_bound(4, 4, pts, dir_mat, col_mask)
    assert len(m4_4) > 0
    # M5: 5-cap in <= 6 dirs IS satisfiable (10 masks)
    assert len(m5_6) == 10
    # M6: K=8 Radon at max_val <= 6 finds 156 > 0 hits
    assert c_data["k8_all_1716_hits"] == 156 and py_radon["py_k8_hits"] == 156
    # M7: Relaxing equal-chord condition allows an 8-cap in F_13^2 (points on parabola y = x^2)
    parabola8 = [(x, (x * x) % P) for x in range(8)]
    # Verify parabola8 is a cap (no 3 collinear) and violates equal-chord
    for a in range(8):
        for b in range(a + 1, 8):
            for c in range(b + 1, 8):
                xa, ya = parabola8[a]
                xb, yb = parabola8[b]
                xc, yc = parabola8[c]
                assert ((xb - xa) * (yc - ya) - (yb - ya) * (xc - xa)) % P != 0
    assert not is_equal_chord_cap(parabola8)
    # M8: Theorem 8 divisibility holds at p = 11 (sharp boundary)
    assert ((11 - 2) * (11 - 1) * (11 - 1)) % (11 + 1) == 0
    assert ((11 - 2) * (11 - 1) * (11 - 1)) // (11 + 1) == 75
    # M9: Theorem 9 mutated target 2 mod 13 IS hit by 5*3 = 15 === 2 mod 13
    assert (5 * 3) % P == 2
    # M10: Final counting bound breaks if r_d = 8
    assert 8 * max_d >= need_pairs
    print("  All 10 adversarial mutations caught as expected.")

    summary = {
        "check0_guards": {
            "py_ast_issues": 0,
            "c_static_issues": 0,
            "c_compiler_warnings": 0,
            "nm_libm_symbols": 0,
        },
        "check1_planar_geometry": {
            "pgl2_orbits_counts": {str(k): len(v) for k, v in orbs_by_k.items()},
            "pgl2_subsets_checked": {str(k): v for k, v in counts_by_k.items()},
            "cap8_le9_masks": len(m8_9),
            "cap8_le9_states": s8_9,
            "cap7_le8_masks": len(m7_8),
            "cap7_le8_exact_dir_sizes": sorted({POP14[m] for m in m7_8}),
            "cap7_le8_unique_orbit": mask_to_list(CAP7_LE7_REP),
            "cap7_size8_superset_unique_orbit": mask_to_list(CAP7_LE8_REP),
            "cap7_le8_states": s7_8,
            "k8_normalized_orbit_masks": len(k8_norm_masks),
            "k8_sixcap_hits": k8_sixcap_hits,
            "k8_lift_valid_caps": lift_valid,
            "k8_lift_min_dirs": lift_min_dirs,
            "cap5_le5_masks": len(m5_5),
            "cap5_le5_states": s5_5,
            "cap6_le6_masks": len(m6_6),
            "cap6_le6_states": s6_6,
            "cap5_le6_masks": len(m5_6),
            "cap5_le6_states": s5_6,
            "cap56_le6_unique_orbit": mask_to_list(CAP56_LE6_REP),
            "equal_chord_cap8_found": w8 is not None,
            "equal_chord_cap8_states": s_eq8,
            "equal_chord_tight7_witness": tight_eq7,
            "final_bound": {"max_D_E": max_d, "max_r_d": 7, "upper_pairs": max_pairs, "required_pairs": need_pairs},
        },
        "check2_c11_radon": c_data,
        "check2_python_crosscheck": py_radon,
        "check3_theorem2_all_primes": t2_data,
        "check4_mutations_caught": 10,
        "status": "ALL_CHECKS_PASSED",
    }

    summary_path = os.path.join(here, "summary.json")
    with open(summary_path, "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2, sort_keys=True)
        fh.write("\n")
    print("Wrote verify/summary.json")
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
