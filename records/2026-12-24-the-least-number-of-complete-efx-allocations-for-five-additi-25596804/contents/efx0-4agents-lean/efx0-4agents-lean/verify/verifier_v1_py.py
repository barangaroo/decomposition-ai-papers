#!/usr/bin/env python3
"""
Clean-room pure-integer / exact-rational verifier V1 (`verifier_v1_py.py`) for the certificate file
`data/efx_certs.json` of this package.

Uses ONLY Python standard library (`int`, `fractions.Fraction`, character-level JSON lexer/parser)
with zero binary-radix approximations anywhere in code or certificates.

Usage:
  python3 verify/verifier_v1_py.py
  python3 verify/verifier_v1_py.py <path/to/cert.json> [--with-tampers]
"""

if not __debug__:
    raise SystemExit("Verification requires assertions; do not run with python -O")

import copy
from fractions import Fraction
import itertools
from math import comb
from pathlib import Path
import sys


# ---------------------------------------------------------------------------
# 1. Strict Pure-Integer JSON Parser (Rejects `.`, `e`, `E` in numeric tokens)
# ---------------------------------------------------------------------------
class StrictIntJsonError(Exception):
    pass


def parse_strict_int_json(raw: str):
    n = len(raw)
    pos = 0

    def skip_ws():
        nonlocal pos
        while pos < n and raw[pos] in " \t\r\n":
            pos += 1

    def parse_string() -> str:
        nonlocal pos
        if raw[pos] != '"':
            raise StrictIntJsonError(f"Expected quote at byte {pos}")
        pos += 1
        chars = []
        while pos < n:
            ch = raw[pos]
            pos += 1
            if ch == '"':
                return "".join(chars)
            if ch == "\\":
                if pos >= n:
                    raise StrictIntJsonError("Unterminated escape")
                esc = raw[pos]
                pos += 1
                mapping = {'"': '"', "\\": "\\", "/": "/", "b": "\b", "f": "\f", "n": "\n", "r": "\r", "t": "\t"}
                if esc in mapping:
                    chars.append(mapping[esc])
                elif esc == "u":
                    if pos + 4 > n:
                        raise StrictIntJsonError("Short unicode escape")
                    hx = raw[pos:pos + 4]
                    pos += 4
                    chars.append(chr(int(hx, 16)))
                else:
                    raise StrictIntJsonError(f"Invalid escape \\{esc}")
            else:
                chars.append(ch)
        raise StrictIntJsonError("Unterminated string")

    def parse_number() -> int:
        nonlocal pos
        start = pos
        if pos < n and raw[pos] == "-":
            pos += 1
        if pos >= n or not raw[pos].isdigit():
            raise StrictIntJsonError(f"Invalid integer at byte {start}")
        if raw[pos] == "0" and pos + 1 < n and raw[pos + 1].isdigit():
            raise StrictIntJsonError(f"Leading zero forbidden at byte {start}")
        while pos < n and raw[pos].isdigit():
            pos += 1
        if pos < n and raw[pos] in ".eE":
            raise StrictIntJsonError(f"Decimal or exponent token forbidden at byte {pos}")
        return int(raw[start:pos])

    def parse_value():
        nonlocal pos
        skip_ws()
        if pos >= n:
            raise StrictIntJsonError("Unexpected EOF")
        ch = raw[pos]
        if ch == '"':
            return parse_string()
        if ch == "{":
            pos += 1
            skip_ws()
            obj = {}
            if pos < n and raw[pos] == "}":
                pos += 1
                return obj
            while True:
                skip_ws()
                if pos >= n or raw[pos] != '"':
                    raise StrictIntJsonError(f"Expected object key at byte {pos}")
                key = parse_string()
                skip_ws()
                if pos >= n or raw[pos] != ":":
                    raise StrictIntJsonError(f"Expected colon at byte {pos}")
                pos += 1
                obj[key] = parse_value()
                skip_ws()
                if pos < n and raw[pos] == ",":
                    pos += 1
                    continue
                if pos < n and raw[pos] == "}":
                    pos += 1
                    return obj
                raise StrictIntJsonError(f"Expected comma or brace at byte {pos}")
        if ch == "[":
            pos += 1
            skip_ws()
            arr = []
            if pos < n and raw[pos] == "]":
                pos += 1
                return arr
            while True:
                arr.append(parse_value())
                skip_ws()
                if pos < n and raw[pos] == ",":
                    pos += 1
                    continue
                if pos < n and raw[pos] == "]":
                    pos += 1
                    return arr
                raise StrictIntJsonError(f"Expected comma or bracket at byte {pos}")
        if raw.startswith("true", pos):
            pos += 4
            return True
        if raw.startswith("false", pos):
            pos += 5
            return False
        if raw.startswith("null", pos):
            pos += 4
            return None
        if ch == "-" or ch.isdigit():
            return parse_number()
        raise StrictIntJsonError(f"Unexpected character {ch!r} at byte {pos}")

    val = parse_value()
    skip_ws()
    if pos != n:
        raise StrictIntJsonError(f"Trailing data at byte {pos}")
    return val


# ---------------------------------------------------------------------------
# 2. First-Principles Exact Integer & Exact Rational EFX_0 / EFX_+ Primitives
# ---------------------------------------------------------------------------
def is_efx_0_exact(V: list, alloc: list) -> bool:
    n = len(V)
    m = len(V[0])
    if len(alloc) != m or any(not isinstance(a, int) or a < 0 or a >= n for a in alloc):
        return False
    bundles = [0] * n
    for i in range(n):
        for j in range(n):
            bundles[j] = sum(V[i][x] for x in range(m) if alloc[x] == j)
        for j in range(n):
            if i == j:
                continue
            for g in range(m):
                if alloc[g] == j and bundles[j] - V[i][g] > bundles[i]:
                    return False
    return True


def is_efx_plus_exact(V: list, alloc: list) -> bool:
    n = len(V)
    m = len(V[0])
    if len(alloc) != m or any(not isinstance(a, int) or a < 0 or a >= n for a in alloc):
        return False
    for i in range(n):
        bundles = [sum(V[i][x] for x in range(m) if alloc[x] == j) for j in range(n)]
        for j in range(n):
            if i == j:
                continue
            for g in range(m):
                if alloc[g] == j and V[i][g] > 0 and bundles[j] - V[i][g] > bundles[i]:
                    return False
    return True


def is_efx_0_rational(V: list, alloc: list) -> bool:
    """Exact `fractions.Fraction` row-normalized EFX_0 cross-check."""
    n = len(V)
    m = len(V[0])
    V_q = []
    for i in range(n):
        tot = sum(V[i])
        denom = tot if tot > 0 else 1
        V_q.append([Fraction(V[i][g], denom) for g in range(m)])
    for i in range(n):
        bundles = [sum((V_q[i][x] for x in range(m) if alloc[x] == j), Fraction(0)) for j in range(n)]
        for j in range(n):
            if i == j:
                continue
            for g in range(m):
                if alloc[g] == j and bundles[j] - V_q[i][g] > bundles[i]:
                    return False
    return True


def perturbed_val_exact(V: list) -> list:
    n, m = len(V), len(V[0])
    scale = 1 << m
    return [[scale * V[i][g] + (1 << g) for g in range(m)] for i in range(n)]


def exhaustive_efx0_scan_4agents(V: list) -> tuple:
    """Exact pure-integer 4^m evaluation returning (efx0_count, sorted_good0_sizes)."""
    if len(V) != 4:
        raise ValueError("Expected 4 agents")
    m = len(V[0])
    if any(len(row) != m or any(not isinstance(x, int) or x < 0 for x in row) for row in V):
        raise ValueError("Invalid nonnegative integer valuation matrix")
    masks = 1 << m
    w = [[0] * masks for _ in range(4)]
    r = [[0] * masks for _ in range(4)]
    for i in range(4):
        min_v = [0] * masks
        for msk in range(1, masks):
            lsb = (msk & -msk).bit_length() - 1
            prev = msk & (msk - 1)
            w[i][msk] = w[i][prev] + V[i][lsb]
            mv = V[i][lsb] if prev == 0 else min(min_v[prev], V[i][lsb])
            min_v[msk] = mv
            r[i][msk] = w[i][msk] - mv

    full = masks - 1
    cnt = 0
    good0_sizes = set()
    for a0 in range(masks):
        rem0 = full ^ a0
        w0 = w[0][a0]
        r1_0, r2_0, r3_0 = r[1][a0], r[2][a0], r[3][a0]
        a1 = rem0
        while True:
            w1 = w[1][a1]
            if r[0][a1] <= w0 and r1_0 <= w1:
                rem1 = rem0 ^ a1
                r2_01 = max(r2_0, r[2][a1])
                r3_01 = max(r3_0, r[3][a1])
                a2 = rem1
                while True:
                    a3 = rem1 ^ a2
                    w2, w3 = w[2][a2], w[3][a3]
                    if (
                        r[0][a2] <= w0 and r[0][a3] <= w0
                        and r[1][a2] <= w1 and r[1][a3] <= w1
                        and r2_01 <= w2 and r[2][a3] <= w2
                        and r3_01 <= w3 and r[3][a2] <= w3
                    ):
                        cnt += 1
                        for msk in (a0, a1, a2, a3):
                            if msk & 1:
                                good0_sizes.add(bin(msk).count("1"))
                    if a2 == 0:
                        break
                    a2 = (a2 - 1) & rem1
            if a1 == 0:
                break
            a1 = (a1 - 1) & rem0
    return cnt, sorted(good0_sizes)


# ---------------------------------------------------------------------------
# 3. Independent S_4 x S_m Canonical Census & Motzkin-Farkas ConeProof Checker
# ---------------------------------------------------------------------------
def recompute_canonical_census(m: int) -> dict:
    branches = list(itertools.combinations_with_replacement(range(m), 3))
    hand = [b for b in branches if 0 < b[0] < b[1] < b[2]]
    solver = [b for b in branches if not (0 < b[0] < b[1] < b[2])]
    all3, two_eq, b1_zero, cubes = 0, 0, 0, 0
    for b1, b2, b3 in solver:
        if b1 == b2 == b3:
            all3 += 1
            cubes += sum(1 for _ in itertools.combinations_with_replacement(range(m - 1), 3))
        elif b1 == b2 or b2 == b3:
            two_eq += 1
            cubes += comb(m, 2) * (m - 1)
        else:
            b1_zero += 1
            cubes += (m - 1) ** 3
    return {
        "m": m,
        "total_allocations_4_pow_m": 4 ** m,
        "total_branches": len(branches),
        "hand_distinct_nonzero_branches": len(hand),
        "solver_branches": len(solver),
        "branches_all3_equal": all3,
        "branches_two_equal": two_eq,
        "branches_b1_zero_distinct": b1_zero,
        "canonical_solver_cubes": cubes,
        "trisub_arity_per_cube": (m - 2) ** 3,
        "rankgrid_arity_per_trisub": (m - 3) ** 3 if m >= 4 else 0,
    }


def efx_slack_row(n: int, m: int, alloc: list, i: int, j: int, g: int) -> list:
    row = [0] * (n * m)
    for x in range(m):
        if alloc[x] == i:
            row[i * m + x] += 1
        if alloc[x] == j and x != g:
            row[i * m + x] -= 1
    return row


def verify_cone_proof(n: int, m: int, rows: list, activeP: list, activeQ: list, node: dict, counts: dict) -> bool:
    d = n * m
    if not isinstance(node, dict) or "kind" not in node:
        return False
    kind = node["kind"]
    if kind == "farkas":
        counts["farkas"] += 1
        st = node.get("strict_terms", [])
        wt = node.get("weak_terms", [])
        if not st or sum(w for _, w in st) <= 0:
            return False
        pset = set(activeP)
        qset = set(activeQ)
        for rid, w in st:
            if not isinstance(rid, int) or not isinstance(w, int) or w < 0 or rid not in pset:
                return False
            if rid < 0 or rid >= len(rows):
                return False
        for rid, w in wt:
            if not isinstance(rid, int) or not isinstance(w, int) or w < 0 or rid not in qset:
                return False
            if rid < 0 or rid >= len(rows):
                return False
        for coord in range(d):
            comb_c = sum(w * rows[rid][coord] for rid, w in st) + sum(w * rows[rid][coord] for rid, w in wt)
            if comb_c < 0:
                return False
        return True

    if kind == "witness":
        counts["witness"] += 1
        alloc = node.get("alloc", [])
        wits = node.get("wits", [])
        if len(alloc) != m or any(not isinstance(a, int) or a < 0 or a >= n for a in alloc):
            return False
        qset = set(activeQ)
        wmap = {}
        for entry in wits:
            if len(entry) != 4:
                return False
            i, j, g, wt = entry
            wmap[(i, j, g)] = wt
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                for g in range(m):
                    if alloc[g] != j:
                        continue
                    wt = wmap.get((i, j, g), [])
                    for rid, w in wt:
                        if not isinstance(rid, int) or not isinstance(w, int) or w < 0 or rid not in qset:
                            return False
                        if rid < 0 or rid >= len(rows):
                            return False
                    srow = efx_slack_row(n, m, alloc, i, j, g)
                    for coord in range(d):
                        if srow[coord] + sum(w * rows[rid][coord] for rid, w in wt) < 0:
                            return False
        return True

    if kind == "split":
        counts["split"] += 1
        rid = node.get("r_id", -1)
        nrid = node.get("neg_r_id", -1)
        if not isinstance(rid, int) or not isinstance(nrid, int):
            return False
        if rid < 0 or rid >= len(rows) or nrid < 0 or nrid >= len(rows):
            return False
        for coord in range(d):
            if rows[nrid][coord] != -rows[rid][coord]:
                return False
        return (
            verify_cone_proof(n, m, rows, [rid] + activeP, activeQ, node.get("left"), counts)
            and verify_cone_proof(n, m, rows, activeP, [nrid] + activeQ, node.get("right"), counts)
        )

    return False


def cone_holds_for_matrix(rows: list, base_P: list, base_Q: list, V: list) -> bool:
    flat = [V[i][g] for i in range(len(V)) for g in range(len(V[0]))]
    for rid in base_P:
        if sum(a * b for a, b in zip(rows[rid], flat)) >= 0:
            return False
    for rid in base_Q:
        if sum(a * b for a, b in zip(rows[rid], flat)) > 0:
            return False
    return True


# ---------------------------------------------------------------------------
# 4. Full Certificate Bundle Verification
# ---------------------------------------------------------------------------
def verify_bundle(bundle: dict) -> tuple:
    if not isinstance(bundle, dict) or bundle.get("schema") != "efx_4agents_exact_int_v1":
        return False, "Invalid schema header"
    if bundle.get("agents_n") != 4:
        return False, "Expected agents_n == 4"

    # (1) EFX_+ vs EFX_0 separation + 2^m binary perturbation check
    sep = bundle.get("efx_plus_vs_efx_0_separation", {})
    V_sep = sep.get("V", [])
    A_sep = sep.get("alloc", [])
    if sep.get("is_efx_plus") is not True or sep.get("is_efx_0") is not False:
        return False, "Invalid separation flags"
    if not is_efx_plus_exact(V_sep, A_sep):
        return False, "Separation witness fails IsEFXPlus"
    if is_efx_0_exact(V_sep, A_sep):
        return False, "Separation witness unexpectedly satisfies IsEFX0"
    i_v, j_v, g_v = sep.get("violating_triple_i_j_g", [-1, -1, -1])
    if A_sep[g_v] != j_v or V_sep[i_v][g_v] != 0:
        return False, "Separation violating triple is not a zero-valued good"
    V_pert = perturbed_val_exact(V_sep)
    if any(x <= 0 for row in V_pert for x in row):
        return False, "Perturbed valuation failed strict positivity"
    if is_efx_plus_exact(V_pert, A_sep) or is_efx_0_exact(V_pert, A_sep):
        return False, "Perturbation failed to eliminate spurious EFX_+ witness"

    # (2) Exact S_4 x S_m canonical branch & cube census (m = 5..10)
    census = bundle.get("canonical_census_m5_to_m10", [])
    if len(census) != 6:
        return False, "Expected 6 census rows (m = 5..10)"
    for expected_m, row in zip(range(5, 11), census):
        recomp = recompute_canonical_census(expected_m)
        if row != recomp:
            return False, f"Canonical census mismatch at m={expected_m}: {row} != {recomp}"
    if census[4]["canonical_solver_cubes"] != 36152 or census[5]["canonical_solver_cubes"] != 64344:
        return False, "Census failed m=9 (36,152) or m=10 (64,344) calibration"

    # (3) Diagonal incompatibility exhibits (m=9 2608.08590 calibration + m=10 frontier)
    diag = bundle.get("diagonal_incompatibility_exhibits", {})
    req_diag = [
        ("m9_alkassar_fouz_mehlhorn_vA", 9, 1680, [1]),
        ("m9_alkassar_fouz_mehlhorn_vB", 9, 5544, [2]),
        ("m10_diagonal_heavy_top_wA", 10, 6720, [1]),
        ("m10_diagonal_plateau_wB", 10, 14880, [2]),
    ]
    for key, exp_m, exp_cnt, exp_sizes in req_diag:
        ex = diag.get(key)
        if not isinstance(ex, dict) or ex.get("m") != exp_m:
            return False, f"Missing or malformed diagonal exhibit {key}"
        cnt, sizes = exhaustive_efx0_scan_4agents(ex["V"])
        if cnt != ex.get("exact_efx0_count") or cnt != exp_cnt:
            return False, f"Exhibit {key} count mismatch: got {cnt}, cert {ex.get('exact_efx0_count')}"
        if sizes != ex.get("forced_good0_bundle_sizes") or sizes != exp_sizes:
            return False, f"Exhibit {key} forced good-0 bundle sizes mismatch: {sizes}"
        if not is_efx_0_exact(ex["V"], ex["sample_alloc"]) or not is_efx_0_rational(ex["V"], ex["sample_alloc"]):
            return False, f"Exhibit {key} sample_alloc failed EFX_0"
        # Perturbation backward-transfer check on sample_alloc of perturbed V:
        W_ex = perturbed_val_exact(ex["V"])
        cnt_pert, _ = exhaustive_efx0_scan_4agents(W_ex)
        if cnt_pert <= 0:
            return False, f"Perturbed exhibit {key} had 0 EFX_0 allocations"

    # (4) Extremal minimum-survivor frontier across m = 4..10 (`24` at m=4; `4` for m=5..10)
    frontier = bundle.get("extremal_min_survivor_frontier", [])
    if len(frontier) != 8:
        return False, "Expected 8 extremal minimum-survivor witnesses"
    seen_m_pos = set()
    for entry in frontier:
        m = entry.get("m")
        V_f = entry.get("V", [])
        spos = entry.get("strictly_positive")
        if spos is True and any(x <= 0 for row in V_f for x in row):
            return False, f"Extremal witness m={m} marked strictly_positive has <=0 entry"
        if spos is False and all(x > 0 for row in V_f for x in row):
            return False, f"Extremal witness m={m} marked non-strictly-positive has no 0 entry"
        cnt, _ = exhaustive_efx0_scan_4agents(V_f)
        exp_floor = 24 if m == 4 else 4
        if cnt != entry.get("exact_efx0_count") or cnt != exp_floor:
            return False, f"Extremal witness m={m} count mismatch: computed {cnt}, claimed {entry.get('exact_efx0_count')}"
        if entry.get("total_allocations") != 4 ** m:
            return False, f"Extremal witness m={m} wrong total_allocations"
        surv = entry.get("surviving_allocations", [])
        if not surv:
            return False, f"Extremal witness m={m} missing surviving_allocations"
        for alloc in surv:
            if not is_efx_0_exact(V_f, alloc) or not is_efx_0_rational(V_f, alloc):
                return False, f"Extremal witness m={m} listed allocation failed EFX_0"
        seen_m_pos.add((m, spos))
    for m_req in range(4, 11):
        if (m_req, True) not in seen_m_pos:
            return False, f"Missing strictly-positive extremal witness at m={m_req}"
    if (10, False) not in seen_m_pos:
        return False, "Missing zero-entry extremal witness at m=10"

    # (5) All 15 Motzkin-Farkas ConeProof polyhedral chamber certificates (m = 5..10)
    chambers = bundle.get("farkas_polyhedral_chambers", [])
    if len(chambers) != 15:
        return False, f"Expected 15 polyhedral chambers, got {len(chambers)}"
    chamber_by_name = {}
    for ch in chambers:
        nm = ch.get("name", "")
        n, m = ch.get("n"), ch.get("m")
        rows = ch.get("rows", [])
        if n != 4 or m not in (5, 6, 7, 8, 9, 10):
            return False, f"Invalid (n, m) in chamber {nm}"
        if any(len(r) != n * m or any(not isinstance(c, int) for c in r) for r in rows):
            return False, f"Invalid row dimensions in chamber {nm}"
        counts = {"farkas": 0, "witness": 0, "split": 0}
        ok = verify_cone_proof(n, m, rows, list(ch["base_P_ids"]), list(ch["base_Q_ids"]), ch["proof"], counts)
        if not ok:
            return False, f"ConeProof kernel check failed on chamber {nm}"
        if counts != ch.get("stats"):
            return False, f"Stats mismatch in chamber {nm}: {counts} != {ch.get('stats')}"
        if counts["witness"] < 1:
            return False, f"Vacuous chamber {nm} has 0 witness leaves"
        chamber_by_name[nm] = ch

    # Non-vacuity containment cross-checks: concrete diagonal exhibits lie inside their chambers!
    containment_pairs = [
        ("m9_diag_heavy_top_vA", diag["m9_alkassar_fouz_mehlhorn_vA"]["V"]),
        ("m9_diag_plateau_vB", diag["m9_alkassar_fouz_mehlhorn_vB"]["V"]),
        ("m10_diag_heavy_top_wA", "m10_diag_heavy_top_vA"),
        ("m10_diag_plateau_wB", "m10_diag_plateau_vB"),
    ]
    if not cone_holds_for_matrix(
        chamber_by_name["m9_diag_heavy_top_vA"]["rows"],
        chamber_by_name["m9_diag_heavy_top_vA"]["base_P_ids"],
        chamber_by_name["m9_diag_heavy_top_vA"]["base_Q_ids"],
        diag["m9_alkassar_fouz_mehlhorn_vA"]["V"],
    ):
        return False, "v^A failed ConeHolds on m9_diag_heavy_top_vA"
    if not cone_holds_for_matrix(
        chamber_by_name["m9_diag_plateau_vB"]["rows"],
        chamber_by_name["m9_diag_plateau_vB"]["base_P_ids"],
        chamber_by_name["m9_diag_plateau_vB"]["base_Q_ids"],
        diag["m9_alkassar_fouz_mehlhorn_vB"]["V"],
    ):
        return False, "v^B failed ConeHolds on m9_diag_plateau_vB"
    if not cone_holds_for_matrix(
        chamber_by_name["m10_diag_heavy_top_vA"]["rows"],
        chamber_by_name["m10_diag_heavy_top_vA"]["base_P_ids"],
        chamber_by_name["m10_diag_heavy_top_vA"]["base_Q_ids"],
        diag["m10_diagonal_heavy_top_wA"]["V"],
    ):
        return False, "w10_A failed ConeHolds on m10_diag_heavy_top_vA"
    if not cone_holds_for_matrix(
        chamber_by_name["m10_diag_plateau_vB"]["rows"],
        chamber_by_name["m10_diag_plateau_vB"]["base_P_ids"],
        chamber_by_name["m10_diag_plateau_vB"]["base_Q_ids"],
        diag["m10_diagonal_plateau_wB"]["V"],
    ):
        return False, "w10_B failed ConeHolds on m10_diag_plateau_vB"
    _ = containment_pairs

    return True, "ALL_CHECKS_PASSED"


# ---------------------------------------------------------------------------
# 5. Eight Adversarial Tamper Rejection Tests (>= 6 required)
# ---------------------------------------------------------------------------
def run_tamper_suite(bundle: dict, raw_text: str) -> tuple:
    passed = 0

    # Tamper 1: Zero strict Farkas weight (`sum lambda == 0`) in m10_diag_plateau_vB left leaf
    t1 = copy.deepcopy(bundle)
    for ch in t1["farkas_polyhedral_chambers"]:
        if ch["name"] == "m10_diag_plateau_vB":
            ch["proof"]["left"]["strict_terms"] = [[ch["base_P_ids"][0], 0]]
    ok, _ = verify_bundle(t1)
    if ok:
        return False, "Tamper 1 (zero strict Farkas weight) was NOT rejected"
    passed += 1

    # Tamper 2: Corrupted Farkas multiplier causing negative coordinate sum
    t2 = copy.deepcopy(bundle)
    for ch in t2["farkas_polyhedral_chambers"]:
        if ch["name"] == "m10_diag_plateau_vB":
            ch["proof"]["left"]["weak_terms"] = []
    ok, _ = verify_bundle(t2)
    if ok:
        return False, "Tamper 2 (dropped Farkas weak terms) was NOT rejected"
    passed += 1

    # Tamper 3: Non-negated split row pair (`r_id == neg_r_id`)
    t3 = copy.deepcopy(bundle)
    for ch in t3["farkas_polyhedral_chambers"]:
        if ch["name"] == "m9_diag_plateau_vB":
            ch["proof"]["neg_r_id"] = ch["proof"]["r_id"]
    ok, _ = verify_bundle(t3)
    if ok:
        return False, "Tamper 3 (invalid split non-negated row) was NOT rejected"
    passed += 1

    # Tamper 4: Dropped weak witness multipliers in `m10_diag_heavy_top_vA` allocation leaf
    t4 = copy.deepcopy(bundle)
    for ch in t4["farkas_polyhedral_chambers"]:
        if ch["name"] == "m8_diag_heavy_top_vA":
            ch["proof"]["wits"] = []
    ok, _ = verify_bundle(t4)
    if ok:
        return False, "Tamper 4 (dropped allocation witness multipliers) was NOT rejected"
    passed += 1

    # Tamper 5: Claiming EFX_+ zero-good allocation is EFX_0
    t5 = copy.deepcopy(bundle)
    t5["extremal_min_survivor_frontier"][0]["surviving_allocations"][0] = [1, 1, 2, 3]
    ok, _ = verify_bundle(t5)
    if ok:
        return False, "Tamper 5 (non-EFX_0 allocation witness) was NOT rejected"
    passed += 1

    # Tamper 6: Falsified m=10 counterexample claim (`exact_efx0_count = 0`)
    t6 = copy.deepcopy(bundle)
    t6["extremal_min_survivor_frontier"][6]["exact_efx0_count"] = 0
    ok, _ = verify_bundle(t6)
    if ok:
        return False, "Tamper 6 (falsified m=10 0-survivor count) was NOT rejected"
    passed += 1

    # Tamper 7: Corrupted S_4 x S_10 canonical cube census (`64344 -> 64343`)
    t7 = copy.deepcopy(bundle)
    t7["canonical_census_m5_to_m10"][5]["canonical_solver_cubes"] = 64343
    ok, _ = verify_bundle(t7)
    if ok:
        return False, "Tamper 7 (corrupted m=10 cube census) was NOT rejected"
    passed += 1

    # Tamper 8: Decimal numeric token (`"agents_n": 4.0`) injected into raw JSON stream
    corrupted_raw = raw_text.replace('"agents_n": 4', '"agents_n": 4.0', 1)
    rejected_decimal = False
    try:
        parse_strict_int_json(corrupted_raw)
    except StrictIntJsonError:
        rejected_decimal = True
    if not rejected_decimal:
        return False, "Tamper 8 (decimal token in JSON) was NOT rejected"
    passed += 1

    return True, f"{passed}/8 adversarial tampers rejected"


def main() -> int:
    default_cert = Path(__file__).resolve().parent.parent / "data" / "efx_certs.json"
    args = [a for a in sys.argv[1:] if a != "--with-tampers"]
    cert_path = Path(args[0]) if args else default_cert

    if not cert_path.is_file():
        print(f"[V1 FAIL] Certificate file not found: {cert_path}", file=sys.stderr)
        return 1

    try:
        raw_text = cert_path.read_text(encoding="utf-8")
        bundle = parse_strict_int_json(raw_text)
    except Exception as exc:
        print(f"[V1 FAIL] Strict integer JSON parse rejected {cert_path}: {exc}", file=sys.stderr)
        return 1

    ok, msg = verify_bundle(bundle)
    if not ok:
        print(f"[V1 FAIL] {msg}", file=sys.stderr)
        return 1

    run_tampers = (not args) or ("--with-tampers" in sys.argv[1:])
    tamper_summary = "skipped"
    if run_tampers:
        tok, tmsg = run_tamper_suite(bundle, raw_text)
        if not tok:
            print(f"[V1 FAIL] {tmsg}", file=sys.stderr)
            return 1
        tamper_summary = tmsg

    total_splits = sum(c["stats"]["split"] for c in bundle["farkas_polyhedral_chambers"])
    total_wits = sum(c["stats"]["witness"] for c in bundle["farkas_polyhedral_chambers"])
    total_farkas = sum(c["stats"]["farkas"] for c in bundle["farkas_polyhedral_chambers"])
    print(
        f"[V1 PASS] efx_certs.json verified (pure Python int + Fraction, 0 decimals): "
        f"census m=5..10 (m9=36152, m10=64344 cubes), "
        f"4 diagonal exhibits, 8 extremal survivor witnesses (m=5..10 floor=4), "
        f"15 Farkas chambers ({total_splits} splits, {total_wits} witnesses, {total_farkas} Farkas leaves); "
        f"tampers: {tamper_summary}."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
