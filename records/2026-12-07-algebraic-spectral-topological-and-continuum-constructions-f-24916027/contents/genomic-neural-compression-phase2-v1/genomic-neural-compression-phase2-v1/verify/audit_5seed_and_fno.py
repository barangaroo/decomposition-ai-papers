#!/usr/bin/env python3
"""
Clean-room Audit of #41 Supplement:
  1. harness/decoder_fno.py (Gate G0-G3 + bit_accounting + independent tamper AST + live RNG-invariance check).
  2. harness/baseline_pareto_full.json immutability + exact match of all 78 carried-over seed 0..2 records.
  3. harness/baseline_5seed_and_fno.json (180/180 records, 36/36 5-seed ddof=1 & 95% Student-t CI recomputation).
  4. harness/baseline_pareto_summary.md (decoder_lzma->decoder_code rename + 36/36 rows of Tables S1 & S2 cell-by-cell).
"""
from __future__ import annotations

import json
import math
import pathlib
import re
import sys
from collections import defaultdict

import numpy as np
from scipy import stats

CAMPAIGN = pathlib.Path(__file__).resolve().parents[1]
HARNESS_DIR = CAMPAIGN / "harness"
VERIFY_DIR = CAMPAIGN / "verify"
sys.path.insert(0, str(CAMPAIGN))
sys.path.insert(0, str(VERIFY_DIR))

from harness import bit_accounting as ba  # noqa: E402
import test_bit_accounting_tamper as tamper  # noqa: E402

T_CRIT_DF4 = float(stats.t.ppf(0.975, df=4))  # 2.7764451051977987


def audit_decoder_fno() -> dict:
    p = HARNESS_DIR / "decoder_fno.py"
    src = p.read_text()
    raw_bytes = len(src.encode("utf-8"))
    ba_res = ba.audit_decoder_source(src)
    tamper_res = tamper.audit_decoder_ast(src)

    # Verify live RNG invariance: encode a tiny FNO via compact stream and decode under two different torch seeds
    import torch
    ns = {}
    exec(compile(src, str(p), "exec"), ns)
    torch.manual_seed(111)
    m_ref = ns["_FNO1DNet"](1, 1, 4, 4, 2)
    keys = sorted(m_ref.state_dict().keys())
    tensors = [m_ref.state_dict()[k].detach().cpu() for k in keys]
    q_recs = [ba.quantize_uniform_symmetric(t, bit_width=4, per_channel_axis=None) for t in tensors]
    blob = ba.pack_tensor_stream(q_recs, omit_shapes=True)
    genome = ba.encode_genome_payload([1, 1, 4, 4, 2], {"": blob}, compact=True)
    torch.manual_seed(0)
    m1 = ns["reconstruct"](genome, device="cpu")
    torch.manual_seed(99999)
    m2 = ns["reconstruct"](genome, device="cpu")
    x = torch.randn(2, 1, 64)
    with torch.no_grad():
        max_rng_diff = float((m1(x) - m2(x)).abs().max().item())
        # Also verify multi-resolution zero-shot forward works at N=32, 64, 128
        shapes_ok = all(m1(torch.randn(2, 1, N)).shape == (2, 1, N) for N in (32, 64, 128))

    assert ba_res["passed"], f"bit_accounting audit failed on decoder_fno.py: {ba_res['violations']}"
    assert tamper_res.passed, f"independent tamper AST audit failed on decoder_fno.py: {tamper_res}"
    assert max_rng_diff == 0.0, f"decoder_fno.py reconstruct depends on global torch RNG! diff={max_rng_diff}"
    assert shapes_ok

    return {
        "raw_bytes_disk": raw_bytes,
        "raw_bytes_canonical": ba_res["decoder_raw_bits"] // 8,
        "ba_passed": ba_res["passed"],
        "ba_decoder_code_bits": ba_res["decoder_code_bits"],
        "ba_total_str_chars": ba_res["total_str_literal_chars"],
        "ba_total_numeric_literals": ba_res["total_numeric_literals"],
        "ba_violations": ba_res["violations"],
        "tamper_ast_passed": tamper_res.passed,
        "tamper_ast_violations": list(getattr(tamper_res, "violations", [])),
        "reconstruct_rng_invariance_max_diff": max_rng_diff,
        "multires_forward_32_64_128_ok": shapes_ok,
    }


def audit_json_and_immutability() -> tuple[dict, dict]:
    base_data = json.loads((HARNESS_DIR / "baseline_pareto_full.json").read_text())
    supp_data = json.loads((HARNESS_DIR / "baseline_5seed_and_fno.json").read_text())

    assert len(base_data["full_records"]) == 361
    assert len(base_data["aggregated"]) == 121
    base_by_key = {
        (r["task"], r["family"], r["method"], r["seed"]): r
        for r in base_data["full_records"]
    }
    assert len(base_by_key) == 361

    all_recs = supp_data["all_5seed_records"]
    new_recs = supp_data["new_records"]
    fno_aggs = supp_data["fno1d_aggregated"]
    env_aggs = supp_data["envelope_5seed_aggregated"]

    assert len(all_recs) == 180, f"Expected 180 all_5seed_records, got {len(all_recs)}"
    assert len(new_recs) == 102, f"Expected 102 new_records, got {len(new_recs)}"
    assert len(fno_aggs) == 10
    assert len(env_aggs) == 26

    seen = set()
    by_group = defaultdict(list)
    carried_checked = 0
    carried_mismatches = []
    schema_errors = []
    max_fwd_err = 0.0
    n_failed = 0
    n_nondet = 0
    n_coded_gt_raw = 0
    n_prng_mismatch = 0
    n_param_mismatch = 0
    n_nan_inf = 0

    new_keys = {(r["task"], r["family"], r["method"], r["seed"]) for r in new_recs}
    assert len(new_keys) == 102

    for rec in all_recs:
        key = (rec["task"], rec["family"], rec["method"], rec["seed"])
        if key in seen:
            schema_errors.append(f"Duplicate key: {key}")
        seen.add(key)
        by_group[(rec["task"], rec["family"], rec["method"])].append(rec)

        # If carried over (not in new_keys), must match base_by_key bit-for-bit on metrics & accounting!
        if key not in new_keys:
            carried_checked += 1
            if key not in base_by_key:
                carried_mismatches.append(f"Carried key {key} missing from baseline_pareto_full.json")
            else:
                b = base_by_key[key]
                if b["metrics"] != rec["metrics"]:
                    carried_mismatches.append(f"Carried metrics mismatch for {key}")
                for f in ("genome_raw_bits", "genome_coded_bits", "decoder_code_bits", "total_executable_bits", "passed", "cross_process_deterministic", "max_forward_abs_err"):
                    if b["accounting"].get(f) != rec["accounting"].get(f):
                        carried_mismatches.append(f"Carried accounting.{f} mismatch for {key}")

        acc = rec["accounting"]
        if not acc.get("passed", False):
            n_failed += 1
        if not acc.get("cross_process_deterministic", False):
            n_nondet += 1
        fe = float(acc.get("max_forward_abs_err", float("nan")))
        if math.isnan(fe) or math.isinf(fe):
            n_nan_inf += 1
        else:
            max_fwd_err = max(max_fwd_err, fe)
        if acc["genome_coded_bits"] > acc["genome_raw_bits"]:
            n_coded_gt_raw += 1
        if bool(acc.get("uses_prng_basis", False)) != (rec["family"] == "B5"):
            n_prng_mismatch += 1
        if acc.get("reconstructed_param_count") != acc.get("reference_param_count"):
            n_param_mismatch += 1
        for mk, mv in rec["metrics"].items():
            if not isinstance(mv, (int, float)) or math.isnan(mv) or math.isinf(mv):
                n_nan_inf += 1

    assert carried_checked == 78, f"Expected 78 carried records, got {carried_checked}"

    # Recompute all 36 aggregates (ddof=1 + 95% Student-t CI)
    agg_mismatches = []
    agg_map = {}
    for a in fno_aggs + env_aggs:
        gk = (a["task"], a["family"], a["method"])
        agg_map[gk] = a
        recs = by_group.get(gk, [])
        if len(recs) != 5 or sorted(r["seed"] for r in recs) != [0, 1, 2, 3, 4]:
            agg_mismatches.append(f"{gk}: bad seeds {[r['seed'] for r in recs]}")
            continue
        for bf in ("genome_raw_bits", "genome_coded_bits", "decoder_code_bits", "total_executable_bits"):
            vals = np.array([float(r["accounting"][bf]) for r in recs], dtype=np.float64)
            mean_v = float(np.mean(vals))
            std1 = float(np.std(vals, ddof=1))
            ci95 = T_CRIT_DF4 * std1 / math.sqrt(5.0)
            bd = a["bits"][bf]
            if abs(mean_v - bd["mean"]) > 1e-3:
                agg_mismatches.append(f"{gk} bits.{bf}.mean: {mean_v} vs {bd['mean']}")
            if "std" in bd and abs(std1 - bd["std"]) > 1e-3:
                agg_mismatches.append(f"{gk} bits.{bf}.std(ddof=1): {std1} vs {bd['std']}")
            if "ci95_halfwidth" in bd and abs(ci95 - bd["ci95_halfwidth"]) > 1e-3:
                agg_mismatches.append(f"{gk} bits.{bf}.ci95: {ci95} vs {bd['ci95_halfwidth']}")

        for mk, md in a["metrics"].items():
            vals = np.array([float(r["metrics"][mk]) for r in recs], dtype=np.float64)
            mean_v = float(np.mean(vals))
            std1 = float(np.std(vals, ddof=1))
            ci95 = T_CRIT_DF4 * std1 / math.sqrt(5.0)
            if abs(mean_v - md["mean"]) > 1e-4:
                agg_mismatches.append(f"{gk} metrics.{mk}.mean: {mean_v} vs {md['mean']}")
            std_key = "std_ddof1" if "std_ddof1" in md else "std"
            if abs(std1 - md[std_key]) > 1e-4:
                agg_mismatches.append(f"{gk} metrics.{mk}.{std_key}: {std1} vs {md[std_key]}")
            ci_key = "ci95_half" if "ci95_half" in md else ("ci95_halfwidth" if "ci95_halfwidth" in md else None)
            assert ci_key is not None, f"Missing CI key in {gk} {mk}: {list(md.keys())}"
            if abs(ci95 - md[ci_key]) > 1e-4:
                agg_mismatches.append(f"{gk} metrics.{mk}.{ci_key}: {ci95} vs {md[ci_key]}")

    assert len(agg_map) == 36
    assert set(agg_map.keys()) == set(by_group.keys())

    rep = {
        "n_total_records": len(all_recs),
        "n_new_records": len(new_recs),
        "n_carried_checked": carried_checked,
        "n_carried_mismatches": len(carried_mismatches),
        "carried_mismatches": carried_mismatches[:10],
        "n_fno_configs": len(fno_aggs),
        "n_envelope_points": len(env_aggs),
        "n_failed": n_failed,
        "n_nondet": n_nondet,
        "max_forward_abs_err": max_fwd_err,
        "n_schema_errors": len(schema_errors),
        "n_coded_gt_raw": n_coded_gt_raw,
        "n_prng_mismatch": n_prng_mismatch,
        "n_param_mismatch": n_param_mismatch,
        "n_nan_inf": n_nan_inf,
        "n_agg_mismatches": len(agg_mismatches),
        "agg_mismatches": agg_mismatches[:20],
        "sample_metric_dict_keys": list(fno_aggs[0]["metrics"]["id_rel_l2"].keys()),
    }
    return rep, agg_map


def parse_int(s: str) -> int:
    return int(s.strip().replace("*", "").replace(",", ""))


def parse_pm(s: str) -> tuple[float, float]:
    s = s.strip().replace("*", "").replace("%", "")
    a, b = s.split("±")
    return float(a.strip()), float(b.strip())


def parse_pm_ci(s: str) -> tuple[float, float, float]:
    # e.g. "-1439.3 ± 52.9 (±65.7)" or "79.47 ± 0.67% (±0.84)" or "r32: 0.2878 ± 0.0219 (±0.0272)"
    s = re.sub(r"^[A-Za-z0-9_]+:\s*", "", s.strip())
    m = re.match(r"^([+-]?[0-9.]+)\s*±\s*([0-9.]+)%?\s*\(±([0-9.]+)\)$", s)
    assert m, f"Could not parse mean±s (±ci) from: {s!r}"
    return float(m.group(1)), float(m.group(2)), float(m.group(3))


def audit_tables_s1_s2(agg_map: dict) -> dict:
    text = (HARNESS_DIR / "baseline_pareto_summary.md").read_text()
    decoder_lzma_remaining = text.count("decoder_lzma")

    lines = text.splitlines()
    mode = None
    s1_rows = 0
    s2_rows = 0
    seen = set()
    mismatches = []

    for lineno, line in enumerate(lines, 1):
        if line.startswith("### S1."):
            mode = "S1"
            continue
        if line.startswith("### S2."):
            mode = "S2"
            continue
        if line.startswith("## ") or line.startswith("### "):
            mode = None
            continue
        if mode is None or not line.startswith("|") or line.startswith("|---") or line.startswith("| Method ") or line.startswith("| Task "):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if mode == "S1":
            method = cells[0].strip("`")
            gk = ("pde_burgers_1d", "B2_FNO", method)
            assert gk in agg_map, f"L{lineno}: {gk} not in agg_map!"
            seen.add(gk)
            s1_rows += 1
            a = agg_map[gk]
            params = parse_int(cells[1])
            g_raw = parse_int(cells[2])
            g_cod = parse_int(cells[3])
            dec_b = parse_int(cells[4])
            tot_b = parse_int(cells[5])
            if params != a["reference_param_count"]:
                mismatches.append(f"S1 L{lineno} {method} params: {params} vs {a['reference_param_count']}")
            for lbl, mv, jk in [("raw", g_raw, "genome_raw_bits"), ("cod", g_cod, "genome_coded_bits"), ("dec", dec_b, "decoder_code_bits"), ("tot", tot_b, "total_executable_bits")]:
                if abs(mv - round(a["bits"][jk]["mean"])) > 1:
                    mismatches.append(f"S1 L{lineno} {method} {lbl}: {mv} vs {a['bits'][jk]['mean']}")
            r32_m, r32_s = parse_pm(cells[6])
            r64_m, r64_s = parse_pm(cells[7])
            r128_m, r128_s = parse_pm(cells[8])
            ci128 = float(cells[9].replace("±", "").strip())
            hf_m = float(cells[10])
            m = a["metrics"]
            sk = "std_ddof1"
            ck = "ci95_half"
            for cname, mv, jv, tol in [
                ("r32", r32_m, m["id_rel_l2"]["mean"], 0.0002),
                ("r32_s", r32_s, m["id_rel_l2"][sk], 0.0002),
                ("r64", r64_m, m["ood_res64_rel_l2"]["mean"], 0.0002),
                ("r64_s", r64_s, m["ood_res64_rel_l2"][sk], 0.0002),
                ("r128", r128_m, m["ood_res128_rel_l2"]["mean"], 0.0002),
                ("r128_s", r128_s, m["ood_res128_rel_l2"][sk], 0.0002),
                ("ci128", ci128, m["ood_res128_rel_l2"][ck], 0.0002),
                ("hf", hf_m, m["ood_highfreq_rel_l2"]["mean"], 0.0002),
            ]:
                if abs(mv - jv) > tol:
                    mismatches.append(f"S1 L{lineno} {method} {cname}: {mv} vs {jv:.5f}")
        elif mode == "S2":
            task = cells[0].strip("`")
            fam = cells[1]
            method = cells[2].strip("`")
            prng = cells[3] == "YES"
            g_cod = parse_int(cells[4])
            tot_b = parse_int(cells[5])
            gk = (task, fam, method)
            assert gk in agg_map, f"L{lineno}: {gk} not in agg_map!"
            seen.add(gk)
            s2_rows += 1
            a = agg_map[gk]
            if prng != a["uses_prng_basis"]:
                mismatches.append(f"S2 L{lineno} {gk} prng mismatch")
            if abs(g_cod - round(a["bits"]["genome_coded_bits"]["mean"])) > 1:
                mismatches.append(f"S2 L{lineno} {gk} g_cod: {g_cod} vs {a['bits']['genome_coded_bits']['mean']}")
            if abs(tot_b - round(a["bits"]["total_executable_bits"]["mean"])) > 1:
                mismatches.append(f"S2 L{lineno} {gk} tot_b: {tot_b} vs {a['bits']['total_executable_bits']['mean']}")

            m = a["metrics"]
            id_m, id_s, id_ci = parse_pm_ci(cells[6])
            if task == "ctrl_pendulum":
                ood_m, ood_s, ood_ci = parse_pm_ci(cells[7])
                pairs = [("id_return", id_m, id_s, id_ci, 1.0, 0.12), ("ood_mean_return", ood_m, ood_s, ood_ci, 1.0, 0.12)]
            elif task in ("mnist", "fashion_mnist"):
                ood_m, ood_s, ood_ci = parse_pm_ci(cells[7])
                pairs = [("id_acc", id_m, id_s, id_ci, 100.0, 0.02), ("ood_mean_acc", ood_m, ood_s, ood_ci, 100.0, 0.02)]
            elif task == "pde_burgers_1d":
                ood_m, ood_s, ood_ci = parse_pm_ci(cells[7])
                pairs = [("id_rel_l2", id_m, id_s, id_ci, 1.0, 0.0002), ("ood_res128_rel_l2", ood_m, ood_s, ood_ci, 1.0, 0.0002)]
            elif task == "seq_associative_recall":
                # cells[7] = "L32: 48.98 ± 6.36% / L64: 8.75%"
                p32, p64 = [x.strip() for x in cells[7].split("/")]
                l32_m, l32_s = parse_pm(re.sub(r"^L32:\s*", "", p32))
                l64_m = float(re.sub(r"^L64:\s*", "", p64).replace("%", "").strip())
                pairs = [("id_exact_acc", id_m, id_s, id_ci, 100.0, 0.02)]
                sk = "std_ddof1" if "std_ddof1" in m["ood_L32_exact_acc"] else "std"
                if abs(l32_m - m["ood_L32_exact_acc"]["mean"] * 100.0) > 0.02:
                    mismatches.append(f"S2 L{lineno} {gk} L32 mean: {l32_m} vs {m['ood_L32_exact_acc']['mean']*100:.4f}")
                if abs(l32_s - m["ood_L32_exact_acc"][sk] * 100.0) > 0.02:
                    mismatches.append(f"S2 L{lineno} {gk} L32 std: {l32_s} vs {m['ood_L32_exact_acc'][sk]*100:.4f}")
                if abs(l64_m - m["ood_L64_exact_acc"]["mean"] * 100.0) > 0.02:
                    mismatches.append(f"S2 L{lineno} {gk} L64 mean: {l64_m} vs {m['ood_L64_exact_acc']['mean']*100:.4f}")
            else:
                pairs = []
            for mk, mv, sv, civ, scale, tol in pairs:
                sk = "std_ddof1"
                ck = "ci95_half"
                if abs(mv - m[mk]["mean"] * scale) > tol:
                    mismatches.append(f"S2 L{lineno} {gk} {mk}.mean: {mv} vs {m[mk]['mean']*scale:.5f}")
                if abs(sv - m[mk][sk] * scale) > tol:
                    mismatches.append(f"S2 L{lineno} {gk} {mk}.std: {sv} vs {m[mk][sk]*scale:.5f}")
                if abs(civ - m[mk][ck] * scale) > tol:
                    mismatches.append(f"S2 L{lineno} {gk} {mk}.ci95: {civ} vs {m[mk][ck]*scale:.5f}")

    missing = sorted(set(agg_map.keys()) - seen)
    return {
        "decoder_lzma_remaining": decoder_lzma_remaining,
        "s1_rows": s1_rows,
        "s2_rows": s2_rows,
        "missing_rows": missing,
        "n_mismatches": len(mismatches),
        "mismatches": mismatches[:20],
    }


def main() -> None:
    print("=== 1. Auditing harness/decoder_fno.py ===")
    fno_dec = audit_decoder_fno()
    print(json.dumps(fno_dec, indent=2))

    print("\n=== 2. Auditing harness/baseline_5seed_and_fno.json & Immutability ===")
    jrep, agg_map = audit_json_and_immutability()
    print(json.dumps(jrep, indent=2))

    print("\n=== 3. Auditing Tables S1 & S2 in harness/baseline_pareto_summary.md ===")
    mrep = audit_tables_s1_s2(agg_map)
    print(json.dumps(mrep, indent=2))

    out = VERIFY_DIR / "baseline_5seed_fno_audit_report.json"
    out.write_text(json.dumps({"decoder_fno": fno_dec, "json": jrep, "markdown_s1_s2": mrep}, indent=2))
    print(f"\nSaved report to {out}")

    assert fno_dec["ba_passed"] and fno_dec["tamper_ast_passed"]
    assert fno_dec["reconstruct_rng_invariance_max_diff"] == 0.0
    assert fno_dec["multires_forward_32_64_128_ok"]
    assert jrep["n_total_records"] == 180
    assert jrep["n_carried_checked"] == 78
    assert jrep["n_carried_mismatches"] == 0
    assert jrep["n_failed"] == 0
    assert jrep["n_nondet"] == 0
    assert jrep["max_forward_abs_err"] == 0.0
    assert jrep["n_schema_errors"] == 0
    assert jrep["n_coded_gt_raw"] == 0
    assert jrep["n_prng_mismatch"] == 0
    assert jrep["n_param_mismatch"] == 0
    assert jrep["n_nan_inf"] == 0
    assert jrep["n_agg_mismatches"] == 0
    assert mrep["decoder_lzma_remaining"] == 0
    assert mrep["s1_rows"] == 10 and mrep["s2_rows"] == 26
    assert len(mrep["missing_rows"]) == 0
    assert mrep["n_mismatches"] == 0
    print("\nALL HARD AUDIT ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
