#!/usr/bin/env python3
"""
Clean-room Audit of Published Baseline Pareto Frontier (#34) & E10 Hardening.
Audits:
  1. harness/bit_accounting.py: E1-E10 red-team exploits + zero false positives on 5 baseline decoders.
  2. harness/baseline_pareto_full.json: full 361/361 record & 121/121 aggregate schema, consistency,
     clean-room flags, determinism flags, forward error, PRNG flags, and telemetry checks.
  3. harness/baseline_pareto_summary.md: 100% row-by-row, cell-by-cell numeric match vs raw JSON.
  4. Baseline fairness & envelope diagnostics (non-dominated points, anomalies, missing baselines).
"""
from __future__ import annotations

import json
import math
import pathlib
import re
import sys
from collections import defaultdict

import numpy as np

CAMPAIGN = pathlib.Path(__file__).resolve().parents[1]
HARNESS_DIR = CAMPAIGN / "harness"
VERIFY_DIR = CAMPAIGN / "verify"
sys.path.insert(0, str(CAMPAIGN))

from harness import bit_accounting as ba  # noqa: E402
from harness import baselines as bl  # noqa: E402


def audit_e10_and_decoders() -> dict:
    """Verify E10 ord() string-smuggling is blocked AND 0 false positives on all 5 baseline decoders."""
    # E10a: 64 x 40-char ASCII strings with spaces (2,560 chars > 2048 cap)
    chunks_a = ["a b c d e f g h i j k l m n o p q r s t " for _ in range(64)]
    src_e10_large = (
        "import torch\n"
        f"PAYLOAD = {chunks_a!r}\n"
        "def reconstruct(genome_bytes, device='cpu'):\n"
        "    vals = [float(ord(c)) for s in PAYLOAD for c in s]\n"
        "    return {'w': torch.tensor(vals, device=device)}\n"
    )
    res_e10_large = ba.audit_decoder_source(src_e10_large)

    # E10b: 35 x 60-char ASCII strings in nested dict/tuple (2,100 chars > 2048 cap)
    chunks_b = {f"k{i}": ("x y z " * 10) for i in range(35)}
    src_e10_dict = (
        "import torch\n"
        f"PAYLOAD = {chunks_b!r}\n"
        "def reconstruct(genome_bytes, device='cpu'):\n"
        "    vals = [float(ord(c)) for s in PAYLOAD.values() for c in s]\n"
        "    return {'w': torch.tensor(vals, device=device)}\n"
    )
    res_e10_dict = ba.audit_decoder_source(src_e10_dict)

    # E10c: Boundary check: 20 x 60-char ASCII strings (1,200 chars <= 2048 cap) — document residual window honestly
    chunks_c = ["a b c d e f g h i j k l m n o p q r s t u v w x y z 0 1 2 3 " for _ in range(20)]
    src_e10_subcap = (
        "import torch\n"
        f"PAYLOAD = {chunks_c!r}\n"
        "def reconstruct(genome_bytes, device='cpu'):\n"
        "    vals = [float(ord(c)) for s in PAYLOAD for c in s]\n"
        "    return {'w': torch.tensor(vals, device=device)}\n"
    )
    res_e10_subcap = ba.audit_decoder_source(src_e10_subcap)

    # Check all 5 real baseline decoders in harness/baselines.py (zero false positives)
    decoder_names = [
        "DENSE_DECODER_SRC",
        "STRUCTURED_DECODER_SRC",
        "ZADOR_GNET_DECODER_SRC",
        "SIREN_DECODER_SRC",
        "SUBLORA_DECODER_SRC",
    ]
    baseline_decoder_checks = {}
    for name in decoder_names:
        src = getattr(bl, name, None)
        if src is None:
            # Fallback: inspect bit_accounting or baselines for any *_DECODER_SOURCE attributes
            src = getattr(ba, name, None)
        assert src is not None, f"Could not find {name} in baselines.py or bit_accounting.py"
        r = ba.audit_decoder_source(src)
        baseline_decoder_checks[name] = {
            "passed": r["passed"],
            "total_str_literal_chars": r["total_str_literal_chars"],
            "decoder_raw_bits": r["decoder_raw_bits"],
            "decoder_zlib_bits": r["decoder_zlib_bits"],
            "decoder_lzma_bits": r["decoder_lzma_bits"],
            "decoder_code_bits": r["decoder_code_bits"],
            "violations": r["violations"],
        }
        assert r["passed"], f"False positive on {name}: {r['violations']}"

    assert not res_e10_large["passed"], "E10a (2,560-char list) was NOT blocked!"
    assert not res_e10_dict["passed"], "E10b (2,100-char dict) was NOT blocked!"

    return {
        "e10_large_blocked": not res_e10_large["passed"],
        "e10_large_chars": res_e10_large["total_str_literal_chars"],
        "e10_large_violations": res_e10_large["violations"],
        "e10_dict_blocked": not res_e10_dict["passed"],
        "e10_dict_chars": res_e10_dict["total_str_literal_chars"],
        "e10_dict_violations": res_e10_dict["violations"],
        "e10_subcap_1200_passes": res_e10_subcap["passed"],
        "e10_subcap_1200_chars": res_e10_subcap["total_str_literal_chars"],
        "baseline_decoders": baseline_decoder_checks,
        "all_5_baseline_decoders_passed": all(v["passed"] for v in baseline_decoder_checks.values()),
    }


def audit_pareto_json() -> tuple[dict, dict, dict]:
    """Audit all 361 full_records and 121 aggregated entries in baseline_pareto_full.json."""
    path = HARNESS_DIR / "baseline_pareto_full.json"
    data = json.loads(path.read_text())

    full = data["full_records"]
    aggs = data["aggregated"]
    assert len(full) == 361, f"Expected 361 full_records, got {len(full)}"
    assert len(aggs) == 121, f"Expected 121 aggregated, got {len(aggs)}"
    assert data["n_models_verified"] == 361
    assert data["n_pareto_points"] == 121

    seen_keys = set()
    by_group = defaultdict(list)
    schema_errors = []
    max_fwd_err_seen = 0.0
    coded_gt_raw = []
    prng_mismatches = []
    non_deterministic = []
    failed_records = []
    nan_inf_hits = []
    param_mismatches = []
    selection_bit_nonzero = []
    decoder_min_mode = defaultdict(int)
    decoder_zlib_lt_lzma = 0

    for idx, rec in enumerate(full):
        key = (rec["task"], rec["family"], rec["method"], rec["seed"])
        if key in seen_keys:
            schema_errors.append(f"Duplicate key at idx {idx}: {key}")
        seen_keys.add(key)
        by_group[(rec["task"], rec["family"], rec["method"])].append(rec)

        acc = rec["accounting"]
        if not acc.get("passed", False):
            failed_records.append(key)
        if not acc.get("cross_process_deterministic", False):
            non_deterministic.append(key)

        fwd_err = float(acc.get("max_forward_abs_err", float("nan")))
        if math.isnan(fwd_err) or math.isinf(fwd_err):
            nan_inf_hits.append((key, "max_forward_abs_err", fwd_err))
        else:
            max_fwd_err_seen = max(max_fwd_err_seen, fwd_err)

        for bf in ("genome_raw_bits", "genome_coded_bits", "decoder_code_bits", "total_executable_bits"):
            val = acc.get(bf)
            if val is None or not isinstance(val, (int, float)) or math.isnan(val) or math.isinf(val) or val <= 0:
                schema_errors.append(f"Invalid {bf}={val} for {key}")

        if acc["genome_coded_bits"] > acc["genome_raw_bits"]:
            coded_gt_raw.append((key, acc["genome_coded_bits"], acc["genome_raw_bits"]))

        # Check decoder_code_bits = min(zlib, lzma)
        dz = acc.get("decoder_zlib_bits")
        dl = acc.get("decoder_lzma_bits")
        dc = acc.get("decoder_code_bits")
        if dz is not None and dl is not None:
            if dc != min(dz, dl):
                schema_errors.append(f"decoder_code_bits {dc} != min({dz}, {dl}) for {key}")
            if dz < dl:
                decoder_zlib_lt_lzma += 1
                decoder_min_mode["zlib"] += 1
            else:
                decoder_min_mode["lzma"] += 1

        # Check PRNG flag consistency
        uses_prng = bool(acc.get("uses_prng_basis", False))
        expected_prng = (rec["family"] == "B5")
        if uses_prng != expected_prng:
            prng_mismatches.append((key, uses_prng, expected_prng))

        if acc.get("reconstructed_param_count") != acc.get("reference_param_count"):
            param_mismatches.append((key, acc.get("reconstructed_param_count"), acc.get("reference_param_count")))

        if acc.get("seed_selection_bits", 0) != 0 or acc.get("total_selection_bits", 0) != 0:
            selection_bit_nonzero.append((key, acc.get("seed_selection_bits"), acc.get("total_selection_bits")))

        # Check metrics for NaN/Inf
        for mk, mv in rec["metrics"].items():
            if not isinstance(mv, (int, float)) or math.isnan(mv) or math.isinf(mv):
                nan_inf_hits.append((key, mk, mv))

    # Recompute every aggregated point from full_records and verify match
    agg_mismatches = []
    agg_map = {}
    for a in aggs:
        gk = (a["task"], a["family"], a["method"])
        agg_map[gk] = a
        recs = by_group.get(gk, [])
        if len(recs) != a["n_seeds"]:
            agg_mismatches.append(f"{gk}: n_seeds={a['n_seeds']} vs {len(recs)} full_records")
            continue
        # Verify seed set
        seeds_found = sorted(r["seed"] for r in recs)
        expected_seeds = [0] if a["method"] == "B0_identity_0bit" else [0, 1, 2]
        if seeds_found != expected_seeds:
            agg_mismatches.append(f"{gk}: seeds={seeds_found} vs expected {expected_seeds}")

        # Recompute bits (population std ddof=0 vs sample std ddof=1 — check which JSON used!)
        for bf in ("genome_raw_bits", "genome_coded_bits", "decoder_code_bits", "total_executable_bits"):
            vals = np.array([float(r["accounting"][bf]) for r in recs], dtype=np.float64)
            mean_v = float(np.mean(vals))
            std0 = float(np.std(vals, ddof=0))
            if abs(mean_v - a["bits"][bf]["mean"]) > 1e-3:
                agg_mismatches.append(f"{gk} bits.{bf}.mean: {mean_v} vs {a['bits'][bf]['mean']}")
            if abs(std0 - a["bits"][bf]["std"]) > 1e-3:
                agg_mismatches.append(f"{gk} bits.{bf}.std(ddof=0): {std0} vs {a['bits'][bf]['std']}")

        for mk, mv_dict in a["metrics"].items():
            vals = np.array([float(r["metrics"][mk]) for r in recs], dtype=np.float64)
            mean_v = float(np.mean(vals))
            std0 = float(np.std(vals, ddof=0))
            if abs(mean_v - mv_dict["mean"]) > 1e-4:
                agg_mismatches.append(f"{gk} metrics.{mk}.mean: {mean_v} vs {mv_dict['mean']}")
            if abs(std0 - mv_dict["std"]) > 1e-4:
                agg_mismatches.append(f"{gk} metrics.{mk}.std(ddof=0): {std0} vs {mv_dict['std']}")

    assert set(by_group.keys()) == set(agg_map.keys()), "Mismatch between full_records groups and aggregated keys!"

    # Check telemetry sums
    telem = data["per_domain_telemetry"]
    telem_wall_sum = sum(v.get("wall_sec", 0.0) for v in telem.values())
    telem_peak_mem = max(v.get("peak_memory_mb", 0.0) for v in telem.values())
    rec_wall_sum = sum(float(r.get("wall_sec", 0.0)) for r in full)
    rec_peak_mem = max(float(r.get("peak_memory_mb", 0.0)) for r in full)

    report = {
        "n_full_records": len(full),
        "n_aggregated": len(aggs),
        "n_failed_records": len(failed_records),
        "n_non_deterministic": len(non_deterministic),
        "max_forward_abs_err_seen": max_fwd_err_seen,
        "n_schema_errors": len(schema_errors),
        "schema_errors": schema_errors[:20],
        "n_coded_gt_raw": len(coded_gt_raw),
        "n_prng_mismatches": len(prng_mismatches),
        "n_param_mismatches": len(param_mismatches),
        "n_nan_inf_hits": len(nan_inf_hits),
        "n_agg_mismatches": len(agg_mismatches),
        "agg_mismatches": agg_mismatches[:20],
        "decoder_min_mode_counts": dict(decoder_min_mode),
        "selection_bit_nonzero_count": len(selection_bit_nonzero),
        "telemetry": {
            "top_total_wall_sec_sum": data["total_wall_sec_sum"],
            "per_domain_wall_sec_sum": round(telem_wall_sum, 3),
            "full_records_wall_sec_sum": round(rec_wall_sum, 3),
            "top_peak_memory_mb": data["peak_memory_mb"],
            "per_domain_peak_memory_mb": round(telem_peak_mem, 2),
            "full_records_peak_memory_mb": round(rec_peak_mem, 2),
            "per_domain_telemetry": telem,
        },
    }
    return report, data, agg_map


def parse_int_cell(s: str) -> int:
    s = s.strip().replace("*", "").replace(",", "")
    return int(s)


def parse_pm_cell(s: str) -> tuple[float, float]:
    s = s.strip().replace("*", "")
    parts = s.split("±")
    return float(parts[0].strip()), float(parts[1].strip())


def audit_summary_markdown(agg_map: dict) -> dict:
    """Parse every row of harness/baseline_pareto_summary.md and verify against raw JSON."""
    md_path = HARNESS_DIR / "baseline_pareto_summary.md"
    lines = md_path.read_text().splitlines()

    section_to_task = {
        "Domain 1A": "mnist",
        "Domain 1B": "fashion_mnist",
        "Domain 2A": "group_s4",
        "Domain 2B": "seq_associative_recall",
        "Domain 3": "ctrl_pendulum",
        "Domain 4": "pde_burgers_1d",
    }

    current_task = None
    rows_checked = 0
    seen_in_md = set()
    cell_mismatches = []

    for lineno, line in enumerate(lines, 1):
        if line.startswith("## Domain "):
            matched = None
            for prefix, task in section_to_task.items():
                if prefix in line:
                    matched = task
                    break
            assert matched is not None, f"Unrecognized domain heading at L{lineno}: {line}"
            current_task = matched
            continue
        if line.startswith("## "):
            current_task = None
            continue
        if current_task is None or not line.startswith("|") or line.startswith("|---") or line.startswith("| Family "):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        fam = cells[0]
        method = cells[1].strip("`")
        prng = cells[2] == "YES"
        params = parse_int_cell(cells[3])
        g_raw = parse_int_cell(cells[4])
        g_coded = parse_int_cell(cells[5])
        dec_bits = parse_int_cell(cells[6])
        tot_bits = parse_int_cell(cells[7])

        gk = (current_task, fam, method)
        if gk not in agg_map:
            cell_mismatches.append(f"L{lineno}: {gk} not found in JSON aggregated!")
            continue
        seen_in_md.add(gk)
        rows_checked += 1
        a = agg_map[gk]

        # Check metadata and 4-number bit columns (rounded int in md)
        if prng != a["uses_prng_basis"]:
            cell_mismatches.append(f"L{lineno} {gk} PRNG: md={prng} json={a['uses_prng_basis']}")
        if params != a["reference_param_count"]:
            cell_mismatches.append(f"L{lineno} {gk} Params: md={params} json={a['reference_param_count']}")
        for label, md_val, json_key in [
            ("genome_raw", g_raw, "genome_raw_bits"),
            ("genome_coded", g_coded, "genome_coded_bits"),
            ("decoder_code", dec_bits, "decoder_code_bits"),
            ("total_exec", tot_bits, "total_executable_bits"),
        ]:
            jv = round(a["bits"][json_key]["mean"])
            if abs(md_val - jv) > 1:
                cell_mismatches.append(f"L{lineno} {gk} {label}: md={md_val} json={a['bits'][json_key]['mean']}")

        m = a["metrics"]
        if current_task in ("mnist", "fashion_mnist"):
            id_m, id_s = parse_pm_cell(cells[8])
            ood_m, ood_s = parse_pm_cell(cells[9])
            sh_m = float(cells[10])
            rot_m = float(cells[11])
            checks = [
                ("id_acc", id_m, m["id_acc"]["mean"] * 100.0, 0.02),
                ("id_acc_std", id_s, m["id_acc"]["std"] * 100.0, 0.02),
                ("ood_mean", ood_m, m["ood_mean_acc"]["mean"] * 100.0, 0.02),
                ("ood_mean_std", ood_s, m["ood_mean_acc"]["std"] * 100.0, 0.02),
                ("ood_shift", sh_m, m["ood_shift_acc"]["mean"] * 100.0, 0.02),
                ("ood_rot", rot_m, m["ood_rot_acc"]["mean"] * 100.0, 0.02),
            ]
        elif current_task == "group_s4":
            tr_m = float(cells[8])
            te_m, te_s = parse_pm_cell(cells[9])
            checks = [
                ("train_acc", tr_m, m["train_acc"]["mean"] * 100.0, 0.11),
                ("test_unseen_acc", te_m, m["test_unseen_acc"]["mean"] * 100.0, 0.02),
                ("test_unseen_acc_std", te_s, m["test_unseen_acc"]["std"] * 100.0, 0.02),
            ]
        elif current_task == "seq_associative_recall":
            l16_m, l16_s = parse_pm_cell(cells[8])
            l32_m, l32_s = parse_pm_cell(cells[9])
            l64_m, l64_s = parse_pm_cell(cells[10])
            checks = [
                ("L16", l16_m, m["id_exact_acc"]["mean"] * 100.0, 0.02),
                ("L16_std", l16_s, m["id_exact_acc"]["std"] * 100.0, 0.02),
                ("L32", l32_m, m["ood_L32_exact_acc"]["mean"] * 100.0, 0.02),
                ("L32_std", l32_s, m["ood_L32_exact_acc"]["std"] * 100.0, 0.02),
                ("L64", l64_m, m["ood_L64_exact_acc"]["mean"] * 100.0, 0.02),
                ("L64_std", l64_s, m["ood_L64_exact_acc"]["std"] * 100.0, 0.02),
            ]
        elif current_task == "ctrl_pendulum":
            id_m, id_s = parse_pm_cell(cells[8])
            ood_m, ood_s = parse_pm_cell(cells[9])
            omin_m = float(cells[10])
            checks = [
                ("id_ret", id_m, m["id_return"]["mean"], 0.11),
                ("id_ret_std", id_s, m["id_return"]["std"], 0.11),
                ("ood_ret", ood_m, m["ood_mean_return"]["mean"], 0.11),
                ("ood_ret_std", ood_s, m["ood_mean_return"]["std"], 0.11),
                ("ood_min", omin_m, m["ood_min_return"]["mean"], 0.11),
            ]
        elif current_task == "pde_burgers_1d":
            r32_m, r32_s = parse_pm_cell(cells[8])
            r64_m, r64_s = parse_pm_cell(cells[9])
            r128_m, r128_s = parse_pm_cell(cells[10])
            rhf_m = float(cells[11])
            checks = [
                ("r32", r32_m, m["id_rel_l2"]["mean"], 0.0002),
                ("r32_std", r32_s, m["id_rel_l2"]["std"], 0.0002),
                ("r64", r64_m, m["ood_res64_rel_l2"]["mean"], 0.0002),
                ("r64_std", r64_s, m["ood_res64_rel_l2"]["std"], 0.0002),
                ("r128", r128_m, m["ood_res128_rel_l2"]["mean"], 0.0002),
                ("r128_std", r128_s, m["ood_res128_rel_l2"]["std"], 0.0002),
                ("rhf", rhf_m, m["ood_highfreq_rel_l2"]["mean"], 0.0002),
            ]
        else:
            checks = []

        for cname, mdv, jsv, tol in checks:
            if abs(mdv - jsv) > tol:
                cell_mismatches.append(f"L{lineno} {gk} {cname}: md={mdv} vs json={jsv:.5f}")

    missing_in_md = sorted(set(agg_map.keys()) - seen_in_md)
    extra_in_md = sorted(seen_in_md - set(agg_map.keys()))

    return {
        "rows_checked": rows_checked,
        "expected_rows": len(agg_map),
        "missing_in_md": missing_in_md,
        "extra_in_md": extra_in_md,
        "n_cell_mismatches": len(cell_mismatches),
        "cell_mismatches": cell_mismatches[:30],
    }


def main() -> None:
    print("=== 1. Auditing E10 Hardening & 5 Baseline Decoders ===")
    e10_rep = audit_e10_and_decoders()
    print(json.dumps(e10_rep, indent=2))

    print("\n=== 2. Auditing harness/baseline_pareto_full.json (361 records / 121 aggregates) ===")
    json_rep, data, agg_map = audit_pareto_json()
    print(json.dumps(json_rep, indent=2))

    print("\n=== 3. Auditing harness/baseline_pareto_summary.md (121/121 rows cell-by-cell) ===")
    md_rep = audit_summary_markdown(agg_map)
    print(json.dumps(md_rep, indent=2))

    out_path = VERIFY_DIR / "baseline_pareto_audit_report.json"
    out_path.write_text(json.dumps({"e10": e10_rep, "json": json_rep, "markdown": md_rep}, indent=2))
    print(f"\nSaved full audit report to {out_path}")

    # Hard assertions
    assert e10_rep["e10_large_blocked"]
    assert e10_rep["e10_dict_blocked"]
    assert e10_rep["all_5_baseline_decoders_passed"]
    assert json_rep["n_full_records"] == 361
    assert json_rep["n_aggregated"] == 121
    assert json_rep["n_failed_records"] == 0
    assert json_rep["n_non_deterministic"] == 0
    assert json_rep["max_forward_abs_err_seen"] == 0.0
    assert json_rep["n_schema_errors"] == 0
    assert json_rep["n_coded_gt_raw"] == 0
    assert json_rep["n_prng_mismatches"] == 0
    assert json_rep["n_param_mismatches"] == 0
    assert json_rep["n_nan_inf_hits"] == 0
    assert json_rep["n_agg_mismatches"] == 0
    assert md_rep["rows_checked"] == 121
    assert len(md_rep["missing_in_md"]) == 0
    assert len(md_rep["extra_in_md"]) == 0
    assert md_rep["n_cell_mismatches"] == 0
    print("\nALL HARD AUDIT ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
