#!/usr/bin/env python3
"""
Clean-room Audit of #65 (exp-morpho final deliverables):
  1. Standalone decoder SHA-256 & byte parity (decoder.py, decoder_h4.py, decoder_m4_pde.py,
     plus DECODER_H1/M1 in decoders.py) across all 165/165 5-seed runs + dual-AST checks.
  2. exp5_5seed_winners.json (165/165 runs, 33/33 5-seed ddof=1 & 95% Student-t CI recomputation).
  3. exp2_algorithmic.json (144/144 runs) integrity check.
  4. Independent recomputation of ALL headline Welch t / MWU / paired t p-values & BOTH
     genome_coded_bits and total_executable_bits compression ratios vs baseline_5seed_and_fno.json
     and baseline_matched_controls.json (Table S3).
  5. Exact verification of exp5_5seed_winners.py (eval seed=100 on Control, vocab_size=64 on AssocRecall).
"""
from __future__ import annotations

import hashlib
import json
import math
import pathlib
import sys
from collections import defaultdict

import numpy as np
from scipy import stats

CAMPAIGN = pathlib.Path(__file__).resolve().parents[1]
MORPHO_DIR = CAMPAIGN / "experiments" / "morpho"
RES_DIR = MORPHO_DIR / "results"
HARNESS_DIR = CAMPAIGN / "harness"
VERIFY_DIR = CAMPAIGN / "verify"

sys.path.insert(0, str(CAMPAIGN))
sys.path.insert(0, str(VERIFY_DIR))

from harness import bit_accounting as ba  # noqa: E402
import test_bit_accounting_tamper as tamper  # noqa: E402
from experiments.morpho import decoders as mdec  # noqa: E402

T_CRIT_DF4 = float(stats.t.ppf(0.975, df=4))


def audit_decoders(e5: dict) -> dict:
    file_map = {
        "H3": (MORPHO_DIR / "decoder.py", mdec.DECODER_H3),
        "H4": (MORPHO_DIR / "decoder_h4.py", mdec.DECODER_H4),
        "M4": (MORPHO_DIR / "decoder_m4_pde.py", mdec.DECODER_M4_PDE),
    }
    extra_map = {
        "H1": mdec.DECODER_H1,
        "M1": mdec.DECODER_M1,
    }
    dec_info = {}
    valid_canon_shas = {}
    for fam, (path, mod_str) in file_map.items():
        raw_bytes = path.read_bytes()
        src = raw_bytes.decode("utf-8")
        assert src == mod_str, f"{path.name} differs from decoders.py constant!"
        sha_disk = hashlib.sha256(raw_bytes).hexdigest()
        b = ba.audit_decoder_source(src)
        t = tamper.audit_decoder_ast(src)
        sha_canon = hashlib.sha256(b["canonical_source"].encode("utf-8")).hexdigest()
        assert b["passed"] and t.passed, f"Dual-AST failed on {path.name}"
        assert len(raw_bytes) <= 4096, f"{path.name} exceeds 4096 B: {len(raw_bytes)}"
        dec_info[fam] = {
            "file": path.name,
            "byte_identical_to_decoders_py": src == mod_str,
            "raw_bytes_disk": len(raw_bytes),
            "raw_bytes_canonical": b["decoder_raw_bits"] // 8,
            "decoder_code_bits": b["decoder_code_bits"],
            "sha256_disk_16": sha_disk[:16],
            "sha256_canon_16": sha_canon[:16],
            "ba_passed": b["passed"],
            "tamper_passed": t.passed,
        }
        valid_canon_shas[fam] = (sha_canon, b["decoder_code_bits"], len(raw_bytes))

    for fam, mod_str in extra_map.items():
        raw_bytes = mod_str.encode("utf-8")
        b = ba.audit_decoder_source(mod_str)
        t = tamper.audit_decoder_ast(mod_str)
        sha_canon = hashlib.sha256(b["canonical_source"].encode("utf-8")).hexdigest()
        assert b["passed"] and t.passed and len(raw_bytes) <= 4096
        dec_info[fam] = {
            "file": "decoders.py",
            "raw_bytes_disk": len(raw_bytes),
            "raw_bytes_canonical": b["decoder_raw_bits"] // 8,
            "decoder_code_bits": b["decoder_code_bits"],
            "sha256_disk_16": hashlib.sha256(raw_bytes).hexdigest()[:16],
            "sha256_canon_16": sha_canon[:16],
            "ba_passed": b["passed"],
            "tamper_passed": t.passed,
        }
        valid_canon_shas[fam] = (sha_canon, b["decoder_code_bits"], len(raw_bytes))

    # Verify every run in exp5_5seed_winners.json matches its family's exact canonical sha & bits!
    sha_mismatches = []
    for r in e5["runs"]:
        base_fam = r["family"].split("_")[0]  # H3_ablat -> H3, M4_ablat -> M4, H4_ablat -> H4, M1_ablat -> M1
        exp_sha, exp_cb, exp_rb = valid_canon_shas[base_fam]
        if r["sha256_decoder"] != exp_sha:
            sha_mismatches.append((r["task"], r["method"], r["seed"], r["sha256_decoder"][:16], exp_sha[:16]))
        if r["four_numbers"]["decoder_code_bits"] != exp_cb:
            sha_mismatches.append((r["task"], r["method"], r["seed"], "code_bits", r["four_numbers"]["decoder_code_bits"], exp_cb))
        if r["decoder_raw_bytes"] != exp_rb:
            sha_mismatches.append((r["task"], r["method"], r["seed"], "raw_bytes", r["decoder_raw_bytes"], exp_rb))

    return {
        "decoders": dec_info,
        "n_run_sha_or_bit_mismatches": len(sha_mismatches),
        "mismatches": sha_mismatches[:10],
    }


def audit_exp5_json(e5: dict) -> tuple[dict, dict, dict]:
    runs = e5["runs"]
    summ = e5["summary"]
    assert len(runs) == 165, f"Expected 165 runs, got {len(runs)}"
    assert len(summ) == 33, f"Expected 33 summaries, got {len(summ)}"

    seen = set()
    by_group = defaultdict(list)
    n_det = 0
    max_we = 0.0
    max_fe = 0.0
    n_coded_gt_raw = 0
    n_nan = 0
    param_counts = defaultdict(set)

    for r in runs:
        k = (r["task"], r["method"], r["seed"])
        assert k not in seen, f"Duplicate {k}"
        seen.add(k)
        by_group[(r["task"], r["method"])].append(r)

        if r.get("cross_process_deterministic") is True:
            n_det += 1
        we = float(r.get("max_weight_err", float("nan")))
        fe = float(r.get("max_fwd_err", float("nan")))
        if math.isnan(we) or math.isnan(fe):
            n_nan += 1
        else:
            max_we = max(max_we, we)
            max_fe = max(max_fe, fe)
        fn = r["four_numbers"]
        if fn["genome_coded_bits"] > fn["genome_raw_bits"]:
            n_coded_gt_raw += 1
        param_counts[(r["task"], r["method"])].add(r.get("ref_param_count"))
        for mv in r["metrics"].values():
            if not isinstance(mv, (int, float)) or math.isnan(mv) or math.isinf(mv):
                n_nan += 1

    # Recompute all 33 summaries (ddof=1 & 95% Student-t CI)
    summ_mismatches = []
    summ_map = {}
    for s in summ:
        gk = (s["task"], s["method"])
        summ_map[gk] = s
        grp = by_group[gk]
        assert len(grp) == 5 and sorted(r["seed"] for r in grp) == [0, 1, 2, 3, 4], f"Bad seeds for {gk}"
        for lbl, skey in [("genome_raw_bits", "genome_raw_bits_mean"), ("genome_coded_bits", "genome_coded_bits_mean"), ("total_executable_bits", "total_executable_bits_mean")]:
            mu = float(np.mean([r["four_numbers"][lbl] for r in grp]))
            if abs(mu - s[skey]) > 0.2:
                summ_mismatches.append(f"{gk} {skey}: {mu} vs {s[skey]}")
        mkeys = list(grp[0]["metrics"].keys())
        for mk in mkeys:
            vals = np.array([float(r["metrics"][mk]) for r in grp], dtype=np.float64)
            mu = float(np.mean(vals))
            sd1 = float(np.std(vals, ddof=1))
            ci = T_CRIT_DF4 * sd1 / math.sqrt(5.0)
            if abs(mu - s["metrics"][f"{mk}_mean"]) > 1e-4:
                summ_mismatches.append(f"{gk} {mk}_mean: {mu} vs {s['metrics'][f'{mk}_mean']}")
            if abs(sd1 - s["metrics"][f"{mk}_std_ddof1"]) > 1e-4:
                summ_mismatches.append(f"{gk} {mk}_std_ddof1: {sd1} vs {s['metrics'][f'{mk}_std_ddof1']}")
            if abs(ci - s["metrics"][f"{mk}_ci95"]) > 1e-4:
                summ_mismatches.append(f"{gk} {mk}_ci95: {ci} vs {s['metrics'][f'{mk}_ci95']}")

    # Check key param counts match baselines exactly (zero readout-head cheat!)
    for (task, meth), pset in param_counts.items():
        assert len(pset) == 1
        pc = next(iter(pset))
        if task == "seq_associative_recall":
            assert pc == 75328, f"Expected 75328 params for tf64 {meth}, got {pc}"
        elif task in ("mnist", "fashion_mnist") and "cnn2d_m" in meth:
            assert pc == 6090, f"Expected 6090 params for cnn2d_m {meth}, got {pc}"
        elif task in ("mnist", "fashion_mnist") and "mlp" in meth:
            assert pc == 109386, f"Expected 109386 params for mlp {meth}, got {pc}"
        elif task == "ctrl_pendulum":
            assert pc == 1217, f"Expected 1217 params for pendulum {meth}, got {pc}"

    return {
        "n_runs": len(runs),
        "n_summaries": len(summ),
        "n_cross_process_det": n_det,
        "max_weight_err": max_we,
        "max_fwd_err": max_fe,
        "n_coded_gt_raw": n_coded_gt_raw,
        "n_nan": n_nan,
        "n_summ_mismatches": len(summ_mismatches),
        "summ_mismatches": summ_mismatches[:15],
    }, by_group, summ_map


def audit_exp2_json() -> dict:
    d = json.loads((RES_DIR / "exp2_algorithmic.json").read_text())
    runs = d["runs"]
    max_we = max(float(r.get("max_weight_err", 0.0)) for r in runs)
    max_fe = max(float(r.get("max_fwd_err", 0.0)) for r in runs)
    n_det = sum(1 for r in runs if r.get("cross_process_deterministic") is True)
    n_nan = sum(
        1 for r in runs for mv in r["metrics"].values()
        if not isinstance(mv, (int, float)) or math.isnan(mv) or math.isinf(mv)
    )
    return {
        "n_runs": len(runs),
        "n_summaries": len(d["summary"]),
        "n_cross_process_det": n_det,
        "max_weight_err": max_we,
        "max_fwd_err": max_fe,
        "n_nan": n_nan,
        "wall_sec": d.get("wall_sec"),
        "peak_memory_mb": d.get("peak_memory_mb"),
    }


def audit_headline_stats(by_group: dict) -> list[dict]:
    """Independently recompute ALL headline Welch/MWU/paired tests & genome/total ratios vs S1/S2/S3."""
    b1 = json.loads((HARNESS_DIR / "baseline_5seed_and_fno.json").read_text())
    b2 = json.loads((HARNESS_DIR / "baseline_matched_controls.json").read_text())
    b_idx = defaultdict(list)
    for d in (b1, b2):
        for r in d["all_5seed_records"]:
            b_idx[(r["task"], r["method"])].append(r)

    # (task, our_method, our_mk, base_method, base_mk, label)
    checks = [
        # AssocRecall H4
        ("seq_associative_recall", "H4_Wlp_Q4_ord1_4b_s1100", "ood_L64_tok_acc", "B1_tf_p75_3bit", "ood_L64_exact_acc", "H4_s1100 vs B1_tf64_p75 (1100st) L64"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord1_4b_s1100", "ood_L32_tok_acc", "B1_tf64_p75_3bit_s2600", "ood_L32_exact_acc", "H4_s1100 vs B1_tf64_p75_s2600 L32"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord1_4b_s1100", "ood_L64_tok_acc", "B1_tf64_p75_3bit_s2600", "ood_L64_exact_acc", "H4_s1100 vs B1_tf64_p75_s2600 L64"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord1_4b_s1100", "ood_L64_tok_acc", "B1_tf32_p0_4bit_s4200", "ood_L64_exact_acc", "H4_s1100 vs B1_tf32_p0_s4200 L64"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord2_4b", "ood_L64_tok_acc", "B1_tf64_p50_4bit_s2600", "ood_L64_exact_acc", "H4_ord2 vs B1_tf64_p50_s2600 L64"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord2_4b", "ood_L64_tok_acc", "B1_tf_p0_6bit", "ood_L64_exact_acc", "H4_ord2 vs B1_tf_p0_6bit L64"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord2_4b", "ood_L64_tok_acc", "B1_tf32_p0_4bit_s4200", "ood_L64_exact_acc", "H4_ord2 vs B1_tf32_p0_s4200 L64"),
        # PDE Burgers 1D M4
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b_Jdiag", "ood_res128_rel_l2", "B2_fno1d_w8_m8_L2_6bit", "ood_res128_rel_l2", "M4_unf_Jdiag vs B2_FNO_w8m8 (700st) r128"),
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b_Jdiag", "ood_highfreq_rel_l2", "B2_fno1d_w8_m8_L2_6bit", "ood_highfreq_rel_l2", "M4_unf_Jdiag vs B2_FNO_w8m8 (700st) hf"),
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b_Jdiag", "ood_res128_rel_l2", "B2_fno1d_w8_m8_L2_6bit_s2600", "ood_res128_rel_l2", "M4_unf_Jdiag vs B2_FNO_w8m8_s2600 r128"),
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b_Jdiag", "ood_highfreq_rel_l2", "B2_fno1d_w8_m8_L2_6bit_s2600", "ood_highfreq_rel_l2", "M4_unf_Jdiag vs B2_FNO_w8m8_s2600 hf"),
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b_s700", "ood_res128_rel_l2", "B2_fno1d_w4_m4_L2_4bit", "ood_res128_rel_l2", "M4_unf_s700 vs B2_FNO_w4m4 (700st) r128"),
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b_s700", "ood_highfreq_rel_l2", "B2_fno1d_w8_m8_L2_6bit", "ood_highfreq_rel_l2", "M4_unf_s700 vs B2_FNO_w8m8 (700st) hf"),
        # Vision H3
        ("mnist", "H3_cnn2d_m_K255_4b", "id_acc", "B5_sublora_d768_4bit", "id_acc", "H3_mnist vs B5_sublora ID"),
        ("mnist", "H3_cnn2d_m_K255_4b", "ood_mean_acc", "B3_zador_learned_latent_c8_h32_6b", "ood_mean_acc", "H3_mnist vs B3_zador OOD"),
        ("fashion_mnist", "H3_cnn2d_m_K255_4b", "ood_mean_acc", "B1_cnn2d_m_p0_4bit", "ood_mean_acc", "H3_fmnist vs B1_cnn2d_m OOD"),
        # Control H3
        ("ctrl_pendulum", "H3_K64_4b", "id_return", "B1_mlp_tiny8_4bit_s480", "id_return", "H3_pendulum vs B1_tiny8_s480 ID"),
    ]

    results = []
    for task, om, omk, bm, bmk, label in checks:
        orows = sorted(by_group[(task, om)], key=lambda x: x["seed"])
        brows = sorted(b_idx[(task, bm)], key=lambda x: x["seed"])
        assert len(orows) == 5 and len(brows) == 5, f"Missing 5 rows for {label}"
        ov = [float(r["metrics"][omk]) for r in orows]
        bv = [float(r["metrics"][bmk]) for r in brows]
        og = float(np.mean([r["four_numbers"]["genome_coded_bits"] for r in orows]))
        ot = float(np.mean([r["four_numbers"]["total_executable_bits"] for r in orows]))
        bg = float(np.mean([r["accounting"]["genome_coded_bits"] for r in brows]))
        bt = float(np.mean([r["accounting"]["total_executable_bits"] for r in brows]))
        t_w, p_w = stats.ttest_ind(ov, bv, equal_var=False)
        u_m, p_u = stats.mannwhitneyu(ov, bv, alternative="two-sided")
        results.append({
            "label": label,
            "our_genome_b": round(og, 1),
            "base_genome_b": round(bg, 1),
            "genome_ratio": round(bg / og, 2),
            "our_total_b": round(ot, 1),
            "base_total_b": round(bt, 1),
            "total_ratio": round(bt / ot, 2),
            "our_mean": round(float(np.mean(ov)), 5),
            "base_mean": round(float(np.mean(bv)), 5),
            "welch_t": round(float(t_w), 3),
            "welch_p": float(f"{p_w:.3e}"),
            "mwu_p": round(float(p_u), 4),
        })

    # Paired 5-seed ablations
    paired_checks = [
        ("mnist", "H3_cnn2d_m_K128_4b", "H3_cnn2d_m_K128_ablat_smooth", "id_acc", "H3 MNIST Quasi vs Smooth"),
        ("fashion_mnist", "H3_cnn2d_m_K128_4b", "H3_cnn2d_m_K128_ablat_smooth", "id_acc", "H3 FMNIST Quasi vs Smooth"),
        ("ctrl_pendulum", "H3_K32_4b", "H3_K32_ablat_smooth", "id_return", "H3 Pendulum Quasi vs Smooth"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord2_4b", "H4_Wlp_Q4_ablat_NoWlp", "ood_L64_tok_acc", "H4 Q4_ord2 vs NoWlp L64"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord1_4b", "H4_Wlp_Q2_ord1_4b", "ood_L64_tok_acc", "H4 Q4 vs Q2 L64"),
        ("pde_rd_2d", "M4_op2d_L2_h6_P2_6b", "M4_op2d_L2_h6_P2_6b_Jdiag", "ood_res64_rel_l2", "M4 2D RD coupled_J vs Jdiag r64"),
    ]
    paired_out = []
    for task, m1, m2, mk, label in paired_checks:
        r1 = sorted(by_group[(task, m1)], key=lambda x: x["seed"])
        r2 = sorted(by_group[(task, m2)], key=lambda x: x["seed"])
        v1 = [float(r["metrics"][mk]) for r in r1]
        v2 = [float(r["metrics"][mk]) for r in r2]
        t_p, p_p = stats.ttest_rel(v1, v2)
        paired_out.append({
            "label": label,
            "m1_mean": round(float(np.mean(v1)), 5),
            "m2_mean": round(float(np.mean(v2)), 5),
            "diff": round(float(np.mean(v1) - np.mean(v2)), 5),
            "paired_t": round(float(t_p), 3),
            "paired_p": float(f"{p_p:.3e}"),
        })
    return results, paired_out


def audit_script() -> dict:
    src = (MORPHO_DIR / "exp5_5seed_winners.py").read_text()
    return {
        "evaluate_suite_present": "evaluate_suite" in src,
        "control_eval_seed_100": "env_p.evaluate(ref, batch_size=512, seed=100)" in src and "env_r.evaluate(ref, batch_size=512, seed=100)" in src,
        "vocab_size_64": "vocab_size=64" in src,
        "verify_subprocess_true": "verify_subprocess=True" in src and "verify_subprocess=False" not in src,
    }


def main() -> None:
    e5 = json.loads((RES_DIR / "exp5_5seed_winners.json").read_text())
    dec_rep = audit_decoders(e5)
    e5_rep, by_group, _ = audit_exp5_json(e5)
    e2_rep = audit_exp2_json()
    h_stats, p_stats = audit_headline_stats(by_group)
    sc_rep = audit_script()

    full = {
        "decoders": dec_rep,
        "exp5_5seed_winners": e5_rep,
        "exp2_algorithmic": e2_rep,
        "script_parity": sc_rep,
        "headline_welch_mwu": h_stats,
        "paired_ablations": p_stats,
    }
    print(json.dumps(full, indent=2))
    out = VERIFY_DIR / "morpho_5seed_audit_report.json"
    out.write_text(json.dumps(full, indent=2))

    assert dec_rep["n_run_sha_or_bit_mismatches"] == 0
    assert e5_rep["n_runs"] == 165 and e5_rep["n_summaries"] == 33
    assert e5_rep["n_cross_process_det"] == 165
    assert e5_rep["max_weight_err"] == 0.0 and e5_rep["max_fwd_err"] == 0.0
    assert e5_rep["n_coded_gt_raw"] == 0 and e5_rep["n_nan"] == 0
    assert e5_rep["n_summ_mismatches"] == 0
    assert e2_rep["n_runs"] == 144 and e2_rep["max_weight_err"] == 0.0 and e2_rep["max_fwd_err"] == 0.0 and e2_rep["n_nan"] == 0
    assert not sc_rep["evaluate_suite_present"] and sc_rep["control_eval_seed_100"] and sc_rep["vocab_size_64"] and sc_rep["verify_subprocess_true"]
    print("\nALL HARD MORPHO 5-SEED AUDIT ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
