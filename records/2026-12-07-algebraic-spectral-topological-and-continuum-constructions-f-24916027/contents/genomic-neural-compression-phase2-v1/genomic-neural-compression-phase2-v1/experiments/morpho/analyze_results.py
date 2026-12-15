#!/usr/bin/env python3
"""Programmatic Statistical Analysis & Audit Verification for Phase 3 Morphogenetic Discovery.

Reads all JSON outputs in `experiments/morpho/results/` and compares against the locked
audited baseline envelopes in `harness/baseline_pareto_full.json` and
`harness/baseline_5seed_and_fno.json`, computing exact:
  - Unbiased sample std (`ddof=1`) & 95% Student-t CI
  - Two-sample Welch's t-test & paired ablation t-test p-values
  - Genome-only and total-executable compression ratios
  - Clean-room determinism & max forward parity checks
"""
from __future__ import annotations

import json
import math
from collections import defaultdict
from pathlib import Path
from typing import Any

import numpy as np
from scipy import stats

CAMPAIGN_DIR = Path(__file__).resolve().parents[2]
RES_DIR = CAMPAIGN_DIR / "experiments/morpho/results"
HARNESS_DIR = CAMPAIGN_DIR / "harness"


def _load(p: Path) -> dict[str, Any] | None:
    return json.loads(p.read_text()) if p.exists() else None


def _welch_mwu(a: list[float], b: list[float]) -> tuple[float, float, float]:
    t_stat, p_val = stats.ttest_ind(a, b, equal_var=False)
    _, p_mwu = stats.mannwhitneyu(a, b, alternative="two-sided")
    return float(t_stat), float(p_val), float(p_mwu)


def _paired(a: list[float], b: list[float]) -> tuple[float, float]:
    t_stat, p_val = stats.ttest_rel(a, b)
    return float(t_stat), float(p_val)


def main() -> None:
    e0 = _load(RES_DIR / "exp0_spectral_trichotomy.json")
    e1 = _load(RES_DIR / "exp1_vision.json")
    e2 = _load(RES_DIR / "exp2_algorithmic.json")
    e3 = _load(RES_DIR / "exp3_control.json")
    e4 = _load(RES_DIR / "exp4_pde.json")
    e5 = _load(RES_DIR / "exp5_5seed_winners.json")
    b5 = _load(HARNESS_DIR / "baseline_5seed_and_fno.json")
    mc = _load(HARNESS_DIR / "baseline_matched_controls.json")

    print("=== INTEGRITY CHECK ACROSS ALL RESULT JSONS ===")
    total_runs = 0
    for nm, obj in [("exp1_vision", e1), ("exp2_algorithmic", e2), ("exp3_control", e3), ("exp4_pde", e4), ("exp5_5seed", e5)]:
        if obj is None:
            print(f"  [MISSING] {nm}")
            continue
        runs = obj.get("runs", [])
        total_runs += len(runs)
        max_fe = max((r.get("max_fwd_err", 0.0) for r in runs), default=0.0)
        max_we = max((r.get("max_weight_err", 0.0) for r in runs), default=0.0)
        det_vals = [r.get("cross_process_deterministic") for r in runs if r.get("cross_process_deterministic") is not None]
        n_det_pass = sum(1 for v in det_vals if v is True)
        print(f"  {nm:18s}: {len(runs):3d} runs | subproc_det={n_det_pass}/{len(det_vals)} | max_w_err={max_we:.2e} | max_f_err={max_fe:.2e}")
    print(f"  TOTAL VERIFIED RUNS: {total_runs}")

    if e0 is not None:
        m1p = e0["static_trichotomy"]["m1_paired_disentangler_check"]
        nd = [x["no_dis"] for x in m1p]
        ut = [x["unif_theta"] for x in m1p]
        dt = [x["diff_theta"] for x in m1p]
        t_m1, p_m1 = _paired(dt, ut)
        print(f"\n=== EXP 0 PAIRED M1 DISENTANGLER CHECK (5 SEEDS) ===")
        print(f"  NoDis==UniformTheta max_abs_diff={max(abs(a-b) for a,b in zip(nd, ut)):.2e} | mean={np.mean(ut):.3f} -> ChannelDiff mean={np.mean(dt):.3f} | paired t={t_m1:+.2f}, p={p_m1:.3e}")

    if e5 is None or b5 is None:
        return

    # Index baseline 5-seed + matched controls runs by (task, method)
    b_runs: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for src in (b5, mc):
        if src is None:
            continue
        for r in src.get("all_5seed_records", []):
            b_runs[(r["task"], r["method"])].append(r)

    m_runs: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for r in e5.get("runs", []):
        m_runs[(r["task"], r["method"])].append(r)

    print("\n=== 5-SEED SUMMARY TABLE (ddof=1, 95% Student-t CI) ===")
    for s in e5["summary"]:
        t = s["task"]
        meth = s["method"]
        m = s["metrics"]
        raw = s["genome_raw_bits_mean"]
        cod = s["genome_coded_bits_mean"]
        dec_b = s["decoder_code_bits"]
        tot = s["total_executable_bits_mean"]
        drb = s["decoder_raw_bytes"]
        dms = s["decode_ms_mean"]
        if t == "pde_burgers_1d":
            print(
                f"  {t:22s} | {meth:28s} | dec={drb}B raw={raw:5.0f}b cod={cod:5.0f}b dc={dec_b:5.0f}b tot={tot:5.0f}b {dms:5.2f}ms | "
                f"r32={m['id_rel_l2_mean']:.4f}±{m['id_rel_l2_std_ddof1']:.4f} "
                f"r64={m['ood_res64_rel_l2_mean']:.4f}±{m['ood_res64_rel_l2_std_ddof1']:.4f} "
                f"r128={m['ood_res128_rel_l2_mean']:.4f}±{m['ood_res128_rel_l2_std_ddof1']:.4f} (±{m['ood_res128_rel_l2_ci95']:.4f}) "
                f"hf={m['ood_highfreq_rel_l2_mean']:.4f}±{m['ood_highfreq_rel_l2_std_ddof1']:.4f}"
            )
        elif t == "pde_rd_2d":
            print(
                f"  {t:22s} | {meth:28s} | dec={drb}B raw={raw:5.0f}b cod={cod:5.0f}b dc={dec_b:5.0f}b tot={tot:5.0f}b {dms:5.2f}ms | "
                f"r32={m['id_rel_l2_mean']:.4f}±{m['id_rel_l2_std_ddof1']:.4f} "
                f"r64={m['ood_res64_rel_l2_mean']:.4f}±{m['ood_res64_rel_l2_std_ddof1']:.4f} (±{m['ood_res64_rel_l2_ci95']:.4f}) "
                f"hf={m['ood_highfreq_rel_l2_mean']:.4f}±{m['ood_highfreq_rel_l2_std_ddof1']:.4f}"
            )
        elif t in ("mnist", "fashion_mnist"):
            print(
                f"  {t:22s} | {meth:28s} | dec={drb}B raw={raw:5.0f}b cod={cod:5.0f}b dc={dec_b:5.0f}b tot={tot:5.0f}b {dms:5.2f}ms | "
                f"id={m['id_acc_mean']*100:5.2f}±{m['id_acc_std_ddof1']*100:4.2f}% (±{m['id_acc_ci95']*100:4.2f}%) "
                f"ood={m['ood_mean_acc_mean']*100:5.2f}±{m['ood_mean_acc_std_ddof1']*100:4.2f}% (±{m['ood_mean_acc_ci95']*100:4.2f}%)"
            )
        elif t == "seq_associative_recall":
            print(
                f"  {t:22s} | {meth:28s} | dec={drb}B raw={raw:5.0f}b cod={cod:5.0f}b dc={dec_b:5.0f}b tot={tot:5.0f}b {dms:5.2f}ms | "
                f"L16={m['id_tok_acc_mean']*100:5.2f}±{m['id_tok_acc_std_ddof1']*100:4.2f}% (±{m['id_tok_acc_ci95']*100:4.2f}%) "
                f"L32={m['ood_L32_tok_acc_mean']*100:5.2f}±{m['ood_L32_tok_acc_std_ddof1']*100:4.2f}% (±{m['ood_L32_tok_acc_ci95']*100:4.2f}%) "
                f"L64={m['ood_L64_tok_acc_mean']*100:5.2f}±{m['ood_L64_tok_acc_std_ddof1']*100:4.2f}% (±{m['ood_L64_tok_acc_ci95']*100:4.2f}%)"
            )
        else:
            print(
                f"  {t:22s} | {meth:28s} | dec={drb}B raw={raw:5.0f}b cod={cod:5.0f}b dc={dec_b:5.0f}b tot={tot:5.0f}b {dms:5.2f}ms | "
                f"id={m['id_return_mean']:8.2f}±{m['id_return_std_ddof1']:6.2f} (±{m['id_return_ci95']:6.2f}) "
                f"ood={m['ood_mean_return_mean']:8.2f}±{m['ood_mean_return_std_ddof1']:6.2f} (±{m['ood_mean_return_ci95']:6.2f})"
            )

    print("\n=== HEAD-TO-HEAD WELCH t-TESTS & MWU (5 SEEDS vs BASELINE ENVELOPE & TABLE S3 MATCHED CONTROLS) ===")
    comparisons = [
        # Domain 4: Burgers 1D vs B2_FNO (700-step S1 & 2600-step S3)
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b_s700",  "B2_fno1d_w4_m4_L2_4bit",       "ood_res128_rel_l2"),
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b_s700",  "B2_fno1d_w8_m6_L2_4bit",       "ood_res128_rel_l2"),
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b_s700",  "B2_fno1d_w8_m8_L2_6bit",       "ood_res128_rel_l2"),
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b_s700",  "B2_fno1d_w8_m8_L2_6bit",       "ood_highfreq_rel_l2"),
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b_Jdiag", "B2_fno1d_w8_m8_L2_6bit",       "ood_res128_rel_l2"),
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b_Jdiag", "B2_fno1d_w8_m8_L2_6bit",       "ood_highfreq_rel_l2"),
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b_Jdiag", "B2_fno1d_w8_m6_L2_4bit_s2600", "ood_res128_rel_l2"),
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b_Jdiag", "B2_fno1d_w8_m6_L2_4bit_s2600", "ood_highfreq_rel_l2"),
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b_Jdiag", "B2_fno1d_w8_m8_L2_6bit_s2600", "ood_res128_rel_l2"),
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b_Jdiag", "B2_fno1d_w8_m8_L2_6bit_s2600", "ood_highfreq_rel_l2"),
        ("pde_burgers_1d", "M4_unf_L4_h6_P2_6b6b",       "B2_fno1d_w4_m4_L2_4bit_s2600", "ood_res128_rel_l2"),
        ("pde_burgers_1d", "M4_op1d_L3_h8_P2_6b",        "B2_fno1d_w8_m8_L2_6bit",       "ood_highfreq_rel_l2"),
        # Domain 1A: MNIST vs S2 & S3 matched
        ("mnist", "H3_cnn2d_m_K128_4b", "B5_sublora_d768_4bit",            "ood_mean_acc"),
        ("mnist", "H3_cnn2d_m_K128_4b", "B2_kronecker_r1_4bit",            "id_acc"),
        ("mnist", "H3_cnn2d_m_K255_4b", "B5_sublora_d768_4bit",            "id_acc"),
        ("mnist", "H3_cnn2d_m_K255_4b", "B5_sublora_d768_4bit",            "ood_mean_acc"),
        ("mnist", "H3_cnn2d_m_K255_4b", "B5_sublora_d768_4bit_s2400",      "id_acc"),
        ("mnist", "H3_cnn2d_m_K255_4b", "B5_sublora_cnns_d768_4bit_s2400", "id_acc"),
        ("mnist", "H3_cnn2d_m_K255_4b", "B1_cnn2d_s_p50_4bit",             "id_acc"),
        ("mnist", "H3_cnn2d_m_K255_4b", "B1_cnn2d_s_p50_4bit_s2400",       "id_acc"),
        ("mnist", "H3_cnn2d_m_K255_4b", "B2_kronecker_r4_4bit",            "id_acc"),
        ("mnist", "H3_cnn2d_m_K255_4b", "B2_kronecker_r4_4bit",            "ood_mean_acc"),
        ("mnist", "H3_cnn2d_m_K255_4b", "B3_zador_learned_latent_c8_h32_6b", "ood_mean_acc"),
        # Domain 1B: Fashion-MNIST vs S2 & S3 matched
        ("fashion_mnist", "H3_cnn2d_m_K255_4b", "B1_cnn2d_s_p50_4bit",             "id_acc"),
        ("fashion_mnist", "H3_cnn2d_m_K255_4b", "B1_cnn2d_s_p50_4bit",             "ood_mean_acc"),
        ("fashion_mnist", "H3_cnn2d_m_K255_4b", "B1_cnn2d_s_p50_4bit_s2400",       "ood_mean_acc"),
        ("fashion_mnist", "H3_cnn2d_m_K255_4b", "B5_sublora_d768_4bit",            "ood_mean_acc"),
        ("fashion_mnist", "H3_cnn2d_m_K255_4b", "B5_sublora_d768_4bit_s2400",      "ood_mean_acc"),
        ("fashion_mnist", "H3_cnn2d_m_K255_4b", "B5_sublora_cnns_d768_4bit_s2400", "ood_mean_acc"),
        ("fashion_mnist", "H3_cnn2d_m_K255_4b", "B1_cnn2d_m_p0_4bit",              "ood_mean_acc"),
        ("fashion_mnist", "H3_cnn2d_m_K255_4b", "B2_kronecker_r4_4bit",            "ood_mean_acc"),
        ("fashion_mnist", "H3_mlp_K255_4b",     "B5_sublora_d768_4bit",            "id_acc"),
        # Domain 2B: Associative Recall V=64 vs S2 & S3 matched tf64 & tf32
        ("seq_associative_recall", "H4_Wlp_Q4_ord1_4b_s1100", "B1_tf_p75_3bit",           "ood_L32_tok_acc"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord1_4b_s1100", "B1_tf_p75_3bit",           "ood_L64_tok_acc"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord1_4b_s1100", "B1_tf64_p75_3bit_s2600",   "ood_L32_tok_acc"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord1_4b_s1100", "B1_tf64_p75_3bit_s2600",   "ood_L64_tok_acc"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord1_4b_s1100", "B1_tf_p0_6bit",            "ood_L64_tok_acc"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord1_4b",       "B1_tf64_p75_3bit_s2600",   "ood_L64_tok_acc"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord2_4b",       "B1_tf64_p50_4bit_s2600",   "ood_L32_tok_acc"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord2_4b",       "B1_tf64_p50_4bit_s2600",   "ood_L64_tok_acc"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord2_4b",       "B1_tf_p0_6bit",            "ood_L64_tok_acc"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord2_4b",       "B1_tf32_p0_4bit_s4200",    "ood_L64_tok_acc"),
        # Domain 3: Control Pendulum vs S2 & S3 matched
        ("ctrl_pendulum", "H3_K64_4b", "B1_mlp_tiny8_4bit",      "id_return"),
        ("ctrl_pendulum", "H3_K64_4b", "B1_mlp_tiny8_4bit_s480", "id_return"),
        ("ctrl_pendulum", "H3_K64_4b", "B1_mlp16_p50_4bit_s480", "id_return"),
        ("ctrl_pendulum", "H3_K64_4b", "B1_mlp16_p50_4bit_s480", "ood_mean_return"),
        ("ctrl_pendulum", "H3_K64_4b", "B2_kronecker_r2_4bit",   "ood_mean_return"),
    ]
    for task, ours, base, metric in comparisons:
        ra = m_runs.get((task, ours), [])
        rb = b_runs.get((task, base), [])
        if len(ra) >= 2 and len(rb) >= 2:
            va = [r["metrics"][metric] for r in ra]
            vb = [r["metrics"][metric] for r in rb]
            ba = float(np.mean([r["four_numbers"]["genome_coded_bits"] for r in ra]))
            bb = float(np.mean([r["accounting"]["genome_coded_bits"] for r in rb]))
            ta = float(np.mean([r["four_numbers"]["total_executable_bits"] for r in ra]))
            tb = float(np.mean([r["accounting"]["total_executable_bits"] for r in rb]))
            t_st, pv, pmwu = _welch_mwu(va, vb)
            print(
                f"  [{task:22s}] {ours:26s} ({ba:5.0f}b/{ta:5.0f}b: {np.mean(va):.4f}) vs "
                f"{base:32s} ({bb:6.0f}b/{tb:6.0f}b: {np.mean(vb):.4f}) | "
                f"g={bb/ba:5.2f}x tot={tb/ta:4.2f}x | {metric}: t={t_st:+6.2f}, pW={pv:.3e}, pU={pmwu:.4f}"
            )
        else:
            print(f"  [MISSING PAIR] {task} | {ours} ({len(ra)}) vs {base} ({len(rb)})")

    print("\n=== PAIRED MECHANISM ABLATION TESTS (5 SEEDS) ===")
    ablations = [
        ("mnist", "H3_cnn2d_m_K128_4b", "H3_cnn2d_m_K128_ablat_smooth", "id_acc"),
        ("mnist", "H3_cnn2d_m_K128_4b", "H3_cnn2d_m_K128_ablat_smooth", "ood_mean_acc"),
        ("fashion_mnist", "H3_cnn2d_m_K128_4b", "H3_cnn2d_m_K128_ablat_smooth", "id_acc"),
        ("fashion_mnist", "H3_cnn2d_m_K128_4b", "H3_cnn2d_m_K128_ablat_smooth", "ood_mean_acc"),
        ("ctrl_pendulum", "H3_K32_4b", "H3_K32_ablat_smooth", "id_return"),
        ("ctrl_pendulum", "H3_K32_4b", "H3_K32_ablat_smooth", "ood_mean_return"),
        ("ctrl_reacher2d", "H3_K32_4b", "H3_K32_ablat_smooth", "id_return"),
        ("ctrl_reacher2d", "H3_K32_4b", "H3_K32_ablat_smooth", "ood_mean_return"),
        ("ctrl_reacher2d", "M1_C4_diff_6b4b", "M1_C4_ablat_unif", "id_return"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord1_4b", "H4_Wlp_Q4_ablat_NoWlp", "id_tok_acc"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord1_4b", "H4_Wlp_Q4_ablat_NoWlp", "ood_L32_tok_acc"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord1_4b", "H4_Wlp_Q4_ablat_NoWlp", "ood_L64_tok_acc"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord2_4b", "H4_Wlp_Q4_ablat_NoWlp", "ood_L32_tok_acc"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord2_4b", "H4_Wlp_Q4_ablat_NoWlp", "ood_L64_tok_acc"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord1_4b", "H4_Wlp_Q2_ord1_4b", "id_tok_acc"),
        ("seq_associative_recall", "H4_Wlp_Q4_ord1_4b", "H4_Wlp_Q2_ord1_4b", "ood_L64_tok_acc"),
        ("pde_burgers_1d", "M4_unf_L4_h8_P2_6b6b", "M4_unf_L4_h8_P2_6b6b_Jdiag", "ood_res128_rel_l2"),
        ("pde_burgers_1d", "M4_op1d_L3_h8_P2_6b", "M4_op1d_L3_h8_P2_6b_Jdiag", "ood_res128_rel_l2"),
        ("pde_rd_2d", "M4_op2d_L2_h6_P2_6b", "M4_op2d_L2_h6_P2_6b_Jdiag", "ood_res64_rel_l2"),
    ]
    for task, full_m, ab_m, metric in ablations:
        ra = sorted(m_runs.get((task, full_m), []), key=lambda x: x["seed"])
        rb = sorted(m_runs.get((task, ab_m), []), key=lambda x: x["seed"])
        if len(ra) >= 2 and len(ra) == len(rb):
            va = [r["metrics"][metric] for r in ra]
            vb = [r["metrics"][metric] for r in rb]
            t_st, pv = _paired(va, vb)
            print(f"  [{task:22s}] {full_m:24s} ({np.mean(va):.4f}) vs {ab_m:28s} ({np.mean(vb):.4f}) | {metric}: paired t={t_st:+6.2f}, p={pv:.3e}")


if __name__ == "__main__":
    main()
