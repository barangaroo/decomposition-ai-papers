#!/usr/bin/env python3
"""Live Clean-Room Verification Script for Phase 2 Stream 2 Round 2 Cross-Pollination (`round2_cross_pollination/`).

Performs LIVE checks on:
  1. Standalone decoders (`decoder_rope_period_p.py`, `decoder_pc_2unitary.py`):
     `<= 4,096 B` raw disk, dual-AST PASS, zero PRNG, live `GMDL02` `verify_subprocess=True` (`0` vs `42`)
     + CPU-vs-MPS numerical parity!
  2. Live Period-2, Period-3, Period-4 exact `100.00%` evaluation (`m = 8, 16, 32, 64` tuples) on BOTH CPU & MPS.
  3. Live `decoder_pc_2unitary.py` `torch.no_grad()` local PC adaptation step check (verifying `requires_grad=False`
     on ALL weights and nonzero weight update strictly without autograd!).
  4. Schema & statistical completeness checks on `r2_b1_period_p_resonance.json` and `r2_b2_2unitary_pc.json`.
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import math
import os
import struct
import sys
import time
from pathlib import Path
from typing import Any

os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"

R2_DIR = Path(__file__).resolve().parent
STREAM_DIR = R2_DIR.parent
CAMPAIGN_DIR = STREAM_DIR.parents[1]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
from scipy import stats
import torch
import torch.nn.functional as F

from harness.bit_accounting import audit_decoder_source
from harness.tasks import get_device
from phase2.infra.p2_accounting import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    account_p2_model,
)
from phase2.stream2_spectral_operator.round2_cross_pollination.exp_r2_b1_period_p_rope import (
    PeriodPAssociativeRecallBenchmark,
)
from verify.test_bit_accounting_tamper import audit_decoder_ast


def _load(name: str):
    p = R2_DIR / name
    src = p.read_text(encoding="utf-8")
    spec = importlib.util.spec_from_file_location(p.stem, str(p))
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, src, p.read_bytes()


def _check_stats(vals: list[float], recorded: dict[str, Any], label: str, tol: float = 2e-5) -> None:
    assert isinstance(vals, list) and len(vals) == 5, f"{label}: expected 5 raw samples, got {len(vals)}"
    assert all(isinstance(v, (int, float)) and math.isfinite(float(v)) for v in vals), f"{label}: non-finite raw values"
    a = np.asarray(vals, dtype=np.float64)
    mean = float(a.mean())
    std = float(a.std(ddof=1))
    ci95 = float(stats.t.ppf(0.975, df=len(a) - 1)) * std / math.sqrt(len(a))
    assert recorded["n"] == 5, f"{label}: recorded n={recorded['n']} != 5"
    assert abs(mean - float(recorded["mean"])) <= tol, f"{label}: mean mismatch {mean:.6f} vs {recorded['mean']}"
    assert abs(std - float(recorded["std"])) <= tol, f"{label}: std mismatch {std:.6f} vs {recorded['std']}"
    assert abs(ci95 - float(recorded["ci95_half"])) <= tol, f"{label}: ci95 mismatch {ci95:.6f} vs {recorded['ci95_half']}"


def _check_welch_mwu(
    av: list[float],
    bv: list[float],
    recorded: dict[str, Any],
    diff_key: str,
    scale: float,
    label: str,
) -> None:
    diff = (float(np.mean(av)) - float(np.mean(bv))) * scale
    _, pw = stats.ttest_ind(av, bv, equal_var=False)
    _, pu = stats.mannwhitneyu(av, bv, alternative="two-sided")
    assert abs(diff - float(recorded[diff_key])) <= (0.015 if scale == 100.0 else 2e-4), (
        f"{label}: {diff_key} mismatch {diff} vs {recorded[diff_key]}"
    )
    if recorded["welch_p"] is None:
        assert not math.isfinite(float(pw)), f"{label}: expected non-finite welch_p, got {pw}"
    else:
        assert abs(float(pw) - float(recorded["welch_p"])) <= 2e-6, (
            f"{label}: welch_p mismatch {pw:.7f} vs {recorded['welch_p']}"
        )
    assert abs(float(pu) - float(recorded["mwu_p"])) <= 2e-6, (
        f"{label}: mwu_p mismatch {pu:.7f} vs {recorded['mwu_p']}"
    )


def _verify_saved_r2_b1(path: Path) -> dict[str, Any]:
    assert path.exists(), f"Missing {path}"
    data = json.loads(path.read_text(encoding="utf-8"))
    assert isinstance(data, dict) and data.get("suite") == "phase2_round2_b1_period_p_rope_resonance", (
        "Invalid or empty r2_b1_period_p_resonance.json"
    )
    exact_recs = data["exact_zero_training_records"]
    assert isinstance(exact_recs, list) and len(exact_recs) == 6, (
        f"Expected 6 exact zero-training records, got {len(exact_recs)}"
    )
    seen_pairs: set[tuple[int, int]] = set()
    for rec in exact_recs:
        pair = (int(rec["period"]), int(rec["res_on"]))
        seen_pairs.add(pair)
        acc = rec["accounting"]
        assert acc["passed"] is True and acc["cross_process_deterministic"] is True
        assert acc["dual_ast_passed"] is True and acc["uses_prng_basis"] is False
        assert acc["marginal_genome_total_bits"] == 72
        assert acc["max_weight_abs_err"] == 0.0 and acc["max_forward_abs_err"] == 0.0
        if pair[1] == 1:
            for mk in ("id_tok_acc", "ood_m16_tok_acc", "ood_m32_tok_acc", "ood_m64_tok_acc"):
                assert float(rec["metrics"][mk]) == 1.0, f"Resonant exact record {pair} failed {mk}"
    assert seen_pairs == {(2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)}, f"Missing exact pairs: {seen_pairs}"

    runs = data["resonance_matrix_runs"]
    summary = data["resonance_matrix_summary"]
    expected_periods = ("period_2", "period_3", "period_4")
    expected_treats = ("StdRoPE", "w_2pi_2_pi", "w_2pi_3", "w_2pi_4_pi2")
    diag_map = {"period_2": "w_2pi_2_pi", "period_3": "w_2pi_3", "period_4": "w_2pi_4_pi2"}
    m_keys = ("id_tok_acc", "ood_m16_tok_acc", "ood_m32_tok_acc", "ood_m64_tok_acc")
    d_keys = ("l1_last_freq_energy_frac", "l0_last_freq_energy_frac")

    total_runs = 0
    for pk in expected_periods:
        assert pk in runs and pk in summary, f"Missing {pk}"
        for tk in expected_treats:
            rows = runs[pk][tk]
            assert isinstance(rows, list) and len(rows) == 5, f"{pk}/{tk}: expected 5 runs"
            assert [int(r["seed"]) for r in rows] == [0, 1, 2, 3, 4], f"{pk}/{tk}: seed mismatch"
            total_runs += len(rows)
            rec_sum = summary[pk]["treatments"][tk]
            for mk in m_keys:
                _check_stats([float(r["metrics"][mk]) for r in rows], rec_sum[mk], f"{pk}/{tk}/{mk}")
            for dk in d_keys:
                _check_stats([float(r["diagnostics"][dk]) for r in rows], rec_sum[dk], f"{pk}/{tk}/{dk}")
        std_rows = runs[pk]["StdRoPE"]
        for tk in expected_treats[1:]:
            t_rows = runs[pk][tk]
            for mk in m_keys:
                _check_welch_mwu(
                    [float(r["metrics"][mk]) for r in t_rows],
                    [float(r["metrics"][mk]) for r in std_rows],
                    summary[pk]["vs_std_welch_mwu"][tk][mk],
                    "lift_pp",
                    100.0,
                    f"{pk}/{tk}_vs_std/{mk}",
                )
        # Headline diagonal resonance checks
        diag_t = diag_map[pk]
        diag_sum = summary[pk]["treatments"][diag_t]
        assert diag_sum["id_tok_acc"]["mean"] == 1.0 and diag_sum["id_tok_acc"]["std"] == 0.0
        assert diag_sum["l1_last_freq_energy_frac"]["mean"] > 0.70
        diag_m16_cmp = summary[pk]["vs_std_welch_mwu"][diag_t]["ood_m16_tok_acc"]
        assert diag_m16_cmp["lift_pp"] > 15.0 and diag_m16_cmp["welch_p"] < 0.03 and diag_m16_cmp["mwu_p"] < 0.04

    assert total_runs == 60, f"Expected 60 trained runs, got {total_runs}"
    # Verify Period-4 destructive sub-harmonic trap (w=pi)
    p4_trap = summary["period_4"]["vs_std_welch_mwu"]["w_2pi_2_pi"]["id_tok_acc"]
    assert p4_trap["lift_pp"] < -60.0 and p4_trap["welch_p"] < 0.01 and p4_trap["mwu_p"] < 0.01
    assert summary["period_4"]["treatments"]["w_2pi_2_pi"]["l0_last_freq_energy_frac"]["mean"] > 0.80

    # Verify Period-2 m=32 off-diagonal w=pi/2 vs resonant w=pi exact values & non-significance
    p2_m32_pi2 = [float(r["metrics"]["ood_m32_tok_acc"]) for r in runs["period_2"]["w_2pi_4_pi2"]]
    p2_m32_pi = [float(r["metrics"]["ood_m32_tok_acc"]) for r in runs["period_2"]["w_2pi_2_pi"]]
    _, p2_m32_pw = stats.ttest_ind(p2_m32_pi2, p2_m32_pi, equal_var=False)
    _, p2_m32_pu = stats.mannwhitneyu(p2_m32_pi2, p2_m32_pi, alternative="two-sided")
    assert abs(float(np.mean(p2_m32_pi2)) - 0.45195) < 1e-4 and abs(float(np.mean(p2_m32_pi)) - 0.34258) < 1e-4
    assert float(p2_m32_pw) > 0.10 and float(p2_m32_pu) > 0.10

    return {
        "exact_records": len(exact_recs),
        "trained_runs": total_runs,
        "comparisons_recomputed": 36,
        "p2_m32_pi2_vs_pi": {
            "w_pi2_mean": round(float(np.mean(p2_m32_pi2)), 5),
            "w_pi_mean": round(float(np.mean(p2_m32_pi)), 5),
            "welch_p": round(float(p2_m32_pw), 6),
            "mwu_p": round(float(p2_m32_pu), 6),
        },
    }


def _verify_saved_r2_b2(path: Path, pc_decoder_src: str) -> dict[str, Any]:
    assert path.exists(), f"Missing {path}"
    data = json.loads(path.read_text(encoding="utf-8"))
    assert isinstance(data, dict) and data.get("suite") == "phase2_round2_b2_2unitary_pc", (
        "Invalid or empty r2_b2_2unitary_pc.json"
    )
    # 1. Standalone decoder accounting & scope separation (Cauchy_W2m_Full ONLY, no Gabor inside decoder_pc_2unitary.py)
    acc = data["decoder_accounting"]
    assert acc["passed"] is True and acc["cross_process_deterministic"] is True
    assert acc["dual_ast_passed"] is True and acc["uses_prng_basis"] is False
    assert data["decoder_raw_bytes"] == 1855 <= 4096
    assert acc["marginal_genome_total_bits"] == 168 and acc["total_executable_bits"] == 9728
    assert "gabor" not in pc_decoder_src.lower(), "decoder_pc_2unitary.py must remain pure algebraic Cauchy_W2m_Full (no Gabor)"

    # 2. Float64 relaxation law across hid=64,128,256
    p1 = data["part1_float64_relaxation_law"]
    assert set(p1.keys()) == {"hid_64", "hid_128", "hid_256"}
    for hk, hvals in p1.items():
        for orth_fam in ("Cauchy_W2m", "Walsh_H", "DCT_Orth", "Hartley_Circ"):
            assert hvals[orth_fam]["kappa_Hs"] == 2.0, f"{hk}/{orth_fam}: kappa != 2.0"
            assert hvals[orth_fam]["rel_err_t20"] < 1e-9, f"{hk}/{orth_fam}: rel_err_t20 too high"
        assert hvals["Random_Gaussian"]["kappa_Hs"] > 2.5 and hvals["RegimeI_Smooth"]["kappa_Hs"] > 11.0

    # 3. 5-seed rotated & permuted Vision (90 runs = 2 datasets x [7 PC + 2 BP] x 5 episodes)
    p2 = data["part2_vision_5seed"]
    expected_pc = (
        "Cauchy_W2m_Full",
        "Walsh_H_Full",
        "DCT_Orth_Full",
        "Hybrid_GaborW1_2UnitaryW2",
        "Stream3_OrthGabor_DCTW2",
        "Random_Gaussian",
        "RegimeI_Smooth",
    )
    expected_bp = ("Ref_BP_SGD_2Unitary_lr060", "Ref_BP_SGD_Gabor2U_lr060")
    pc_flops_expected = 16_888_627_200
    bp_flops_expected = 15_708_979_200
    flops_overhead_pct = (pc_flops_expected / bp_flops_expected - 1.0) * 100.0
    assert abs(flops_overhead_pct - 7.509387) < 1e-4

    vision_runs = 0
    vision_cmps = 0
    for ds in ("mnist", "fashion_mnist"):
        dv = p2[ds]
        for fam in expected_pc:
            entry = dv["pc_families"][fam]
            eps = entry["episodes"]
            assert len(eps) == 5 and entry["adapt_flops_est"] == pc_flops_expected
            assert all(int(e["adapt_flops_est"]) == pc_flops_expected for e in eps), f"{ds}/{fam}: PC FLOPs mismatch"
            _check_stats([float(e["test_acc"]) for e in eps], entry["stats"], f"{ds}/PC/{fam}")
            vision_runs += len(eps)
        for fam in expected_bp:
            entry = dv["backprop_refs"][fam]
            eps = entry["episodes"]
            assert len(eps) == 5 and entry["adapt_flops_est"] == bp_flops_expected
            assert all(int(e["adapt_flops_est"]) == bp_flops_expected for e in eps), f"{ds}/{fam}: BP FLOPs mismatch"
            _check_stats([float(e["test_acc"]) for e in eps], entry["stats"], f"{ds}/BP/{fam}")
            vision_runs += len(eps)
        for a, b in (
            ("Cauchy_W2m_Full", "RegimeI_Smooth"),
            ("Cauchy_W2m_Full", "Walsh_H_Full"),
            ("Cauchy_W2m_Full", "DCT_Orth_Full"),
            ("Cauchy_W2m_Full", "Random_Gaussian"),
            ("Hybrid_GaborW1_2UnitaryW2", "Stream3_OrthGabor_DCTW2"),
        ):
            ck = f"{a}_vs_{b}"
            _check_welch_mwu(
                [float(e["test_acc"]) for e in dv["pc_families"][a]["episodes"]],
                [float(e["test_acc"]) for e in dv["pc_families"][b]["episodes"]],
                dv["comparisons"][ck],
                "diff_pp",
                100.0,
                f"{ds}/{ck}",
            )
            vision_cmps += 1
        # Verify Cauchy_W2m_Full (standalone decoder) vs Hybrid_GaborW1_2UnitaryW2 (experimental runner) separation
        c_mean = dv["pc_families"]["Cauchy_W2m_Full"]["stats"]["mean"]
        h_mean = dv["pc_families"]["Hybrid_GaborW1_2UnitaryW2"]["stats"]["mean"]
        assert h_mean > c_mean + 0.004, f"{ds}: expected Hybrid_GaborW1_2UnitaryW2 > Cauchy_W2m_Full"
        assert dv["comparisons"]["Cauchy_W2m_Full_vs_RegimeI_Smooth"]["welch_p"] < 0.001
        assert dv["comparisons"]["Cauchy_W2m_Full_vs_RegimeI_Smooth"]["mwu_p"] < 0.01
    assert vision_runs == 90 and vision_cmps == 10

    # 4. 5-seed nonlinear regression (50 runs = 2 dims x 5 families x 5 episodes)
    p3 = data["part3_regression_5seed"]
    reg_fams = ("Cauchy_W2m_Full", "Walsh_H_Full", "DCT_Orth_Full", "Random_Gaussian", "RegimeI_Smooth")
    reg_runs = 0
    reg_cmps = 0
    for dk in ("reg_4d", "reg_16d"):
        dv = p3[dk]
        for fam in reg_fams:
            entry = dv["pc_families"][fam]
            _check_stats([float(v) for v in entry["per_ep_r2"]], entry["r2"], f"{dk}/{fam}")
            reg_runs += len(entry["per_ep_r2"])
        for b in ("Walsh_H_Full", "DCT_Orth_Full", "Random_Gaussian", "RegimeI_Smooth"):
            ck = f"Cauchy_W2m_vs_{b}"
            _check_welch_mwu(
                [float(v) for v in dv["pc_families"]["Cauchy_W2m_Full"]["per_ep_r2"]],
                [float(v) for v in dv["pc_families"][b]["per_ep_r2"]],
                dv["comparisons"][ck],
                "delta_r2",
                1.0,
                f"{dk}/{ck}",
            )
            reg_cmps += 1
    assert reg_runs == 50 and reg_cmps == 8
    # Verify 4D binary-hypercube boundary & 16D recovery
    assert p3["reg_4d"]["pc_families"]["Random_Gaussian"]["r2"]["mean"] > p3["reg_4d"]["pc_families"]["Cauchy_W2m_Full"]["r2"]["mean"]
    assert p3["reg_16d"]["comparisons"]["Cauchy_W2m_vs_RegimeI_Smooth"]["delta_r2"] > 0.20
    assert p3["reg_16d"]["comparisons"]["Cauchy_W2m_vs_RegimeI_Smooth"]["welch_p"] < 0.005
    assert p3["reg_16d"]["comparisons"]["Cauchy_W2m_vs_RegimeI_Smooth"]["mwu_p"] < 0.01

    return {
        "vision_runs": vision_runs,
        "regression_runs": reg_runs,
        "comparisons_recomputed": vision_cmps + reg_cmps,
        "pc_adapt_flops_exact": pc_flops_expected,
        "bp_adapt_flops_exact": bp_flops_expected,
        "flops_overhead_pct": round(flops_overhead_pct, 2),
        "standalone_decoder_family": "Cauchy_W2m_Full",
        "experimental_hybrid_family": "Hybrid_GaborW1_2UnitaryW2",
    }


def main() -> None:
    t0 = time.perf_counter()
    dev = get_device("auto")
    report: dict[str, Any] = {"device": str(dev), "decoders": {}, "live_checks": []}

    # 1. Dual-AST & size audit on both Round 2 decoders
    for dn in ("decoder_rope_period_p.py", "decoder_pc_2unitary.py"):
        mod, src, raw = _load(dn)
        a1, a2 = audit_decoder_source(src), audit_decoder_ast(src)
        assert len(raw) <= 4096 and a1["passed"] and a2.passed, f"{dn} audit failed"
        report["decoders"][dn] = {
            "raw_bytes": len(raw),
            "decoder_code_bits": a1["decoder_code_bits"],
            "sha256": hashlib.sha256(raw).hexdigest(),
            "dual_ast_passed": True,
        }
        print(f"PASS [1/4] {dn:26s} | {len(raw):4d} B raw (<=4096) | {a1['decoder_code_bits']:5d} b coded | dual-AST PASS", flush=True)

    # 2. Live Period-2, Period-3, Period-4 exact GMDL02 + CPU/MPS replay
    mod_rp, src_rp, _ = _load("decoder_rope_period_p.py")
    zero_l = ComputeLedger(train_steps=0, train_flops_est=0, search_candidates_evaluated=1)
    for per in (2, 3, 4):
        bm_cpu = PeriodPAssociativeRecallBenchmark(per, vocab_size=64, train_tuples=8, eval_tuples=(8, 16, 32, 64), device=torch.device("cpu"))
        bm_dev = PeriodPAssociativeRecallBenchmark(per, vocab_size=64, train_tuples=8, eval_tuples=(8, 16, 32, 64), device=dev)
        gb = struct.pack("<2H5B", 64, 256, per, 1, 63, 15, 35)
        mc = mod_rp.reconstruct(gb, device="cpu")
        md = mod_rp.reconstruct(gb, device=dev)
        ev_c = bm_cpu.evaluate(mc, batch_size=256)
        ev_d = bm_dev.evaluate(md, batch_size=256)
        px, _, _ = bm_cpu.sample_batch(4, n_tuples=8, seed=0)
        yc, yd = mc(px), md(px.to(dev)).cpu()
        rel_err = float(((yc - yd).norm() / (yc.norm() + 1e-12)).item())
        rep = account_p2_model(
            method_name=f"LiveR2_Period{per}_Resonant", task_name=f"period{per}_ar_live",
            capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
            decoder_source=src_rp, genome_bytes=gb, reference_model=mc, probe_inputs=px,
            compute_ledger=zero_l,
            marginal_breakdown=MarginalBitBreakdown(architecture_bits=56, constants_bits=16),
            verify_subprocess=True,
        )
        assert rep.passed and rep.cross_process_deterministic
        assert all(v == 1.0 for v in ev_c.values()) and all(v == 1.0 for v in ev_d.values())
        assert rel_err < 1e-4
        report["live_checks"].append({"name": f"Period{per}_Resonant_CPU_MPS", "ev_cpu": ev_c, "ev_mps": ev_d, "rel_err": rel_err, "det": True})
        print(f"PASS [2/4] Live Period-{per} Resonant w=2pi/{per} | CPU=100% MPS=100% (m=8..64) | rel_err={rel_err:.2e} | det=True", flush=True)

    # 3. Live decoder_pc_2unitary.py GMDL02 + strict no-autograd local PC step verification
    mod_pc, src_pc, _ = _load("decoder_pc_2unitary.py")
    gb_pc = struct.pack("<3H3B6e", 784, 128, 10, 4, 19, 6, 2.2, 0.22, 1.5, 0.80, 0.60, 0.0005)
    mc_pc = mod_pc.reconstruct(gb_pc, device="cpu")
    md_pc = mod_pc.reconstruct(gb_pc, device=dev)
    assert all(not p.requires_grad for p in mc_pc.parameters()), "PC learner must have requires_grad=False!"
    xp = torch.randn(16, 784)
    mps_err_pc = float((mc_pc(xp) - md_pc(xp.to(dev)).cpu()).abs().max().item())
    rep_pc = account_p2_model(
        method_name="LiveR2_PC_2Unitary", task_name="pc_2unitary_live",
        capability=CapabilityTag.GENERATES_LEARNING_RULE,
        decoder_source=src_pc, genome_bytes=gb_pc, reference_model=mc_pc, probe_inputs=xp,
        compute_ledger=ComputeLedger(train_steps=0, train_flops_est=0, search_candidates_evaluated=1, adapt_steps=300, adapt_examples=38400, adapt_flops_est=1.689e10),
        marginal_breakdown=MarginalBitBreakdown(architecture_bits=72, constants_bits=96, lookup_table_bits=0),
        verify_subprocess=True,
    )
    assert rep_pc.passed and rep_pc.cross_process_deterministic and mps_err_pc < 1e-5
    w1_before = mc_pc.W1.clone()
    mc_pc.adapt_step(xp, F.one_hot(torch.arange(16) % 10, 10).float(), 1.0, cls=True)
    delta_w1 = float((mc_pc.W1 - w1_before).abs().max().item())
    assert delta_w1 > 1e-5, "PC adapt_step did not update W1!"
    report["live_checks"].append({"name": "PC_2Unitary_Rule_NoGrad", "cpu_mps_err": mps_err_pc, "delta_W1": delta_w1, "det": True})
    print(f"PASS [3/4] Live PC 2-Unitary Rule | requires_grad=False | delta_W1={delta_w1:.3e} | cpu_mps_err={mps_err_pc:.2e} | det=True", flush=True)

    # 4. Non-vacuous verification of saved Round 2 JSONs (counts, raw per-seed arrays, recomputed stats & p-values)
    b1_summary = _verify_saved_r2_b1(R2_DIR / "r2_b1_period_p_resonance.json")
    b2_summary = _verify_saved_r2_b2(R2_DIR / "r2_b2_2unitary_pc.json", src_pc)
    report["saved_json_audit"] = {"r2_b1": b1_summary, "r2_b2": b2_summary}
    print(
        f"PASS [4/4] r2_b1_period_p_resonance.json | {b1_summary['exact_records']} exact + {b1_summary['trained_runs']} trained runs | "
        f"{b1_summary['comparisons_recomputed']} Welch/MWU recomputed | p2 m32 w=pi/2={b1_summary['p2_m32_pi2_vs_pi']['w_pi2_mean']*100:.2f}% "
        f"vs w=pi={b1_summary['p2_m32_pi2_vs_pi']['w_pi_mean']*100:.2f}% (pW={b1_summary['p2_m32_pi2_vs_pi']['welch_p']:.4f})",
        flush=True,
    )
    print(
        f"PASS [4/4] r2_b2_2unitary_pc.json        | {b2_summary['vision_runs']} vision + {b2_summary['regression_runs']} regression runs | "
        f"{b2_summary['comparisons_recomputed']} Welch/MWU recomputed | PC FLOPs={b2_summary['pc_adapt_flops_exact']:,} "
        f"(+{b2_summary['flops_overhead_pct']:.2f}% vs BP {b2_summary['bp_adapt_flops_exact']:,}) | standalone=Cauchy_W2m_Full != Hybrid_GaborW1_2UnitaryW2",
        flush=True,
    )

    report["wall_sec"] = round(time.perf_counter() - t0, 2)
    report["overall_passed"] = True
    out_p = R2_DIR / "verify_round2_report.json"
    out_p.write_text(json.dumps(report, indent=2) + "\n")
    print(f"\nALL ROUND 2 STREAM 2 LIVE VERIFICATION CHECKS PASSED ({report['wall_sec']}s) -> {out_p}", flush=True)


if __name__ == "__main__":
    main()
