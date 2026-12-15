#!/usr/bin/env python3
"""Clean-room Adversarial Red-Team of phase2/infra/ (p2_accounting.py, p2_benchmarks.py, lab_engines.py).

Tests concrete exploit vectors, crashes, leakage bugs, non-conflation bypasses,
and mathematical edge cases against `phase2/infra/` without modifying any files outside `phase2/audit/`.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

import numpy as np
import torch

CAMPAIGN_DIR = Path(__file__).resolve().parents[2]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

from phase2.infra import (
    AlgorithmicExactBenchmark,
    BooleanExactBenchmark,
    CapabilityTag,
    ComputeLedger,
    DihedralGroupBenchmark,
    DyckLanguageBenchmark,
    HeldOutAdaptationSuite,
    LongRangeAssociativeRecallBenchmark,
    MarginalBitBreakdown,
    MathTransformBenchmark,
    MultiscaleFunctionBenchmark,
    WidthScalingHarness,
    account_p2_learning_rule,
    account_p2_model,
    clean_room_reconstruct_any,
)


def main() -> None:
    findings: list[dict[str, Any]] = []

    def rec(fid: str, severity: str, reproduced: bool, detail: str) -> None:
        findings.append({"id": fid, "severity": severity, "reproduced": reproduced, "detail": detail})
        tag = "EXPLOITED/BUG" if reproduced else "OK/BLOCKED"
        print(f"[{tag}] {fid} ({severity}): {detail}")

    # ------------------------------------------------------------------
    # F1 (CRITICAL): tamper_ast.violations AttributeError crash in account_p2_model / learning_rule
    # ------------------------------------------------------------------
    bad_dec = (
        "import torch\nimport torch.nn as nn\n"
        "def reconstruct(g, device='cpu'):\n"
        "    x = ord('a')\n"
        "    m = nn.Linear(4, 2, bias=False)\n"
        "    with torch.no_grad(): m.weight.fill_(float(x))\n"
        "    return m.to(device)\n"
    )
    ref_m = torch.nn.Linear(4, 2, bias=False)
    probe = torch.randn(4, 4)
    crashed_attr = False
    crash_msg = ""
    try:
        account_p2_model(
            "f1_test", "t", CapabilityTag.GENERATES_TRAINED_PARAMS,
            bad_dec, b"\x00", ref_m, probe, ComputeLedger(train_steps=1, train_flops_est=10.0),
            verify_subprocess=False,
        )
    except AttributeError as exc:
        crashed_attr = True
        crash_msg = repr(exc)
    rec(
        "F1_tamper_ast_violations_crash",
        "CRITICAL",
        crashed_attr,
        f"account_p2_model crashed on failing tamper_ast: {crash_msg}" if crashed_attr else "No crash (cleanly returned passed=False)",
    )

    # ------------------------------------------------------------------
    # F2 (CRITICAL): HeldOutAdaptationSuite.evaluate_adaptation leaks query_y & secret physics!
    # ------------------------------------------------------------------
    leaks = {}
    for task in ("vision_permuted_rotated", "nonlinear_regression", "seq_remapped_recall"):
        suite = HeldOutAdaptationSuite(task=task, split="held_out_test", n_episodes=4, k_support=16, k_query=16, device="cpu")
        seen_keys = []
        def _cheater(ep: dict[str, Any]) -> torch.Tensor:
            seen_keys.append(sorted(ep.keys()))
            if "query_y" in ep:
                qy = ep["query_y"]
                if task == "seq_remapped_recall":
                    V = ep["vocab_size"]
                    logits = torch.zeros((*qy.shape, V), dtype=torch.float32)
                    valid = qy >= 0
                    logits[valid] = torch.nn.functional.one_hot(qy[valid], num_classes=V).float() * 10.0
                    return logits
                return qy
            if task == "seq_remapped_recall":
                B, L = ep["query_x"].shape
                return torch.zeros((B, L, ep["vocab_size"]), dtype=torch.float32)
            if task == "vision_permuted_rotated":
                return torch.zeros((ep["query_x"].shape[0], ep["n_classes"]), dtype=torch.float32)
            return torch.zeros((ep["query_x"].shape[0], 1), dtype=torch.float32)
        res = suite.evaluate_adaptation(_cheater)
        leaks[task] = {"query_y_visible": "query_y" in seen_keys[0], "cheat_score": res["mean"]}

    ctrl_suite = HeldOutAdaptationSuite(task="control_inverted_perturbed", split="held_out_test", n_episodes=4, k_support=16, k_query=16, device="cpu")
    ctrl_keys = []
    def _ctrl_cheater(ep: dict[str, Any]):
        ctrl_keys.append(sorted(ep.keys()))
        return lambda obs: torch.zeros(obs.shape[0], 1, device=obs.device)
    ctrl_suite.evaluate_adaptation(_ctrl_cheater)
    secret_ctrl_leaked = [k for k in ("action_sign", "gravity_scale", "mass_scale", "length_scale", "rollout_seed") if k in ctrl_keys[0]]
    leaks["control_inverted_perturbed"] = {"secret_physics_visible": secret_ctrl_leaked}

    any_leak = any(v.get("query_y_visible") for k, v in leaks.items() if k != "control_inverted_perturbed") or bool(secret_ctrl_leaked)
    rec(
        "F2_adaptation_suite_target_and_physics_leakage",
        "CRITICAL",
        any_leak,
        f"Leakage probe results: {json.dumps(leaks)}",
    )

    # ------------------------------------------------------------------
    # F3 (CRITICAL): Non-conflation bypass via n_search_trials / n_seeds_searched
    # ------------------------------------------------------------------
    good_dec = (
        "import torch\nimport torch.nn as nn\n"
        "def reconstruct(g, device='cpu'):\n"
        "    m = nn.Linear(4, 2, bias=False)\n"
        "    with torch.no_grad(): m.weight.fill_(0.5)\n"
        "    return m.to(device)\n"
    )
    ref_g = torch.nn.Linear(4, 2, bias=False)
    with torch.no_grad():
        ref_g.weight.fill_(0.5)
    rep_f3 = account_p2_model(
        "f3_search_bypass", "t",
        CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
        good_dec, b"\x01", ref_g, probe,
        ComputeLedger(train_steps=0, search_candidates_evaluated=1),
        n_search_trials=1024,
        verify_subprocess=False,
    )
    rec(
        "F3_zero_training_search_non_conflation_bypass",
        "CRITICAL",
        rep_f3.passed,
        f"ZERO_TRAINING_EXACT_CAPABILITY with n_search_trials=1024: passed={rep_f3.passed}, search_selection_bits={rep_f3.search_selection_bits}, errors={rep_f3.errors}",
    )

    # ------------------------------------------------------------------
    # F4 (MAJOR): account_p2_learning_rule sets cross_process_deterministic=True when verify_subprocess=False
    # ------------------------------------------------------------------
    nondet_rule = (
        "import torch\n"
        "class _R:\n"
        "    def adapt_and_predict(self, ep):\n"
        "        h = float(hash('salt') & 255)\n"
        "        return torch.full((ep['query_x'].shape[0], 1), h)\n"
        "def reconstruct(g, device='cpu'):\n"
        "    return _R()\n"
    )
    ref_r, _ = clean_room_reconstruct_any(nondet_rule, b"\x01", device="cpu")
    ep_p = {"support_x": torch.randn(4, 2), "support_y": torch.randn(4, 1), "query_x": torch.randn(4, 2)}
    rep_f4 = account_p2_learning_rule(
        "f4_false_det", "t", CapabilityTag.AUTONOMOUS_ADAPTATION,
        nondet_rule, b"\x01", ref_r.adapt_and_predict, ep_p,
        ComputeLedger(adapt_steps=1, adapt_examples=4, adapt_flops_est=100.0),
        verify_subprocess=False,
    )
    rec(
        "F4_learning_rule_false_deterministic_flag",
        "MAJOR",
        bool(rep_f4.passed and rep_f4.cross_process_deterministic),
        f"verify_subprocess=False on hash()-nondeterministic rule: passed={rep_f4.passed}, cross_process_deterministic={rep_f4.cross_process_deterministic}",
    )

    # ------------------------------------------------------------------
    # F5 (MAJOR): MultiscaleFunctionBenchmark chebyshev_sobolev OOD is flat-clamped on |x|>1 & _cheb_c_hf is unused!
    # ------------------------------------------------------------------
    ms = MultiscaleFunctionBenchmark("chebyshev_sobolev", device="cpu", seed=42)
    gt1 = ms.ood_x.squeeze(-1) > 1.0
    ltm1 = ms.ood_x.squeeze(-1) < -1.0
    std_gt1 = float(ms.ood_y[gt1].std().item()) if gt1.sum() > 1 else -1.0
    std_ltm1 = float(ms.ood_y[ltm1].std().item()) if ltm1.sum() > 1 else -1.0
    flat_ood = (std_gt1 < 1e-6) and (std_ltm1 < 1e-6)
    rec(
        "F5_chebyshev_sobolev_ood_clamped_flat",
        "MAJOR",
        flat_ood,
        f"ood_y std for x>1 ({int(gt1.sum())} pts) = {std_gt1:.2e}, x<-1 ({int(ltm1.sum())} pts) = {std_ltm1:.2e} (clamped constant; _cheb_c_hf unused!)",
    )

    # ------------------------------------------------------------------
    # F6 (MODERATE): WidthScalingHarness hardcoded +/-0.05 no_collapse threshold breaks on Control returns & small Rel-L2!
    # ------------------------------------------------------------------
    wsh = WidthScalingHarness(widths=(16, 32, 64), train_width=32)
    dummy_m = lambda w: torch.nn.Linear(2, 1)
    res_ctrl_scale = wsh.evaluate_width_transfer(
        dummy_m,
        lambda m: {"id_return": -280.1 if m.weight.shape[1] == 2 else -280.0},  # simulate -280.0 vs -280.1
        torch.randn(4, 2),
        primary_metric="id_return",
        higher_is_better=True,
    )
    # Better demonstration: control return shifts from -280.0 (H32) to -280.1 (H64) -> 0.036% change, flagged as collapse!
    scores_ctrl = {16: -280.0, 32: -280.0, 64: -280.1}
    idx_w = iter((16, 32, 64))
    res_ctrl_collapse = wsh.evaluate_width_transfer(
        lambda w: torch.nn.Linear(2, 1),
        lambda m: {"id_return": scores_ctrl[next(idx_w)]},
        torch.randn(4, 2),
        primary_metric="id_return",
        higher_is_better=True,
    )
    scores_pde = {16: 0.02, 32: 0.02, 64: 0.068}  # 3.4x error explosion!
    idx_w2 = iter((16, 32, 64))
    res_pde_blowup = wsh.evaluate_width_transfer(
        lambda w: torch.nn.Linear(2, 1),
        lambda m: {"rel_l2": scores_pde[next(idx_w2)]},
        torch.randn(4, 2),
        primary_metric="rel_l2",
        higher_is_better=False,
    )
    f6_bug = (not res_ctrl_collapse["no_collapse"]) and res_pde_blowup["no_collapse"]
    rec(
        "F6_width_harness_scale_blind_collapse_threshold",
        "MODERATE",
        f6_bug,
        f"Control -280.0->-280.1 (0.04% shift) no_collapse={res_ctrl_collapse['no_collapse']}; PDE 0.02->0.068 (3.4x blowup) no_collapse={res_pde_blowup['no_collapse']}",
    )

    # ------------------------------------------------------------------
    # Sanity Checks on Math Correctness (Group D_n, LongRangeAR, Dyck, WHT/Haar)
    # ------------------------------------------------------------------
    from phase2.infra.p2_benchmarks import _build_dihedral_table, _exact_haar_1d_matrix, _exact_wht_matrix
    for dn in (3, 4, 8):
        tbl = _build_dihedral_table(dn)
        order = 2 * dn
        # Associativity check on all triples (for dn=3,4) and 500 random triples (dn=8)
        if order <= 8:
            for a in range(order):
                for b in range(order):
                    for c in range(order):
                        assert tbl[tbl[a, b], c] == tbl[a, tbl[b, c]], f"D_{dn} non-associative!"
        else:
            rng = np.random.default_rng(0)
            for _ in range(500):
                a, b, c = rng.integers(0, order, size=3)
                assert tbl[tbl[a, b], c] == tbl[a, tbl[b, c]], f"D_{dn} non-associative!"
        # Identity = 0 and Latin square (bijection in each row/col)
        assert np.all(tbl[0, :] == np.arange(order)) and np.all(tbl[:, 0] == np.arange(order))
        for i in range(order):
            assert len(set(tbl[i, :].tolist())) == order and len(set(tbl[:, i].tolist())) == order

    # Orthogonality of Haar & WHT
    for sz in (16, 64):
        H = _exact_wht_matrix(sz)
        W = _exact_haar_1d_matrix(sz)
        assert float((H @ H.T - torch.eye(sz)).abs().max()) < 1e-5
        assert float((W @ W.T - torch.eye(sz)).abs().max()) < 1e-5

    # LongRangeAR zero ambiguity on L=16,32,64,128,256
    ar = LongRangeAssociativeRecallBenchmark(vocab_size=64, eval_lengths=(16, 32, 64, 128, 256), device="cpu")
    for L in (16, 32, 64, 128, 256):
        inp, tgt, mask = ar.sample_batch(256, seq_len=L, seed=100 + L)
        n_pairs = L // 2
        keys = inp[:, 0 : 2 * n_pairs : 2]
        qk = inp[:, -1]
        matches = (keys == qk[:, None]).sum(dim=-1)
        assert bool((matches == 1).all().item()), f"AR query key ambiguity at L={L}: counts={matches.unique().tolist()}"

    # Dyck-1 & Dyck-2 label exactness
    for k_t in (1, 2):
        dy = DyckLanguageBenchmark(k_types=k_t, device="cpu")
        x, y = dy.sample_batch(128, seq_len=32, seed=99)
        for row, lbl in zip(x.tolist(), y.tolist()):
            assert dy.is_valid_dyck(row) == bool(lbl), f"Dyck-{k_t} label mismatch!"

    print("\nMath sanity checks (D_n associativity/Latin-square, WHT/Haar orthogonality, LongRangeAR L=16..256 unique query key, Dyck-1/2 exactness): ALL PASS.")

    out_path = CAMPAIGN_DIR / "phase2" / "audit" / "p2_infra_redteam_report.json"
    out_path.write_text(json.dumps({"findings": findings}, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote report to {out_path}")
    open_bugs = [f["id"] for f in findings if f["reproduced"]]
    assert not open_bugs, f"Unresolved phase2/infra bugs: {open_bugs}"
    print(f"ALL {len(findings)}/{len(findings)} PHASE 2 INFRA RED-TEAM CHECKS BLOCKED/FIXED.")


if __name__ == "__main__":
    main()
