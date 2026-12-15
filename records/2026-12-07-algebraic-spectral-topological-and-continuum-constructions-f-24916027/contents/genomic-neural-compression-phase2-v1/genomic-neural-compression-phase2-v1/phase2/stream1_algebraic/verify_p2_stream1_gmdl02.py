"""Full Phase 2 GMDL02 + Benchmark + Counterexample-Fix verification of Stream 1.

Runs `decoder_algebraic_exact.py` under `phase2.infra.p2_accounting.account_p2_model`
(strict `CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY`, `ComputeLedger(train_steps=0)`,
dual AST anti-smuggling audit, `PYTHONHASHSEED=0` vs `42` clean-room subprocess replay)
and verifies:
  1. Stage 1A BooleanExactBenchmark: parity, majority, threshold_k (n = 8, 16, 32, 64, 256!)
     with live GMDL02 clean-room replay at BOTH n = 64 AND n = 256 (`uint16` encoding fix).
  2. Stage 1B Non-abelian solvable S_4 (official `load_group_task("s4")`: 576/576 exact)
     and Non-solvable S_5 (`120` elems, `14,400/14,400` exact + O(log T) binary-tree words).
  3. Universal k = 4 standard reversal R = (N / G_N^2) * (S_1 C(2)) D(-1) C(2) D(-1) across
     ALL N = 3..32 (odd, 0 mod 4, AND 2 mod 4: max_err < 1e-11).
  4. Theorem P2-3C all-pairs (4,032 pairs) RoPE horizon verification for BOTH:
     - non-uniform standard RoPE (exact +2 sin(Delta*(th_max-th_min)/4) spread bound, 0 viols),
     - shared slow RoPE key frequency (exact Delta_max = arccos(mu_C)/theta_key, 0 viols).
"""
from __future__ import annotations

import itertools
import json
import math
import os
import sys
from pathlib import Path

os.environ.setdefault("PYTORCH_ENABLE_MPS_FALLBACK", "0")

CAMPAIGN_DIR = Path(__file__).resolve().parents[2]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
import torch
import torch.nn.functional as F

from phase2.infra.p2_accounting import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    account_p2_model,
)
from phase2.infra.p2_benchmarks import BooleanExactBenchmark, load_group_task
from phase2.stream1_algebraic.decoder_algebraic_exact import reconstruct


DECODER_PATH = Path(__file__).resolve().parent / "decoder_algebraic_exact.py"
DECODER_SRC = DECODER_PATH.read_text()


def _pack_fam0(n: int, t0: int, count: int, alt: int) -> bytes:
    assert 0 <= n <= 65535 and 0 <= t0 <= 65535 and 0 <= count <= 65535
    return bytes([
        0,
        n & 0xFF, (n >> 8) & 0xFF,
        t0 & 0xFF, (t0 >> 8) & 0xFF,
        count & 0xFF, (count >> 8) & 0xFF,
        alt & 0xFF,
    ])


def _summarize(rep) -> dict:
    return {
        "passed": rep.passed,
        "dual_ast_passed": rep.dual_ast_passed,
        "cross_process_deterministic": rep.cross_process_deterministic,
        "shared_decoder_disk_bytes": DECODER_PATH.stat().st_size,
        "shared_decoder_code_bits": rep.shared_decoder_code_bits,
        "marginal_genome_raw_bits": rep.marginal_genome_raw_bits,
        "marginal_genome_total_bits": rep.marginal_genome_total_bits,
        "total_executable_bits": rep.total_executable_bits,
        "reference_param_count": rep.reference_param_count,
        "max_weight_abs_err": rep.max_weight_abs_err,
        "max_forward_abs_err": rep.max_forward_abs_err,
        "reconstruct_ms": rep.compute_ledger["reconstruct_ms"],
        "infer_ms": rep.compute_ledger["infer_ms"],
    }


def audit_and_eval_boolean() -> dict:
    print("=== [GMDL02] Stage 1A Exact Zero-Training Boolean Circuits (n=8..256) ===")
    results = {}
    for task in ("parity", "majority", "threshold_k"):
        bench = BooleanExactBenchmark(task=task, dims=(8, 16, 32, 64, 256), encoding="binary", device="cpu")
        task_res = {}
        for n in (8, 16, 32, 64, 256):
            if task == "parity":
                genome = _pack_fam0(n, 0, n, 1)
            elif task == "majority":
                t_maj = (n // 2) + 1
                genome = _pack_fam0(n, t_maj - 1, 2, 0)
            else:
                k = max(2, n // 4)
                genome = _pack_fam0(n, k - 1, 2, 0)

            model = reconstruct(genome)
            ev = bench.evaluate_dim(model, n)
            assert ev["exact_100pct"], f"Expected 100% on {task} n={n}, got {ev}"

            acct_summary = None
            if n in (64, 256):
                x_sample, _ = bench.sample_batch(32, n, seed=0)
                rep = account_p2_model(
                    method_name="stream1_algebraic_exact",
                    task_name=f"boolean_{task}_n{n}",
                    capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
                    decoder_source=DECODER_SRC,
                    genome_bytes=genome,
                    reference_model=model,
                    probe_inputs=x_sample,
                    compute_ledger=ComputeLedger(train_steps=0, search_candidates_evaluated=1),
                    marginal_breakdown=MarginalBitBreakdown(precision_bits=0, architecture_bits=64),
                    verify_subprocess=True,
                )
                assert rep.passed, f"GMDL02 audit failed on {task} n={n}: {rep.errors}"
                assert rep.cross_process_deterministic and rep.dual_ast_passed
                assert rep.max_weight_abs_err == 0.0 and rep.max_forward_abs_err == 0.0
                acct_summary = _summarize(rep)
            task_res[str(n)] = {"eval": ev, "gmdl02": acct_summary}
        s256 = task_res["256"]["gmdl02"]
        print(
            f"  {task:12s} (n=8,16,32,64,256): ALL 100.00% EXACT | params(n=256)={s256['reference_param_count']} | "
            f"marginal={s256['marginal_genome_total_bits']} b | decoder_code={s256['shared_decoder_code_bits']} b "
            f"({s256['shared_decoder_disk_bytes']} B) | GMDL02={s256['total_executable_bits']} b | det=True"
        )
        results[task] = task_res
    return results


def audit_and_eval_s4_and_s5() -> dict:
    print("\n=== [GMDL02] Stage 1B Exact Non-Abelian Solvable S_4 & Non-Solvable S_5 ===")
    results = {}

    # 1. Official S_4 benchmark (`load_group_task("s4")`)
    s4_task = load_group_task("s4", device="cpu", seed=42)
    genome_s4 = bytes([1, 4])
    model_s4 = reconstruct(genome_s4)
    with torch.no_grad():
        tr_acc = float((model_s4(s4_task.train_x).argmax(dim=-1) == s4_task.train_y).float().mean().item())
        va_acc = float((model_s4(s4_task.val_x).argmax(dim=-1) == s4_task.val_y).float().mean().item())
        te_acc = float((model_s4(s4_task.test_x).argmax(dim=-1) == s4_task.test_y).float().mean().item())
        all_x = torch.cat([s4_task.train_x, s4_task.val_x, s4_task.test_x], dim=0)
        all_y = torch.cat([s4_task.train_y, s4_task.val_y, s4_task.test_y], dim=0)
        all_logits = model_s4(all_x)
        correct_scores = all_logits.gather(1, all_y.unsqueeze(1)).squeeze(1)
        masked = all_logits.scatter(1, all_y.unsqueeze(1), -1e9)
        min_margin_s4 = float((correct_scores - masked.max(dim=1).values).min().item())
    assert tr_acc == 1.0 and va_acc == 1.0 and te_acc == 1.0
    assert abs(min_margin_s4 - 2.0) < 1e-6

    rep_s4 = account_p2_model(
        method_name="stream1_algebraic_exact",
        task_name="group_s4",
        capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
        decoder_source=DECODER_SRC,
        genome_bytes=genome_s4,
        reference_model=model_s4,
        probe_inputs=s4_task.test_x[:32],
        compute_ledger=ComputeLedger(train_steps=0, search_candidates_evaluated=1),
        marginal_breakdown=MarginalBitBreakdown(precision_bits=0, architecture_bits=16),
        verify_subprocess=True,
    )
    assert rep_s4.passed and rep_s4.cross_process_deterministic and rep_s4.dual_ast_passed
    assert rep_s4.max_weight_abs_err == 0.0 and rep_s4.max_forward_abs_err == 0.0
    results["s4_official"] = {
        "order": 24,
        "pairs": 576,
        "hidden_relus": 64,
        "train_acc": tr_acc,
        "val_acc": va_acc,
        "test_acc": te_acc,
        "exact_margin": min_margin_s4,
        "gmdl02": _summarize(rep_s4),
    }
    print(
        f"  S_4 (official load_group_task): train={tr_acc*100:.2f}%, val={va_acc*100:.2f}%, "
        f"test={te_acc*100:.2f}% (576/576), margin={min_margin_s4:.1f}, hid=64 ReLUs "
        f"({rep_s4.reference_param_count} params), marginal={rep_s4.marginal_genome_total_bits} b, "
        f"GMDL02={rep_s4.total_executable_bits} b, PASS!"
    )

    # 2. Adversarial Non-Solvable S_5 (120 elements, 14,400 pairs!)
    perms_s5 = list(itertools.permutations(range(5)))
    p2i_s5 = {p: idx for idx, p in enumerate(perms_s5)}
    order5 = len(perms_s5)
    assert order5 == 120
    genome_s5 = bytes([1, 5])
    model_s5 = reconstruct(genome_s5)

    aa, bb = np.meshgrid(np.arange(order5), np.arange(order5), indexing="ij")
    p_a = torch.from_numpy(aa.ravel()).long()
    p_b = torch.from_numpy(bb.ravel()).long()
    targets_s5 = torch.tensor(
        [p2i_s5[tuple(perms_s5[i][perms_s5[j][k]] for k in range(5))] for i in range(order5) for j in range(order5)],
        dtype=torch.long,
    )
    x_s5 = torch.cat([F.one_hot(p_a, order5).float(), F.one_hot(p_b, order5).float()], dim=-1)
    with torch.no_grad():
        logits_s5 = model_s5(x_s5)
        preds_s5 = logits_s5.argmax(dim=-1)
        acc_s5 = float((preds_s5 == targets_s5).float().mean().item())
        c_scores = logits_s5.gather(1, targets_s5.unsqueeze(1)).squeeze(1)
        m_scores = logits_s5.scatter(1, targets_s5.unsqueeze(1), -1e9).max(dim=1).values
        min_margin_s5 = float((c_scores - m_scores).min().item())
    assert acc_s5 == 1.0 and abs(min_margin_s5 - 2.0) < 1e-6

    rng = np.random.default_rng(2026)
    s5_tree_res = {}
    for word_len in (4, 8, 16, 32):
        n_words = 256
        words = rng.integers(0, order5, size=(n_words, word_len))
        gt = []
        for row in words:
            cur = perms_s5[int(row[0])]
            for idx in row[1:]:
                nxt = perms_s5[int(idx)]
                cur = tuple(cur[nxt[k]] for k in range(5))
            gt.append(p2i_s5[cur])
        gt_t = torch.tensor(gt, dtype=torch.long)

        cur_idx = torch.from_numpy(words).long()
        depth_steps = 0
        with torch.no_grad():
            while cur_idx.shape[1] > 1:
                left = cur_idx[:, 0::2]
                right = cur_idx[:, 1::2]
                bsz, m_pairs = left.shape
                pair_x = torch.cat(
                    [F.one_hot(left.reshape(-1), order5).float(), F.one_hot(right.reshape(-1), order5).float()],
                    dim=-1,
                )
                cur_idx = model_s5(pair_x).argmax(dim=-1).view(bsz, m_pairs)
                depth_steps += 1
        acc_tree = float((cur_idx.squeeze(1) == gt_t).float().mean().item())
        assert acc_tree == 1.0
        s5_tree_res[str(word_len)] = {"acc": acc_tree, "tree_depth": depth_steps}

    rep_s5 = account_p2_model(
        method_name="stream1_algebraic_exact",
        task_name="group_s5_nonsolvable",
        capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
        decoder_source=DECODER_SRC,
        genome_bytes=genome_s5,
        reference_model=model_s5,
        probe_inputs=x_s5[:32],
        compute_ledger=ComputeLedger(train_steps=0, search_candidates_evaluated=1),
        marginal_breakdown=MarginalBitBreakdown(precision_bits=0, architecture_bits=16),
        verify_subprocess=True,
    )
    assert rep_s5.passed and rep_s5.cross_process_deterministic and rep_s5.dual_ast_passed
    assert rep_s5.max_weight_abs_err == 0.0 and rep_s5.max_forward_abs_err == 0.0

    tbl5 = targets_s5.numpy().reshape(120, 120)
    comm5 = int(np.sum(tbl5 == tbl5.T))
    assert comm5 == 7 * 120

    results["s5_nonsolvable"] = {
        "order": 120,
        "pairs": 14400,
        "hidden_relus": 125,
        "pairwise_exact_acc": acc_s5,
        "exact_margin": min_margin_s5,
        "comm_pairs": comm5,
        "sym_ceiling": 0.5 * (1.0 + comm5 / 14400.0),
        "abelian_hom_ceiling": 1.0 / 60.0,
        "logT_binary_tree_word_problem": s5_tree_res,
        "gmdl02": _summarize(rep_s5),
    }
    print(
        f"  S_5 (NON-SOLVABLE, 120 elems, 14,400 pairs): pairwise={acc_s5*100:.2f}%, "
        f"margin={min_margin_s5:.1f}, hid=125 ReLUs ({rep_s5.reference_param_count} params), "
        f"logT-tree(T=4..32)=100.00%, marginal={rep_s5.marginal_genome_total_bits} b, "
        f"GMDL02={rep_s5.total_executable_bits} b, PASS!"
    )
    return results


def verify_counterexample_fixes() -> dict:
    print("\n=== [Fixes #1 & #2] Universal k=4 Reversal (N=3..32) & All-Pairs RoPE Horizon ===")
    max_r_err = 0.0
    for n in range(3, 33):
        j = np.arange(n)[:, None]
        k = np.arange(n)[None, :]
        F_n = np.exp(-2j * np.pi * j * k / n) / math.sqrt(n)
        Fh = F_n.conj().T
        idx = np.arange(n)
        R_std = np.zeros((n, n), dtype=np.complex128)
        for i in range(n):
            R_std[i, n - 1 - i] = 1.0
        S_up = np.roll(np.eye(n, dtype=np.complex128), -1, axis=0)
        q_N = (2.0 * math.pi * ((n + 1) // 2) / n) if (n % 2 == 1) else (math.pi / n)
        D = lambda t: np.diag(np.exp(-1j * q_N * t * (idx ** 2)))
        C = lambda s: Fh @ (np.exp(+1j * q_N * s * (idx ** 2))[:, None] * F_n)
        G_N = np.sum(np.exp(+1j * q_N * (idx ** 2)))
        gamma = n / (G_N * G_N)
        R_recon = gamma * (S_up @ C(2)) @ D(-1) @ C(2) @ D(-1)
        err = float(np.max(np.abs(R_recon - R_std)))
        assert err < 1e-11, f"R_std k=4 failed at N={n}: err={err}"
        max_r_err = max(max_r_err, err)
    print(f"  Universal R_std = (N/G_N^2)(S_1 C(2)) D(-1) C(2) D(-1) (N=3..32): max_err={max_r_err:.3e} PASS!")

    p = 11
    t_idx = np.arange(p)
    alltop = np.stack(
        [
            np.exp(2j * np.pi * ((t_idx ** 3 + a * (t_idx ** 2) + b * t_idx) % p) / p) / math.sqrt(p)
            for a in range(p)
            for b in range(p)
        ][:64],
        axis=0,
    )
    mu_c = 1.0 / math.sqrt(p)
    thetas = 10000.0 ** (-np.arange(32) / 32.0)
    key_thetas = thetas[21:32]
    th_max, th_min = float(np.max(key_thetas)), float(np.min(key_thetas))
    th_spread = th_max - th_min

    delta_nonunif_guar = 0
    for delta in range(0, 1001):
        lb = math.cos(delta * th_max)
        ub = mu_c + 2.0 * math.sin(delta * th_spread / 4.0)
        if lb > ub and delta * th_max < math.pi / 2:
            delta_nonunif_guar = delta
        M = np.real((alltop * np.exp(1j * delta * key_thetas)[None, :]) @ alltop.conj().T)
        diag_min = float(np.min(np.diag(M)))
        np.fill_diagonal(M, -1e9)
        off_max = float(np.max(M))
        assert diag_min >= lb - 1e-12 and off_max <= ub + 1e-12
        if delta <= delta_nonunif_guar:
            assert diag_min > off_max

    delta_shared_guar = int(math.floor(math.acos(mu_c) / th_max))
    for delta in range(0, delta_shared_guar + 1):
        M = np.real((alltop * np.exp(1j * delta * th_max)) @ alltop.conj().T)
        diag_min = float(np.min(np.diag(M)))
        np.fill_diagonal(M, -1e9)
        off_max = float(np.max(M))
        assert diag_min >= math.cos(delta * th_max) - 1e-12 and off_max <= mu_c + 1e-12
        assert diag_min > off_max

    print(
        f"  Theorem P2-3C all-pairs (4,032 pairs): non-uniform guar Delta={delta_nonunif_guar} (0 viols), "
        f"shared-freq guar Delta={delta_shared_guar} (exact {math.acos(mu_c)/th_max:.1f}, 0 viols) PASS!"
    )
    return {
        "universal_k4_reversal_N3_32_max_err": max_r_err,
        "rope_p2_3c_nonunif_guar_delta": delta_nonunif_guar,
        "rope_p2_3c_shared_guar_delta": delta_shared_guar,
        "rope_p2_3c_shared_exact_delta": math.acos(mu_c) / th_max,
        "rope_p2_3c_allpairs_violations": 0,
    }


def main():
    out = {
        "decoder_file": str(DECODER_PATH.name),
        "decoder_disk_bytes": DECODER_PATH.stat().st_size,
        "boolean": audit_and_eval_boolean(),
        "groups": audit_and_eval_s4_and_s5(),
        "counterexample_fixes": verify_counterexample_fixes(),
    }
    out_path = Path(__file__).parent / "p2_stream1_gmdl02_results.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nSaved updated GMDL02 audited Stream 1 results to {out_path}")


if __name__ == "__main__":
    main()
