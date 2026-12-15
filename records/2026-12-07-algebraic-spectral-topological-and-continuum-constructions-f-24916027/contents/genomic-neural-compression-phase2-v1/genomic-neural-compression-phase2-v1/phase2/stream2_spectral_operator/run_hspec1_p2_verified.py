#!/usr/bin/env python3
"""Phase 2 Stream 2 — Clean-Room GMDL02 Verified Suite for H-Spec-1 (ZERO_TRAINING_EXACT_CAPABILITY).

Verifies all three minimal standalone zero-training algebraic-spectral compilers:
  1. decoder_group_polar.py : Group-generator closure + 4-unit bilinear polarization
     (Z_31/67/113/251, D_4, D_8, Q_8, solvable S_4, AND non-solvable S_5 pairwise + O(log T) tree composition)
  2. decoder_char_relu.py   : Piecewise-linear Fourier/Walsh ReLU characters + exact 3-neuron ReLU RNN
     (Parity_n, Majority_n, Threshold_k, InnerProduct_n for n=8..64, AND arbitrary-length Dyck-1 L=16..256)
  3. decoder_rope_exact.py  : RoPE-commutant shift R(-1) + antipodal code (+ Nyquist omega=pi parity mode)
     (LongRangeAssociativeRecall V=64 L=16..256 AND SequenceAlgoBenchmark V=256 L=16..480)

Every record passes phase2.infra.p2_accounting.account_p2_model with:
  - capability = CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY
  - train_steps = 0, train_flops_est = 0, search_candidates_evaluated = 1, uses_prng_basis = False
  - dual-AST anti-smuggling audit + clean-room subprocess PYTHONHASHSEED=0 vs 42 determinism!
"""
from __future__ import annotations

import importlib.util
import json
import os
import struct
import sys
import time
from pathlib import Path
from typing import Any

os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"

STREAM_DIR = Path(__file__).resolve().parent
CAMPAIGN_DIR = STREAM_DIR.parents[1]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import torch
import torch.nn.functional as F

from harness.tasks import SequenceAlgoBenchmark, load_group_task
from phase2.infra.p2_accounting import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    account_p2_model,
)
from phase2.infra.p2_benchmarks import (
    BooleanExactBenchmark,
    DihedralGroupBenchmark,
    DyckLanguageBenchmark,
    LongRangeAssociativeRecallBenchmark,
)


def _load_mod(path: Path):
    spec = importlib.util.spec_from_file_location(path.stem, str(path))
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, path.read_text()


def _pack_ternary_mats(r: int, act_flag: int, mats: list[list[list[int]]]) -> bytes:
    out = bytearray(struct.pack("<4B", r, act_flag, 1, len(mats)))
    for M in mats:
        for row in M:
            for v in row:
                out.append(int(v) + 1)
    return bytes(out)


def _perm_mat(perm: list[int]) -> list[list[int]]:
    n = len(perm)
    M = [[0] * n for _ in range(n)]
    for j, i in enumerate(perm):
        M[i][j] = 1
    return M


def exact_rope_ceiling(L: int, V: int) -> float:
    m = max(2, L // 2)
    p = 1.0 - 1.0 / float(V - 2)
    return sum(p ** r for r in range(m)) / float(m)


@torch.no_grad()
def eval_s5_tree_word_composition(model: torch.nn.Module, R_s5: torch.Tensor, lengths: tuple[int, ...] = (4, 8, 16, 32, 64), n_trials: int = 256) -> dict[str, float]:
    """Verify O(log T)-depth binary-tree composition of the exact S_5 pairwise ReLU module.

    Directly honors Liu et al. (2023, arXiv:2210.10749v2) & Merrill-Sabharwal (2023):
    non-solvable S_5 iterated word problem is NC^1-complete (no O(1)-depth TC^0 circuit under TC^0 != NC^1),
    whereas O(log T) binary-tree / weight-tied application of our exact 432 b pairwise module is 100.00% exact!
    """
    G = int(R_s5.shape[0])
    # Precompute exact ground-truth Cayley table for R_s5
    a_i = torch.arange(G).repeat_interleave(G)
    b_i = torch.arange(G).repeat(G)
    tbl = torch.einsum("nij,cij->nc", torch.bmm(R_s5[a_i], R_s5[b_i]), R_s5).argmax(-1).view(G, G)
    rng = torch.Generator(device="cpu").manual_seed(2026)
    res: dict[str, float] = {}
    for T in lengths:
        words = torch.randint(0, G, (n_trials, T), generator=rng)
        # Exact ground-truth product g_0 * g_1 * ... * g_{T-1}
        gt = words[:, 0].clone()
        for t in range(1, T):
            gt = tbl[gt, words[:, t]]
        # O(log T)-depth binary-tree reduction using ONLY our compiled ReLU MLP!
        cur = words.clone()
        depth = 0
        while cur.shape[1] > 1:
            depth += 1
            left = cur[:, 0::2]
            right = cur[:, 1::2]
            B, M = left.shape
            x = torch.cat([F.one_hot(left.reshape(-1), G).float(), F.one_hot(right.reshape(-1), G).float()], dim=-1)
            cur = model(x).argmax(dim=-1).view(B, M)
        acc = float((cur[:, 0] == gt).float().mean().item())
        res[f"T{T}_depth{depth}_acc"] = round(acc, 6)
    return res


def main() -> None:
    t0 = time.perf_counter()
    mod_grp, src_grp = _load_mod(STREAM_DIR / "decoder_group_polar.py")
    mod_chr, src_chr = _load_mod(STREAM_DIR / "decoder_char_relu.py")
    mod_rpe, src_rpe = _load_mod(STREAM_DIR / "decoder_rope_exact.py")

    records: list[dict[str, Any]] = []
    zero_ledger = ComputeLedger(
        train_steps=0, train_flops_est=0, search_candidates_evaluated=1, train_wall_sec=0.0,
        adapt_steps=0, adapt_examples=0, adapt_flops_est=0, meta_train_steps=0, meta_train_flops_est=0,
    )

    # =========================================================================
    # 1. LAW 1A: Group-Generator Closure + Bilinear Polarization (Z_p, D_n, Q_8, S_4, S_5)
    # =========================================================================
    print("=== [P2-Verified] LAW 1A: Group-Generator Polarization Compiler ===")
    V_cube = torch.tensor([[1., 1., -1., -1.], [1., -1., 1., -1.], [1., -1., -1., 1.]])
    g_s4_1 = ((V_cube[:, [1, 0, 2, 3]] @ V_cube.T) / 4.0).round().int().tolist()
    g_s4_2 = ((V_cube[:, [1, 2, 3, 0]] @ V_cube.T) / 4.0).round().int().tolist()
    g_q8_1 = [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]
    g_q8_2 = [[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]]
    # Non-solvable S_5: 5x5 defining permutation rep generated by transposition (0,1) and 5-cycle (0,1,2,3,4)
    g_s5_1 = _perm_mat([1, 0, 2, 3, 4])
    g_s5_2 = _perm_mat([1, 2, 3, 4, 0])

    group_jobs = [
        ("group_z31", lambda: load_group_task("mod_add", order_param=31, device=torch.device("cpu")), struct.pack("<4B", 2, 0, 0, 31)),
        ("group_z67", lambda: load_group_task("mod_add", order_param=67, device=torch.device("cpu")), struct.pack("<4B", 2, 0, 0, 67)),
        ("group_z113", lambda: load_group_task("mod_add", order_param=113, device=torch.device("cpu")), struct.pack("<4B", 2, 0, 0, 113)),
        ("group_z251", lambda: load_group_task("mod_add", order_param=251, device=torch.device("cpu")), struct.pack("<4B", 2, 0, 0, 251)),
        ("group_d4", lambda: load_group_task("d4", order_param=4, device=torch.device("cpu")), struct.pack("<4B", 2, 2, 0, 4)),
        ("group_d8", lambda: DihedralGroupBenchmark(n=8, device=torch.device("cpu")), struct.pack("<4B", 2, 2, 0, 8)),
        ("group_s4_relu", lambda: load_group_task("s4", order_param=24, device=torch.device("cpu")), _pack_ternary_mats(3, 1 | 4, [g_s4_1, g_s4_2])),
        ("group_s4_gelu", lambda: load_group_task("s4", order_param=24, device=torch.device("cpu")), _pack_ternary_mats(3, 0 | 4, [g_s4_1, g_s4_2])),
    ]
    for name, loader, gb in group_jobs:
        grp = loader()
        ref = mod_grp.reconstruct(gb, device="cpu")
        ev = grp.evaluate(ref)
        with torch.no_grad():
            top2 = ref(grp.test_x).topk(2, dim=-1).values
            margin = float((top2[:, 0] - top2[:, 1]).min().item())
        rep = account_p2_model(
            method_name=f"HSpec1_GroupPolar_{name}",
            task_name=name,
            capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
            decoder_source=src_grp,
            genome_bytes=gb,
            reference_model=ref,
            probe_inputs=grp.test_x[:16],
            compute_ledger=zero_ledger,
            marginal_breakdown=MarginalBitBreakdown(architecture_bits=32, constants_bits=max(0, len(gb) * 8 - 32)),
            verify_subprocess=True,
        )
        assert rep.passed and ev["test_unseen_acc"] == 1.0, f"FAILED {name}: {ev} {rep.errors}"
        records.append({
            "law": "1A_GroupPolar", "task": name,
            "n_params": int(sum(p.numel() for p in ref.parameters())),
            "metrics": {**ev, "min_margin": round(margin, 5)},
            "accounting": rep.to_dict(),
        })
        print(
            f"  PASS {name:14s} | params={sum(p.numel() for p in ref.parameters()):7d} | marg={rep.marginal_genome_total_bits:3d} b | tot={rep.total_executable_bits:5d} b "
            f"| unseen={ev['test_unseen_acc']*100:6.2f}% margin={margin:.4f} | rec={rep.compute_ledger['reconstruct_ms']:.2f}ms"
        )

    # Canonical closure tests for Q_8 (order 8) AND non-solvable S_5 (order 120, 14,400 pairs + O(log T) tree composition!)
    for name, r, gens, run_tree in [
        ("group_q8_canonical", 4, [g_q8_1, g_q8_2], False),
        ("group_s5_nonsolvable", 5, [g_s5_1, g_s5_2], True),
    ]:
        gb = _pack_ternary_mats(r, 1, gens)
        ref = mod_grp.reconstruct(gb, device="cpu")
        ms = mod_grp._cl([torch.tensor(g, dtype=torch.float32) for g in gens], r)
        ms.sort(key=lambda M: tuple(M.round().int().flatten().tolist()))
        R_g = torch.stack(ms, 0)
        G = int(R_g.shape[0])
        a_i = torch.arange(G).repeat_interleave(G)
        b_i = torch.arange(G).repeat(G)
        y_g = torch.einsum("nij,cij->nc", torch.bmm(R_g[a_i], R_g[b_i]), R_g).argmax(-1)
        x_g = torch.cat([F.one_hot(a_i, G).float(), F.one_hot(b_i, G).float()], -1)
        with torch.no_grad():
            logits = ref(x_g)
            acc = float((logits.argmax(-1) == y_g).float().mean().item())
            top2 = logits.topk(2, dim=-1).values
            margin = float((top2[:, 0] - top2[:, 1]).min().item())
        metrics: dict[str, Any] = {"order": G, "n_pairs_exhaustive": int(G * G), "exact_acc": acc, "min_margin": round(margin, 5)}
        if run_tree:
            metrics["tree_word_composition"] = eval_s5_tree_word_composition(ref, R_g)
            assert all(v == 1.0 for v in metrics["tree_word_composition"].values()), f"Tree failed: {metrics}"
        rep = account_p2_model(
            method_name=f"HSpec1_GroupPolar_{name}", task_name=name,
            capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
            decoder_source=src_grp, genome_bytes=gb, reference_model=ref, probe_inputs=x_g[:16],
            compute_ledger=zero_ledger,
            marginal_breakdown=MarginalBitBreakdown(architecture_bits=32, constants_bits=len(gb) * 8 - 32),
            verify_subprocess=True,
        )
        assert rep.passed and acc == 1.0, f"FAILED {name}: acc={acc} {rep.errors}"
        records.append({
            "law": "1A_GroupPolar", "task": name,
            "n_params": int(sum(p.numel() for p in ref.parameters())),
            "metrics": metrics, "accounting": rep.to_dict(),
        })
        extra = f" | tree={metrics['tree_word_composition']}" if run_tree else ""
        print(
            f"  PASS {name:20s} | params={sum(p.numel() for p in ref.parameters()):7d} | marg={rep.marginal_genome_total_bits:3d} b | tot={rep.total_executable_bits:5d} b "
            f"| exact={acc*100:6.2f}% margin={margin:.4f}{extra}"
        )

    # =========================================================================
    # 2. LAW 1B: Exact Piecewise-Linear Fourier/Walsh ReLU Characters + Dyck-1 ReLU RNN
    # =========================================================================
    print("\n=== [P2-Verified] LAW 1B: Piecewise-Linear Character ReLU + Dyck-1 RNN Compiler ===")
    for task_nm, fl, k_fn in [
        ("parity", 0, lambda n: 0),
        ("majority", 0, lambda n: (n // 2) + 1),
        ("threshold_k", 0, lambda n: max(2, n // 4)),
        ("inner_product", 1, lambda n: 0),
    ]:
        bm = BooleanExactBenchmark(task_nm, dims=(8, 16, 32, 64), encoding="binary", device=torch.device("cpu"))
        for n in (8, 16, 32, 64):
            n_arg = n // 2 if task_nm == "inner_product" else n
            gb = struct.pack("<2HB", n_arg, k_fn(n), fl)
            ref = mod_chr.reconstruct(gb, device="cpu")
            ev = bm.evaluate_dim(ref, n)
            x_probe, _, _ = bm.exact_eval_set(n)
            rep = account_p2_model(
                method_name=f"HSpec1_CharReLU_{task_nm}_n{n}", task_name=f"{task_nm}_n{n}",
                capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
                decoder_source=src_chr, genome_bytes=gb, reference_model=ref, probe_inputs=x_probe[:16],
                compute_ledger=zero_ledger,
                marginal_breakdown=MarginalBitBreakdown(architecture_bits=40),
                verify_subprocess=True,
            )
            assert rep.passed and ev["exact_100pct"], f"FAILED {task_nm} n={n}: {ev} {rep.errors}"
            records.append({
                "law": "1B_CharReLU", "task": f"{task_nm}_n{n}",
                "n_params": int(sum(p.numel() for p in ref.parameters())),
                "metrics": ev, "accounting": rep.to_dict(),
            })
            print(
                f"  PASS {task_nm:14s} n={n:2d} | params={sum(p.numel() for p in ref.parameters()):5d} | marg={rep.marginal_genome_total_bits:2d} b | tot={rep.total_executable_bits:5d} b "
                f"| exact={ev['acc']*100:6.2f}% (exh={ev['exhaustive']})"
            )

    # Dyck-1 exact zero-shot across ALL lengths L = (16, 32, 64, 128, 256) from ONE 25-param 3-neuron ReLU RNN!
    dyck_bm = DyckLanguageBenchmark(k_types=1, train_len=16, eval_lengths=(16, 32, 64, 128, 256), max_depth=32, device=torch.device("cpu"))
    gb_dyck = struct.pack("<2HB", 0, 0, 2)
    ref_dyck = mod_chr.reconstruct(gb_dyck, device="cpu")
    ev_dyck = dyck_bm.evaluate(ref_dyck, batch_size=512)
    x_dyck_probe, _ = dyck_bm.sample_batch(16, seq_len=32, seed=0)
    rep_dyck = account_p2_model(
        method_name="HSpec1_CharReLU_Dyck1_RNN", task_name="dyck1_L16_256",
        capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
        decoder_source=src_chr, genome_bytes=gb_dyck, reference_model=ref_dyck, probe_inputs=x_dyck_probe,
        compute_ledger=zero_ledger,
        marginal_breakdown=MarginalBitBreakdown(architecture_bits=40),
        verify_subprocess=True,
    )
    assert rep_dyck.passed and all(v == 1.0 for v in ev_dyck.values()), f"FAILED Dyck-1: {ev_dyck} {rep_dyck.errors}"
    records.append({
        "law": "1B_CharReLU", "task": "dyck1_L16_256",
        "n_params": int(sum(p.numel() for p in ref_dyck.parameters())),
        "metrics": ev_dyck, "accounting": rep_dyck.to_dict(),
    })
    print(f"  PASS {'dyck1_RNN':14s} L=16..256 | params={sum(p.numel() for p in ref_dyck.parameters()):5d} | marg={rep_dyck.marginal_genome_total_bits:2d} b | tot={rep_dyck.total_executable_bits:5d} b | {ev_dyck}")

    # =========================================================================
    # 3. LAW 1C: Exact RoPE-Commutant + Nyquist(omega=pi) Associative Recall Transformer
    # =========================================================================
    print("\n=== [P2-Verified] LAW 1C: RoPE-Commutant + Nyquist(omega=pi) Exact Transformer ===")
    # 3a. Phase 2 LongRangeAssociativeRecallBenchmark (V=64 across L=16, 32, 64, 128, 256!)
    # 3b. Phase 1 SequenceAlgoBenchmark (V=256 across L=16, 64, 128, 256, 480!)
    rope_suites = [
        ("LongRangeAR_V64", 64, (16, 32, 64, 128, 256), LongRangeAssociativeRecallBenchmark(vocab_size=64, train_len=16, eval_lengths=(16, 32, 64, 128, 256), device=torch.device("cpu")), 512),
        ("SeqAlgoAR_V256", 256, (16, 64, 128, 256, 480), SequenceAlgoBenchmark("associative_recall", vocab_size=256, train_len=16, eval_lengths=(16, 64, 128, 256, 480), device=torch.device("cpu")), 64),
    ]
    for s_tag, V, lengths, bench, bs_eval in rope_suites:
        vh = (V + 1) // 2
        d_model = 1 << (max(256, 3 * (2 * vh + 2) + 16) - 1).bit_length()
        sep_tok = int(getattr(bench, "sep_token", 1))
        probe_x, _, _ = bench.sample_batch(4, seq_len=16, seed=0)
        for nyq, mode in [(0, "StdRoPE"), (1, "NyquistPiRoPE")]:
            tag = f"{mode}_{s_tag}"
            gb = struct.pack("<2H4B", V, d_model, nyq, sep_tok, 15, 35)
            ref = mod_rpe.reconstruct(gb, device="cpu")
            ev = bench.evaluate(ref, batch_size=bs_eval)
            rep = account_p2_model(
                method_name=f"HSpec1_{tag}", task_name=f"assoc_recall_{s_tag}",
                capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
                decoder_source=src_rpe, genome_bytes=gb, reference_model=ref, probe_inputs=probe_x,
                compute_ledger=zero_ledger,
                marginal_breakdown=MarginalBitBreakdown(architecture_bits=48, constants_bits=16),
                verify_subprocess=True,
            )
            assert rep.passed, f"FAILED {tag}: {rep.errors}"
            l_summary = {f"L={L}": round(ev["id_tok_acc" if L == 16 else f"ood_L{L}_tok_acc"] * 100.0, 2) for L in lengths}
            th_summary = {f"L={L}": round(exact_rope_ceiling(L, V) * 100.0, 2) for L in lengths}
            if nyq == 1:
                assert all(v == 100.0 for v in l_summary.values()), f"Expected 100.0% for {tag}, got {l_summary}"
            records.append({
                "law": "1C_NyquistRoPE", "task": tag,
                "n_params": int(sum(p.numel() for p in ref.parameters())),
                "metrics": ev, "summary_pct": l_summary, "theory_ceiling_pct": th_summary,
                "accounting": rep.to_dict(),
            })
            print(f"  PASS {tag:28s} | marg={rep.marginal_genome_total_bits:2d} b | tot={rep.total_executable_bits:5d} b | {l_summary}")
            if nyq == 0:
                print(f"       {'Theory ceiling A*(L,V)':28s} | {' ':21s} | {th_summary}")

    out = {
        "suite": "phase2_stream2_hspec1_verified",
        "capability_tag": CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY.value,
        "decoders": {
            "decoder_group_polar.py": {"raw_bytes": len(src_grp.encode()), "path": "phase2/stream2_spectral_operator/decoder_group_polar.py"},
            "decoder_char_relu.py": {"raw_bytes": len(src_chr.encode()), "path": "phase2/stream2_spectral_operator/decoder_char_relu.py"},
            "decoder_rope_exact.py": {"raw_bytes": len(src_rpe.encode()), "path": "phase2/stream2_spectral_operator/decoder_rope_exact.py"},
        },
        "n_records": len(records),
        "all_clean_room_passed": all(r["accounting"]["passed"] for r in records),
        "wall_sec": round(time.perf_counter() - t0, 2),
        "records": records,
    }
    out_p = STREAM_DIR / "h_spec1_p2_verified.json"
    out_p.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\nALL {len(records)}/{len(records)} H-Spec-1 ZERO-TRAINING RECORDS GMDL02 CLEAN-ROOM VERIFIED -> {out_p} ({out['wall_sec']}s)")


if __name__ == "__main__":
    main()
