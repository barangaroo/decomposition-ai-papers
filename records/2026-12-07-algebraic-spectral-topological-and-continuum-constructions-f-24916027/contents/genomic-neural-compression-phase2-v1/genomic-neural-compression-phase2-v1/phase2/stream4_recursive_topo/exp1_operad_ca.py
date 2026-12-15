#!/usr/bin/env python3
"""Phase 2 Stream 4 — H-RecTopo-1: Operadic Fiber-Growth, Associativity & CA Duality.

Runs:
  - Exp 1A (ZERO_TRAINING_EXACT_CAPABILITY): Exact ternary-ReLU operad compilation
    via `decoder_operad_ca.py` across Parity_n, Majority_n, Threshold_k, InnerProduct_n,
    Dyck-1, cumulative seq_parity (Blelloch), Z_p (p=31,67,251), Phase 1 group_s4,
    and N-fold non-abelian S_4 word problems across even, odd, and prime N up to 1024,
    verified through `phase2.infra.p2_accounting.account_p2_model`.
  - Exp 1B (Proved Obstructions & Precision-Cliff Phase Transition — Theorem RT-1B):
    (i) Concatenated vs zip-paired InnerProduct_n cut-complexity collapse,
    (ii) 2-counter Dyck-1 failure on hard cross-nested Dyck-2,
    (iii) Sanov SL_2(Z) free-group W(F_2) Lyapunov precision cliff (int vs fp64 vs fp32).
  - Exp 1C (1D Elementary Cellular Automata — Theorem RT-1C):
    Rule 60 exact cumulative seq_parity, Rule 184+232 exact Majority_n (ReLU 1D-CNN),
    light-cone depth/FLOP duality vs Blelloch operad, and Exact Fractal CA Renyi
    Spectral Dimension Law (Rule 60/Pascal vs Rule 90, Rule 30, Rule 110, Rule 184).
  - Exp 1D (GENERATES_TRAINED_PARAMS — 5-seed MPS):
    Stasheff Associativity Regularization on (i) seq_parity (L=16 -> 1024 zero-shot)
    and (ii) Phase 1 group_s4 (70/15/15 split, shattering Phase 1's 1.2-5.4% wall).
"""
from __future__ import annotations

import itertools
import json
import math
import os
import struct
import sys
import time
from pathlib import Path
from typing import Any

os.environ.setdefault("PYTORCH_ENABLE_MPS_FALLBACK", "0")

STREAM_DIR = Path(__file__).resolve().parent
CAMPAIGN_DIR = STREAM_DIR.parents[1]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from phase2.infra.p2_accounting import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    account_p2_model,
)
from phase2.infra.p2_benchmarks import (
    BooleanExactBenchmark,
    DyckLanguageBenchmark,
    SequenceAlgoBenchmark,
    get_device,
    load_group_task,
    sync_device,
)
from phase2.stream4_recursive_topo.decoder_operad_ca import reconstruct as op_reconstruct

DECODER_PATH = STREAM_DIR / "decoder_operad_ca.py"
DECODER_SOURCE = DECODER_PATH.read_text(encoding="utf-8")


# ---------------------------------------------------------------------------
# Compact RT01 genome packers (zero PRNG, exact integers)
# ---------------------------------------------------------------------------

def pack_relu_operad(
    mode: int,
    pair: int,
    df: int,
    hc: int,
    flg: int,
    ex: int,
    vi: int,
    vo: int,
    sd: int,
    tensors: list[np.ndarray],
) -> bytes:
    buf = bytearray(b"RT01")
    buf += struct.pack("<6B", mode, pair, df, hc, flg, ex)
    buf += struct.pack("<3B", vi, vo, sd)
    for arr in tensors:
        q = np.rint(np.asarray(arr, dtype=np.float64) * sd).astype("<i2")
        buf += q.tobytes()
    return bytes(buf)


def genome_zp_operad(p: int, mode: int = 0, pair: int = 0, flg: int = 0) -> bytes:
    """Exact 2-ReLU cyclic group Z_p adder operad: (a+b) - p*(ReLU(a+b-(p-1)) - ReLU(a+b-p))."""
    ea = np.array([[1.0]])
    eb = np.array([0.0])
    eid = np.array([0.0])
    w0 = np.array([[1.0, 1.0]])
    w1 = np.array([[1.0, 1.0], [1.0, 1.0]])
    b1 = np.array([-(p - 1.0), -float(p)])
    w2 = np.array([[-float(p), float(p)]])
    b2 = np.array([0.0])
    wo = np.array([[1.0]])
    bo = np.array([0.0])
    return pack_relu_operad(mode, pair, 1, 2, flg, p if (flg & 2) else 0, 1, 1, 1,
                            [ea, eb, eid, w0, w1, b1, w2, b2, wo, bo])


def genome_majority_operad() -> bytes:
    """Exact N-independent Majority_n operad via bipolar map x -> 2x - 1, linear adder, root > 0.5."""
    ea = np.array([[2.0]])
    eb = np.array([-1.0])
    eid = np.array([0.0])
    w0 = np.array([[1.0, 1.0]])
    w1 = np.zeros((0, 2))
    b1 = np.zeros((0,))
    w2 = np.zeros((1, 0))
    b2 = np.array([0.0])
    wo = np.array([[1.0]])
    bo = np.array([0.0])
    return pack_relu_operad(0, 0, 1, 0, 0, 0, 1, 1, 1,
                            [ea, eb, eid, w0, w1, b1, w2, b2, wo, bo])


def genome_threshold_operad(k: int) -> bytes:
    """Exact Threshold_k operad: linear sum - (k - 1) >= 0.5 <=> sum >= k."""
    ea = np.array([[1.0]])
    eb = np.array([0.0])
    eid = np.array([0.0])
    w0 = np.array([[1.0, 1.0]])
    w1 = np.zeros((0, 2))
    b1 = np.zeros((0,))
    w2 = np.zeros((1, 0))
    b2 = np.array([0.0])
    wo = np.array([[1.0]])
    bo = np.array([-(k - 1.0)])
    return pack_relu_operad(0, 0, 1, 0, 0, 0, 1, 1, 1,
                            [ea, eb, eid, w0, w1, b1, w2, b2, wo, bo])


def genome_dyck1_operad() -> bytes:
    """Exact 2-ReLU bicyclic-monoid operad for Dyck-1: (c1 + ReLU(c2-o1), o2 + ReLU(o1-c2))."""
    ea = np.array([[0.0, 1.0], [1.0, 0.0]])  # token 0='(' -> (0,1), token 1=')' -> (1,0)
    eb = np.array([0.0, 0.0])
    eid = np.array([0.0, 0.0])
    w0 = np.array([[1.0, 0.0, 0.0, 0.0], [0.0, 0.0, 0.0, 1.0]])
    w1 = np.array([[0.0, -1.0, 1.0, 0.0], [0.0, 1.0, -1.0, 0.0]])
    b1 = np.array([0.0, 0.0])
    w2 = np.array([[1.0, 0.0], [0.0, 1.0]])
    b2 = np.array([0.0, 0.0])
    wo = np.array([[-1.0, -1.0]])
    bo = np.array([1.0])  # 1 - (c+o) >= 0.5 <=> c+o == 0
    return pack_relu_operad(0, 0, 2, 2, 1, 0, 2, 1, 1,
                            [ea, eb, eid, w0, w1, b1, w2, b2, wo, bo])


def genome_dyck2_2counter_operad() -> bytes:
    """2-counter independent Dyck-1 operad (honest negative control on cross-nested Dyck-2!)."""
    ea = np.array([
        [0.0, 1.0, 0.0, 0.0],  # 0='('
        [1.0, 0.0, 0.0, 0.0],  # 1=')'
        [0.0, 0.0, 0.0, 1.0],  # 2='['
        [0.0, 0.0, 1.0, 0.0],  # 3=']'
    ])
    eb = np.zeros(4)
    eid = np.zeros(4)
    w0 = np.zeros((4, 8))
    w0[0, 0] = 1.0; w0[1, 5] = 1.0; w0[2, 2] = 1.0; w0[3, 7] = 1.0
    w1 = np.zeros((4, 8))
    w1[0, 1] = -1.0; w1[0, 4] = 1.0
    w1[1, 1] = 1.0;  w1[1, 4] = -1.0
    w1[2, 3] = -1.0; w1[2, 6] = 1.0
    w1[3, 3] = 1.0;  w1[3, 6] = -1.0
    b1 = np.zeros(4)
    w2 = np.eye(4)
    b2 = np.zeros(4)
    wo = np.array([[-1.0, -1.0, -1.0, -1.0]])
    bo = np.array([1.0])
    return pack_relu_operad(0, 0, 4, 4, 1, 0, 4, 1, 1,
                            [ea, eb, eid, w0, w1, b1, w2, b2, wo, bo])


def genome_s4_operad() -> bytes:
    """Exact 4-ReLU ternary matrix-product operad for S_4 via 12-sign tetrahedral vertex matrix V."""
    V = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=np.int8)
    return b"RT01" + struct.pack("<6B", 2, 0, 4, 3, 0, 0) + V.tobytes()


def genome_eca(r1: int, r2: int = 0, circular: bool = False) -> bytes:
    """Exact 8/16-bit Elementary Cellular Automaton compiled to pure ReLU 1D-CNN."""
    return b"RT01" + struct.pack("<6B", 3, 0, 1, 1, 1 if circular else 0, 0) + struct.pack("<2B", r1, r2)


# ---------------------------------------------------------------------------
# Exp 1A: Zero-Training Exact Operad Compilation + P2 Accounting
# ---------------------------------------------------------------------------

def run_exp1a(device: torch.device) -> dict[str, Any]:
    print("\n=== EXP 1A: ZERO-TRAINING EXACT OPERAD COMPILATION ===")
    out: dict[str, Any] = {"capability_tag": CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY.value, "tasks": {}, "accounting": {}}

    # 1. Parity_n across even, odd, and prime N
    g_par = genome_zp_operad(2, mode=0)
    m_par = op_reconstruct(g_par, device=device)
    b_par = BooleanExactBenchmark("parity", dims=(8, 16, 17, 31, 32, 61, 64, 256, 1024), device=device)
    res_par = b_par.evaluate_scaling(lambda _n: m_par)
    assert res_par["all_exact_100pct"], f"Parity failed: {res_par}"
    out["tasks"]["parity_n"] = res_par
    print(f"  Parity_n (N=8..1024 incl. primes 17,31,61): exact={res_par['all_exact_100pct']}, min_acc={res_par['min_acc']}")

    # 2. Majority_n across even, odd, and prime N (SINGLE N-independent genome!)
    g_maj = genome_majority_operad()
    m_maj = op_reconstruct(g_maj, device=device)
    b_maj = BooleanExactBenchmark("majority", dims=(8, 9, 16, 17, 31, 32, 61, 64, 256, 1024), device=device)
    res_maj = b_maj.evaluate_scaling(lambda _n: m_maj)
    assert res_maj["all_exact_100pct"], f"Majority failed: {res_maj}"
    out["tasks"]["majority_n"] = res_maj
    print(f"  Majority_n (N=8..1024 even/odd/prime): exact={res_maj['all_exact_100pct']}, min_acc={res_maj['min_acc']}")

    # 3. Threshold_k
    b_thr = BooleanExactBenchmark("threshold_k", dims=(8, 16, 32, 64, 256), device=device)
    res_thr = b_thr.evaluate_scaling(lambda n: op_reconstruct(genome_threshold_operad(max(2, n // 4)), device=device))
    assert res_thr["all_exact_100pct"], f"Threshold_k failed: {res_thr}"
    out["tasks"]["threshold_k"] = res_thr
    print(f"  Threshold_k (N=8..256): exact={res_thr['all_exact_100pct']}, min_acc={res_thr['min_acc']}")

    # 4. InnerProduct_n (zip-paired vs contiguous obstruction)
    g_ip_zip = genome_zp_operad(2, mode=0, pair=1)
    m_ip_zip = op_reconstruct(g_ip_zip, device=device)
    b_ip = BooleanExactBenchmark("inner_product", dims=(8, 16, 32, 64, 256, 1024), device=device)
    res_ip_zip = b_ip.evaluate_scaling(lambda _n: m_ip_zip)
    assert res_ip_zip["all_exact_100pct"], f"IP zip failed: {res_ip_zip}"
    out["tasks"]["inner_product_zip"] = res_ip_zip
    print(f"  InnerProduct_n zip-paired (N=8..1024): exact={res_ip_zip['all_exact_100pct']}, min_acc={res_ip_zip['min_acc']}")

    # 5. Dyck-1 across L=16..1024
    g_d1 = genome_dyck1_operad()
    m_d1 = op_reconstruct(g_d1, device=device)
    b_d1 = DyckLanguageBenchmark(k_types=1, train_len=16, eval_lengths=(16, 32, 64, 128, 256, 1024), max_depth=32, device=device)
    res_d1 = b_d1.evaluate(m_d1, batch_size=512)
    assert all(v == 1.0 for v in res_d1.values()), f"Dyck-1 failed: {res_d1}"
    out["tasks"]["dyck1"] = res_d1
    print(f"  Dyck-1 (L=16..1024): {res_d1}")

    # 6. Cumulative seq_parity via Blelloch Prefix-Scan Operad (Mode 1)
    g_scan = genome_zp_operad(2, mode=1)
    m_scan = op_reconstruct(g_scan, device=device)
    seq_par_res = {}
    b_sp = SequenceAlgoBenchmark("parity", vocab_size=4, train_len=16, eval_lengths=(16, 32, 64, 128, 256, 1024), device=device)
    for L in (16, 32, 64, 128, 256, 1024):
        inp, tgt, _mask = b_sp.sample_batch(256, seq_len=L, seed=1000 + L)
        bits = (inp - 2).float()
        pred = (m_scan(bits) >= 0.5).long() + 2
        tok_acc = float((pred == tgt).float().mean().item())
        seq_acc = float((pred == tgt).all(dim=1).float().mean().item())
        assert tok_acc == 1.0 and seq_acc == 1.0, (L, tok_acc, seq_acc)
        seq_par_res[f"L{L}"] = {"tok_acc": tok_acc, "seq_exact_acc": seq_acc}
    out["tasks"]["seq_parity_blelloch"] = seq_par_res
    print(f"  Cumulative seq_parity Blelloch (L=16..1024): 100.0% exact tok & seq at all lengths!")

    # 7. Non-abelian S_4 (Phase 1 exact group_s4 split + N-fold S_4 word problem!)
    g_s4 = genome_s4_operad()
    m_s4 = op_reconstruct(g_s4, device=device)
    grp_s4 = load_group_task("s4", device=device)
    res_s4_p1 = grp_s4.evaluate(m_s4, use_pairs=False)
    assert res_s4_p1["train_acc"] == 1.0 and res_s4_p1["val_acc"] == 1.0 and res_s4_p1["test_unseen_acc"] == 1.0
    # N-fold S_4 word problem across even/odd/prime N
    perms = list(itertools.permutations(range(4)))
    p2i = {p: idx for idx, p in enumerate(perms)}
    cayley = np.zeros((24, 24), dtype=np.int64)
    for i, p1 in enumerate(perms):
        for j, p2 in enumerate(perms):
            cayley[i, j] = p2i[tuple(p1[p2[k]] for k in range(4))]
    rng = np.random.default_rng(42)
    s4_word_res = {}
    for N in (2, 8, 16, 17, 31, 64, 256, 1024):
        words = rng.integers(0, 24, size=(256, N), dtype=np.int64)
        exact_prod = words[:, 0].copy()
        for t in range(1, N):
            exact_prod = cayley[exact_prod, words[:, t]]
        with torch.no_grad():
            pred = m_s4(torch.from_numpy(words).to(device)).argmax(-1).cpu().numpy()
        acc = float(np.mean(pred == exact_prod))
        assert acc == 1.0, (N, acc)
        s4_word_res[f"N{N}"] = {"acc": acc, "n_eval": 256}
    out["tasks"]["group_s4_phase1"] = res_s4_p1
    out["tasks"]["s4_word_problem"] = s4_word_res
    print(f"  Phase 1 group_s4: {res_s4_p1} (vs Phase 1's 1.2-5.4%!)")
    print(f"  N-fold S_4 word problem (N=2..1024 incl. primes 17,31): 100.0% exact!")

    # 8. Cyclic groups Z_31, Z_67, Z_251 (exact unseen group composition!)
    zp_res = {}
    for p in (31, 67, 251):
        gp = genome_zp_operad(p, mode=0, flg=2)
        mp = op_reconstruct(gp, device=device)
        grp = load_group_task("mod_add", order_param=p, device=device)
        r = grp.evaluate(mp, use_pairs=True)
        assert r["test_unseen_acc"] == 1.0, (p, r)
        zp_res[f"Z_{p}"] = {**r, "genome_raw_bytes": len(gp)}
    out["tasks"]["z_p_mod_add"] = zp_res
    print(f"  Z_31, Z_67, Z_251 mod_add: 100.0% exact unseen ({len(gp)} B genome independent of p!)")

    # 9. Full P2 clean-room accounting on all representative ZERO_TRAINING_EXACT genomes
    acct_specs = [
        ("operad_parity_z2", "parity_n64", g_par, torch.randint(0, 2, (16, 64)).float(),
         MarginalBitBreakdown(architecture_bits=80, constants_bits=(len(g_par) - 10) * 8)),
        ("operad_majority", "majority_n64", g_maj, torch.randint(0, 2, (16, 64)).float(),
         MarginalBitBreakdown(architecture_bits=80, constants_bits=(len(g_maj) - 10) * 8)),
        ("operad_ip_zip", "inner_product_n64", g_ip_zip, torch.randint(0, 2, (16, 64)).float(),
         MarginalBitBreakdown(architecture_bits=80, constants_bits=(len(g_ip_zip) - 10) * 8)),
        ("operad_dyck1", "dyck1_L64", g_d1, torch.randint(0, 2, (16, 64)),
         MarginalBitBreakdown(architecture_bits=80, constants_bits=(len(g_d1) - 10) * 8)),
        ("operad_seq_parity_blelloch", "seq_parity_L64", g_scan, torch.randint(0, 2, (16, 64)).float(),
         MarginalBitBreakdown(architecture_bits=80, constants_bits=(len(g_scan) - 10) * 8)),
        ("operad_s4_4relu", "group_s4_N64", g_s4, torch.randint(0, 24, (16, 64)),
         MarginalBitBreakdown(architecture_bits=80, constants_bits=(len(g_s4) - 10) * 8)),
        ("operad_z251", "mod_add_Z251", genome_zp_operad(251, mode=0, flg=2), torch.randint(0, 251, (16, 2)),
         MarginalBitBreakdown(architecture_bits=80, constants_bits=(len(genome_zp_operad(251, 0, 0, 2)) - 10) * 8)),
    ]
    for mname, tname, gbytes, probe, bd in acct_specs:
        ref = op_reconstruct(gbytes, device="cpu")
        rep = account_p2_model(
            method_name=mname,
            task_name=tname,
            capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
            decoder_source=DECODER_SOURCE,
            genome_bytes=gbytes,
            reference_model=ref,
            probe_inputs=probe,
            compute_ledger=ComputeLedger(),
            marginal_breakdown=bd,
            device="cpu",
            verify_subprocess=True,
        )
        assert rep.passed, f"P2 accounting failed for {mname}: {rep.errors}"
        out["accounting"][mname] = rep.to_dict()
        print(f"  [P2-ACCT PASS] {mname:26s}: raw={rep.marginal_genome_raw_bits:4d}b coded={rep.marginal_genome_coded_bits:4d}b "
              f"shared_dec={rep.shared_decoder_code_bits}b total={rep.total_executable_bits}b fwd_err={rep.max_forward_abs_err}")
    return out


# ---------------------------------------------------------------------------
# Exp 1B: Exact Obstructions & Lyapunov Precision Cliff (Theorem RT-1B)
# ---------------------------------------------------------------------------

def run_exp1b(device: torch.device) -> dict[str, Any]:
    print("\n=== EXP 1B: EXACT OBSTRUCTIONS & LYAPUNOV PRECISION CLIFF (THM RT-1B) ===")
    out: dict[str, Any] = {}

    # 1. Contiguous binary-tree operad on concatenated InnerProduct_n (MUST collapse!)
    m_ip_contig = op_reconstruct(genome_zp_operad(2, mode=0, pair=0), device=device)
    b_ip = BooleanExactBenchmark("inner_product", dims=(8, 16, 32, 64), device=device)
    res_contig = b_ip.evaluate_scaling(lambda _n: m_ip_contig)
    out["inner_product_contiguous_collapse"] = res_contig
    print(f"  Concatenated IP_n w/ contiguous XOR tree (obstruction): min_acc={res_contig['min_acc']}, "
          f"per_dim={{k: v['acc'] for k,v in ...}} -> "
          f"{ {k: v['acc'] for k, v in res_contig['per_dim'].items()} }")

    # 2. 2-counter Dyck-1 operad on hard cross-nested Dyck-2 (MUST fail!)
    m_d2_cnt = op_reconstruct(genome_dyck2_2counter_operad(), device=device)
    b_d2 = DyckLanguageBenchmark(k_types=2, train_len=16, eval_lengths=(16, 32, 64, 128), max_depth=8, device=device)
    res_d2_cnt = b_d2.evaluate(m_d2_cnt, batch_size=512)
    out["dyck2_2counter_honest_failure"] = res_d2_cnt
    print(f"  Hard Dyck-2 w/ 2-counter Dyck-1 operad (obstruction): {res_d2_cnt}")

    # 3. Sanov SL_2(Z) Free-Group W(F_2) Operad Precision-Cliff Phase Transition!
    # A = [[1, 2], [0, 1]], A^-1 = [[1, -2], [0, 1]], B = [[1, 0], [2, 1]], B^-1 = [[1, 0], [-2, 1]]
    # Valid Dyck-2 words reduce to I_2 in F_2; random single-flip or cross-nested `([)]` = A B A^-1 B^-1 != I_2!
    # (Wait: note `)(` also reduces to I_2 in F_2, so we test the exact free-group word problem W(F_2)
    #  on balanced Dyck-2 positives vs cross-nested / flipped negatives that are strictly != I_2 in F_2!)
    mats_int = [
        ((1, 2), (0, 1)),    # 0='(': A
        ((1, -2), (0, 1)),   # 1=')': A^-1
        ((1, 0), (2, 1)),    # 2='[': B
        ((1, 0), (-2, 1)),   # 3=']': B^-1
    ]

    def mm2_int(X, Y):
        return (
            (X[0][0] * Y[0][0] + X[0][1] * Y[1][0], X[0][0] * Y[0][1] + X[0][1] * Y[1][1]),
            (X[1][0] * Y[0][0] + X[1][1] * Y[1][0], X[1][0] * Y[0][1] + X[1][1] * Y[1][1]),
        )

    def tree_reduce_int(seq: list[int]):
        cur = [mats_int[t] for t in seq]
        while len(cur) > 1:
            nxt = []
            for i in range(0, len(cur), 2):
                if i + 1 < len(cur):
                    nxt.append(mm2_int(cur[i], cur[i + 1]))
                else:
                    nxt.append(cur[i])
            cur = nxt
        return cur[0]

    def tree_reduce_float(seqs: np.ndarray, dtype) -> tuple[np.ndarray, float]:
        M_lut = np.array([[[1, 2], [0, 1]], [[1, -2], [0, 1]], [[1, 0], [2, 1]], [[1, 0], [-2, 1]]], dtype=dtype)
        H = M_lut[seqs]  # (B, L, 2, 2)
        B, L, _, _ = H.shape
        P = 1 << max(0, (L - 1).bit_length())
        if P > L:
            ey = np.broadcast_to(np.eye(2, dtype=dtype), (B, P - L, 2, 2)).copy()
            H = np.concatenate([H, ey], axis=1)
        # Measure max norm across intermediate subtree states (peak bit growth!)
        peak_log2 = 0.0
        while H.shape[1] > 1:
            H = np.matmul(H[:, 0::2], H[:, 1::2])
            mx = np.max(np.abs(H.astype(np.float64)))
            if np.isfinite(mx) and mx > 1.0:
                peak_log2 = max(peak_log2, math.log2(mx))
        return H[:, 0], peak_log2

    # Build exact W(F_2) test cases at depths up to L/2 (so stack actually grows to depth L/2 -> full Lyapunov growth!)
    # Positives: random palindromic-matched Dyck-2 words of depth L/2 (u followed by u^{-1}, ALWAYS = I_2 in F_2!)
    # Negatives: swap two adjacent differing brackets inside the opening half u (keeps counts equal, ALWAYS != I_2 in F_2!)
    rng = np.random.default_rng(123)
    cliff_res = {}
    lyap_samples = []
    for L in (8, 12, 16, 20, 24, 32, 40, 48, 64, 80, 96, 128):
        half = L // 2
        n_ex = 200
        seqs = np.zeros((n_ex, L), dtype=np.int64)
        labels = np.zeros(n_ex, dtype=np.int64)
        max_bits_exact = []
        for i in range(n_ex):
            opens = rng.choice([0, 2], size=half)
            # Make sure alternating enough to test true non-abelian depth
            if np.all(opens == opens[0]):
                opens[half // 2] = 2 - opens[0]
            closes = (opens[::-1] + 1)
            if i < n_ex // 2:
                word = np.concatenate([opens, closes])
                labels[i] = 1
            else:
                # Corrupt by swapping two adjacent differing opens -> guaranteed != I_2 in F_2!
                o_bad = opens.copy()
                diff_pos = np.where(o_bad[:-1] != o_bad[1:])[0]
                idx = int(rng.choice(diff_pos))
                o_bad[idx], o_bad[idx + 1] = o_bad[idx + 1], o_bad[idx]
                word = np.concatenate([o_bad, closes])
                labels[i] = 0
            seqs[i] = word
            # Measure exact bit length of opening half product M(u) (exact Python int!)
            Mu = tree_reduce_int(opens.tolist())
            max_e = max(abs(Mu[0][0]), abs(Mu[0][1]), abs(Mu[1][0]), abs(Mu[1][1]))
            max_bits_exact.append(math.log2(max(1, max_e)))
            # Verify exact int reduction!
            Mfull = tree_reduce_int(word.tolist())
            is_id = (Mfull == ((1, 0), (0, 1)))
            assert is_id == bool(labels[i]), f"Exact int F_2 mismatch at L={L}"

        mean_half_bits = float(np.mean(max_bits_exact))
        lyap_per_open = mean_half_bits / float(half)
        if L >= 32:
            lyap_samples.append(lyap_per_open)

        # Evaluate float64 (53-bit mantissa) and float32 (24-bit mantissa)
        I2 = np.eye(2)
        M64, _ = tree_reduce_float(seqs, np.float64)
        err64 = np.max(np.abs(M64 - I2), axis=(1, 2))
        pred64 = (err64 < 0.5).astype(np.int64)
        acc64 = float(np.mean(pred64 == labels))

        M32, _ = tree_reduce_float(seqs, np.float32)
        err32 = np.max(np.abs(M32.astype(np.float64) - I2), axis=(1, 2))
        pred32 = (np.isfinite(err32) & (err32 < 0.5)).astype(np.int64)
        acc32 = float(np.mean(pred32 == labels))

        cliff_res[f"L{L}"] = {
            "half_depth": half,
            "mean_peak_bits_exact": round(mean_half_bits, 2),
            "lyap_bits_per_open": round(lyap_per_open, 4),
            "acc_exact_int": 1.0,
            "acc_float64": round(acc64, 4),
            "acc_float32": round(acc32, 4),
        }
        print(f"  Sanov SL_2(Z) W(F_2) L={L:3d} (depth={half:2d}, peak_bits={mean_half_bits:5.1f}): "
              f"int=1.0000 | fp64={acc64:.4f} | fp32={acc32:.4f}")

    lam = float(np.mean(lyap_samples))
    out["sanov_f2_precision_cliff"] = {
        "empirical_lyapunov_bits_per_open": round(lam, 4),
        "theoretical_worst_case_jsr_bits": round(math.log2(1.0 + math.sqrt(2.0)), 4),
        "predicted_fp32_cliff_L": round(2.0 * 24.0 / lam, 1),
        "predicted_fp64_cliff_L": round(2.0 * 53.0 / lam, 1),
        "per_length": cliff_res,
    }
    print(f"  Measured Lyapunov rate = {lam:.4f} bits/open (JSR upper bound log2(1+sqrt(2)) = {math.log2(1+math.sqrt(2)):.4f}) "
          f"-> predicted cliffs L_fp32 ~ {2*24/lam:.1f}, L_fp64 ~ {2*53/lam:.1f}!")
    return out


# ---------------------------------------------------------------------------
# Exp 1C: 1D Elementary Cellular Automata & Fractal Renyi Spectral Dimension
# ---------------------------------------------------------------------------

def _unfold_eca_matrix(rule: int, N: int, init_mode: str = "single_left") -> np.ndarray:
    """Unfold 1D ECA from a single-bit seed into an N x N binary matrix (zero PRNG)."""
    mat = np.zeros((N, N), dtype=np.float64)
    if init_mode == "single_left":
        mat[0, 0] = 1.0
    else:
        mat[0, N // 2] = 1.0
    for t in range(1, N):
        prev = mat[t - 1].astype(np.int64)
        if init_mode == "single_left":
            left = np.concatenate([[0], prev[:-1]])
            right = np.concatenate([prev[1:], [0]])
        else:
            left = np.roll(prev, 1)
            right = np.roll(prev, -1)
        pat = (left << 2) | (prev << 1) | right
        mat[t] = ((rule >> pat) & 1).astype(np.float64)
    return mat


def _spectral_ranks(M: np.ndarray) -> dict[str, float]:
    s = np.linalg.svd(M, compute_uv=False)
    s = s[s > 1e-14]
    s2 = s * s
    srank = float(s2.sum() / (s2[0] + 1e-30))
    p1 = s / s.sum()
    erank_rv = float(math.exp(-np.sum(p1 * np.log(p1 + 1e-30))))
    p2 = s2 / s2.sum()
    erank_vn = float(math.exp(-np.sum(p2 * np.log(p2 + 1e-30))))
    return {"srank": srank, "erank_rv": erank_rv, "erank_vn": erank_vn, "rank": int(len(s))}


def run_exp1c(device: torch.device) -> dict[str, Any]:
    print("\n=== EXP 1C: 1D CELLULAR AUTOMATA & FRACTAL SPECTRAL DIMENSION (THM RT-1C) ===")
    out: dict[str, Any] = {"ca_exact_tasks": {}, "ca_accounting": {}, "fractal_spectral_law": {}}

    # 1. Rule 60 (8-bit CA -> exact ReLU 1D-CNN) for cumulative seq_parity!
    g_r60 = genome_eca(60, 0, circular=False)
    m_r60 = op_reconstruct(g_r60, device=device)
    b_sp = SequenceAlgoBenchmark("parity", vocab_size=4, train_len=16, eval_lengths=(8, 16, 32, 64, 128), device=device)
    r60_res = {}
    for L in (8, 16, 32, 64, 128):
        inp, tgt, _ = b_sp.sample_batch(256, seq_len=L, seed=2000 + L)
        pred = (m_r60((inp - 2).float()) >= 0.5).long() + 2
        tok_acc = float((pred == tgt).float().mean().item())
        seq_acc = float((pred == tgt).all(dim=1).float().mean().item())
        assert tok_acc == 1.0 and seq_acc == 1.0, (L, tok_acc, seq_acc)
        T_ca = (1 << max(0, (L - 1).bit_length())) - 1
        r60_res[f"L{L}"] = {
            "tok_acc": tok_acc, "seq_exact_acc": seq_acc,
            "ca_depth": T_ca, "blelloch_depth": 2 * int(math.ceil(math.log2(L))),
            "ca_cell_evals": T_ca * L, "blelloch_cell_evals": 3 * L,
        }
    out["ca_exact_tasks"]["rule60_seq_parity"] = r60_res
    print("  Rule 60 (8-bit CA -> ReLU 1D-CNN) cumulative seq_parity (L=8..128): 100.0% exact!")

    # 2. Rule 184 + Rule 232 (16-bit CA -> exact ReLU 1D-CNN) for Majority_n (even & odd N!)
    g_r184 = genome_eca(184, 232, circular=True)
    m_r184 = op_reconstruct(g_r184, device=device)
    b_maj = BooleanExactBenchmark("majority", dims=(8, 9, 16, 17, 31, 32, 64, 65), device=device)
    res_r184 = b_maj.evaluate_scaling(lambda _n: m_r184)
    assert res_r184["all_exact_100pct"], f"Rule 184+232 Majority failed: {res_r184}"
    out["ca_exact_tasks"]["rule184_232_majority"] = res_r184
    print(f"  Rule 184+232 (16-bit CA -> ReLU 1D-CNN) Majority_n (N=8..65 even/odd): exact={res_r184['all_exact_100pct']}!")

    # Account both CA genomes via p2_accounting!
    for mname, tname, gb, probe in [
        ("eca_rule60_relu1d", "seq_parity_L32", g_r60, torch.randint(0, 2, (16, 32)).float()),
        ("eca_rule184_232_relu1d", "majority_n32", g_r184, torch.randint(0, 2, (16, 32)).float()),
    ]:
        ref = op_reconstruct(gb, device="cpu")
        rep = account_p2_model(
            method_name=mname, task_name=tname,
            capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
            decoder_source=DECODER_SOURCE, genome_bytes=gb,
            reference_model=ref, probe_inputs=probe,
            compute_ledger=ComputeLedger(),
            marginal_breakdown=MarginalBitBreakdown(architecture_bits=80, constants_bits=16),
            device="cpu", verify_subprocess=True,
        )
        assert rep.passed, f"CA accounting failed: {rep.errors}"
        out["ca_accounting"][mname] = rep.to_dict()
        print(f"  [P2-ACCT PASS] {mname:24s}: raw={rep.marginal_genome_raw_bits}b coded={rep.marginal_genome_coded_bits}b total={rep.total_executable_bits}b")

    # 3. Exact Fractal Renyi Spectral Dimension Law (Theorem RT-1C)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    p_rv = phi / math.sqrt(5.0)
    p_vn = (phi * phi) / 3.0
    h2 = lambda p: -(p * math.log2(p) + (1.0 - p) * math.log2(1.0 - p))
    alpha_srank_th = math.log2(3.0 / (phi * phi))
    alpha_vn_th = h2(p_vn)
    alpha_rv_th = h2(p_rv)

    Ns = [16, 32, 64, 128, 256, 512, 1024]
    pascal_check = {}
    max_rel_err = 0.0
    for N in Ns:
        M = _unfold_eca_matrix(60, N, init_mode="single_left")
        sr = _spectral_ranks(M)
        sr_th = N ** alpha_srank_th
        vn_th = N ** alpha_vn_th
        rv_th = N ** alpha_rv_th
        err = max(abs(sr["srank"] - sr_th) / sr_th, abs(sr["erank_vn"] - vn_th) / vn_th, abs(sr["erank_rv"] - rv_th) / rv_th)
        max_rel_err = max(max_rel_err, err)
        pascal_check[f"N{N}"] = {
            "srank": round(sr["srank"], 6), "srank_theory": round(sr_th, 6),
            "erank_vn": round(sr["erank_vn"], 6), "erank_vn_theory": round(vn_th, 6),
            "erank_rv": round(sr["erank_rv"], 6), "erank_rv_theory": round(rv_th, 6),
            "max_rel_err": err,
        }
    assert max_rel_err < 1e-10, f"Pascal fractal spectral law error too large: {max_rel_err}"
    print(f"  Rule 60 / Pascal mod 2 EXACT fractal spectral law verified across N=16..1024 (max_rel_err={max_rel_err:.2e})!")
    print(f"    Exponents: alpha_srank={alpha_srank_th:.5f}, alpha_vN={alpha_vn_th:.5f}, alpha_RV={alpha_rv_th:.5f}")

    # Compare Rule 60 (fractal), Rule 90 (fractal), Rule 30 (chaotic!), Rule 110 (Turing-universal), Rule 184 (soliton)
    # Use centered bipolar {-1, +1} matrices (or zero-mean) for fair rank comparison across non-additive CAs!
    ca_phase = {}
    for rule, name, init_m in [(60, "Rule60_Pascal", "single_left"), (90, "Rule90_Sierpinski", "center"),
                               (30, "Rule30_Chaotic", "center"), (110, "Rule110_Universal", "center"),
                               (184, "Rule184_Traffic", "center")]:
        rows = {}
        sranks, eranks_rv = [], []
        for N in (32, 64, 128, 256, 512):
            Mb = _unfold_eca_matrix(rule, N, init_mode=init_m)
            # Zero-mean signed matrix for spectral bulk analysis
            Ms = (2.0 * Mb - 1.0)
            Ms = Ms - Ms.mean()
            r_bin = _spectral_ranks(Mb)
            r_sgn = _spectral_ranks(Ms)
            rows[f"N{N}"] = {
                "bin_srank": round(r_bin["srank"], 3), "bin_erank_rv": round(r_bin["erank_rv"], 3),
                "sgn_srank": round(r_sgn["srank"], 3), "sgn_erank_rv": round(r_sgn["erank_rv"], 3),
            }
            sranks.append(max(1e-6, r_sgn["srank"]))
            eranks_rv.append(max(1e-6, r_sgn["erank_rv"]))
        logN = np.log2([32, 64, 128, 256, 512])
        slope_sr = float(np.polyfit(logN, np.log2(sranks), 1)[0])
        slope_rv = float(np.polyfit(logN, np.log2(eranks_rv), 1)[0])
        ca_phase[name] = {"rule": rule, "emp_slope_sgn_srank": round(slope_sr, 4),
                          "emp_slope_sgn_erank_rv": round(slope_rv, 4), "per_N": rows}
        print(f"  {name:18s}: N=512 sgn_srank={rows['N512']['sgn_srank']:7.2f} (slope={slope_sr:.3f}), "
              f"sgn_erank_RV={rows['N512']['sgn_erank_rv']:7.2f} (slope={slope_rv:.3f})")

    out["fractal_spectral_law"] = {
        "rule60_pascal_exact": {
            "alpha_srank_theory": alpha_srank_th,
            "alpha_vn_theory": alpha_vn_th,
            "alpha_rv_theory": alpha_rv_th,
            "max_rel_err": max_rel_err,
            "per_N": pascal_check,
        },
        "ca_rule_spectral_phase_diagram": ca_phase,
    }
    return out


# ---------------------------------------------------------------------------
# Exp 1D: Trained Differentiable Operad with Stasheff Associativity Regularization
# ---------------------------------------------------------------------------

class TrainableOperadParity(nn.Module):
    """Tiny shared 1-cell differentiable binary-tree operad (d=4, ~132 params)."""

    def __init__(self, d: int = 4, h: int = 12):
        super().__init__()
        self.d = d
        self.emb = nn.Parameter(torch.randn(2, d) * 0.5)
        self.fc1 = nn.Linear(2 * d, h)
        self.fc2 = nn.Linear(h, d)
        self.head = nn.Linear(d, 2)

    def cell(self, a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        return torch.tanh(self.fc2(F.gelu(self.fc1(torch.cat([a, b], dim=-1)))))

    def forward(self, bits: torch.Tensor) -> torch.Tensor:
        h = self.emb[bits.long()]  # (B, L, d)
        while h.shape[1] > 1:
            h = self.cell(h[:, 0::2], h[:, 1::2])
        return self.head(h[:, 0])

    def assoc_defect(self, n_triples: int = 128, device: torch.device | None = None) -> torch.Tensor:
        # Sample reachable orbit states via random short subtrees + leaf embeddings!
        dev = device or self.emb.device
        idx = torch.randint(0, 2, (n_triples, 6), device=dev)
        e = self.emb[idx]
        a = torch.where(torch.rand((n_triples, 1), device=dev) < 0.5, e[:, 0], self.cell(e[:, 0], e[:, 1]))
        b = torch.where(torch.rand((n_triples, 1), device=dev) < 0.5, e[:, 2], self.cell(e[:, 2], e[:, 3]))
        c = torch.where(torch.rand((n_triples, 1), device=dev) < 0.5, e[:, 4], self.cell(e[:, 4], e[:, 5]))
        lhs = self.cell(self.cell(a, b), c)
        rhs = self.cell(a, self.cell(b, c))
        return F.mse_loss(lhs, rhs)


class BilinearGroupOperad(nn.Module):
    """Tiny matrix-representation operad E(g) in R^{k x k} trained on partial Cayley table."""

    def __init__(self, order: int = 24, k: int = 4):
        super().__init__()
        self.order = order
        self.k = k
        self.E = nn.Parameter(torch.randn(order, k, k) / math.sqrt(k))
        self.temp = nn.Parameter(torch.tensor(4.0))

    def forward(self, pairs: torch.Tensor) -> torch.Tensor:
        Ea = self.E[pairs[:, 0]]  # (B, k, k)
        Eb = self.E[pairs[:, 1]]  # (B, k, k)
        prod = torch.bmm(Ea, Eb).reshape(-1, self.k * self.k)
        # Cosine / negative squared distance logits against E[c]
        all_E = self.E.reshape(self.order, self.k * self.k)
        # -||Ea Eb - Ec||_F^2 scaled by temperature
        d2 = (prod.pow(2).sum(-1, keepdim=True) + all_E.pow(2).sum(-1, keepdim=True).T
              - 2.0 * (prod @ all_E.T))
        return -F.softplus(self.temp) * d2

    def ortho_reg(self) -> torch.Tensor:
        I = torch.eye(self.k, device=self.E.device).unsqueeze(0)
        return F.mse_loss(torch.bmm(self.E.transpose(1, 2), self.E), I.expand(self.order, -1, -1))


def run_exp1d(device: torch.device) -> dict[str, Any]:
    print("\n=== EXP 1D: TRAINED OPERAD + STASHEFF ASSOCIATIVITY REGULARIZATION (5 SEEDS, MPS) ===")
    out: dict[str, Any] = {
        "capability_tag": CapabilityTag.GENERATES_TRAINED_PARAMS.value,
        "parity_train16_to_1024": {},
        "group_s4_partial_cayley": {},
    }

    # --- 1D-i: Parity trained ONLY at L=16 -> zero-shot L=16, 32, 64, 128, 256, 1024 ---
    eval_Ls = (16, 32, 64, 128, 256, 1024)
    eval_sets = {}
    for L in eval_Ls:
        g_cpu = torch.Generator(device="cpu").manual_seed(9000 + L)
        xb = torch.randint(0, 2, (1024, L), generator=g_cpu).to(device)
        yb = (xb.sum(dim=-1) & 1).long()
        eval_sets[L] = (xb, yb)

    for tag, lam_assoc in [("no_assoc_reg", 0.0), ("stasheff_assoc_reg", 2.0)]:
        seed_rows = []
        t0_all = time.perf_counter()
        for seed in range(5):
            torch.manual_seed(seed)
            model = TrainableOperadParity(d=4, h=12).to(device)
            opt = torch.optim.AdamW(model.parameters(), lr=8e-3, weight_decay=1e-4)
            steps = 700
            for st in range(steps):
                # Vectorized MPS batch at L=16 ONLY
                xb = torch.randint(0, 2, (256, 16), device=device)
                yb = (xb.sum(dim=-1) & 1).long()
                opt.zero_grad(set_to_none=True)
                loss = F.cross_entropy(model(xb), yb)
                if lam_assoc > 0.0:
                    loss = loss + lam_assoc * model.assoc_defect(256, device=device)
                loss.backward()
                opt.step()
            model.eval()
            with torch.no_grad():
                defect = float(model.assoc_defect(1024, device=device).item())
                accs = {}
                for L in eval_Ls:
                    ex, ey = eval_sets[L]
                    accs[f"L{L}"] = round(float((model(ex).argmax(-1) == ey).float().mean().item()), 5)
            seed_rows.append({"seed": seed, "assoc_defect": round(defect, 6), "accs": accs})
        sync_device(device)
        wall = round(time.perf_counter() - t0_all, 3)
        n_params = sum(p.numel() for p in model.parameters())
        summary = {}
        for L in eval_Ls:
            vals = [r["accs"][f"L{L}"] for r in seed_rows]
            summary[f"L{L}_mean"] = round(float(np.mean(vals)), 5)
            summary[f"L{L}_std"] = round(float(np.std(vals, ddof=1)), 5)
        defects = [r["assoc_defect"] for r in seed_rows]
        summary["assoc_defect_mean"] = round(float(np.mean(defects)), 6)
        summary["param_count"] = int(n_params)
        summary["train_steps"] = 700
        summary["train_wall_sec_5seeds"] = wall
        out["parity_train16_to_1024"][tag] = {"summary": summary, "seeds": seed_rows}
        print(f"  Parity operad [{tag:18s}] ({n_params} params): defect={summary['assoc_defect_mean']:.5f} | "
              f"L16={summary['L16_mean']:.4f} L64={summary['L64_mean']:.4f} L256={summary['L256_mean']:.4f} L1024={summary['L1024_mean']:.4f}")

    # --- 1D-ii: Phase 1 group_s4 (70% train / 15% val / 15% unseen test, 5 seeds) ---
    # Compare standard unstructured MLP vs Bilinear Matrix-Operad (with orthogonal rep inductive bias)
    grp_s4 = load_group_task("s4", device=device, seed=42)
    tr_p, tr_y = grp_s4.train_pairs, grp_s4.train_y
    # Build observed composition triples from training set ONLY (zero test leakage!):
    # whenever (a,b) in train, (b,c) in train, (ab, c) in train, and (a, bc) in train -> associativity already holds automatically for matrices!
    # Wait: matrix multiplication IS inherently associative ( (Ea Eb) Ec == Ea (Eb Ec) identically!),
    # whereas an unstructured MLP does NOT obey associativity! Let's compare:
    # (a) Unstructured MLP on one-hot pairs (matching Phase 1 baseline failure),
    # (b) Bilinear matrix-operad k=3 (9 params/elem, 216 params total) with vs without orthogonality reg!
    for tag, model_kind, lam_ortho in [
        ("mlp_unstructured_p1_like", "mlp", 0.0),
        ("bilinear_operad_k3_no_ortho", "mat3", 0.0),
        ("bilinear_operad_k3_ortho", "mat3", 0.5),
        ("bilinear_operad_k4_ortho", "mat4", 0.5),
    ]:
        seed_rows = []
        t0 = time.perf_counter()
        for seed in range(5):
            torch.manual_seed(seed)
            if model_kind == "mlp":
                mod: nn.Module = nn.Sequential(nn.Linear(48, 64), nn.GELU(), nn.Linear(64, 64), nn.GELU(), nn.Linear(64, 24)).to(device)
                use_p = False
            else:
                k = 3 if model_kind == "mat3" else 4
                mod = BilinearGroupOperad(order=24, k=k).to(device)
                use_p = True
            opt = torch.optim.AdamW(mod.parameters(), lr=2e-2 if use_p else 3e-3, weight_decay=1e-2)
            steps = 1200
            for _ in range(steps):
                opt.zero_grad(set_to_none=True)
                logits = mod(tr_p if use_p else grp_s4.train_x)
                loss = F.cross_entropy(logits, tr_y)
                if lam_ortho > 0.0 and isinstance(mod, BilinearGroupOperad):
                    loss = loss + lam_ortho * mod.ortho_reg()
                loss.backward()
                opt.step()
            res = grp_s4.evaluate(mod, use_pairs=use_p)
            seed_rows.append({"seed": seed, **res})
        sync_device(device)
        wall = round(time.perf_counter() - t0, 3)
        n_params = sum(p.numel() for p in mod.parameters())
        te_accs = [r["test_unseen_acc"] for r in seed_rows]
        va_accs = [r["val_acc"] for r in seed_rows]
        tr_accs = [r["train_acc"] for r in seed_rows]
        summ = {
            "param_count": int(n_params),
            "train_steps": 1200,
            "train_wall_sec_5seeds": wall,
            "train_acc_mean": round(float(np.mean(tr_accs)), 5),
            "val_acc_mean": round(float(np.mean(va_accs)), 5),
            "test_unseen_acc_mean": round(float(np.mean(te_accs)), 5),
            "test_unseen_acc_std": round(float(np.std(te_accs, ddof=1)), 5),
        }
        out["group_s4_partial_cayley"][tag] = {"summary": summ, "seeds": seed_rows}
        print(f"  Phase 1 group_s4 [{tag:28s}] ({n_params:4d} params): "
              f"train={summ['train_acc_mean']:.4f} val={summ['val_acc_mean']:.4f} "
              f"UNSEEN_TEST={summ['test_unseen_acc_mean']:.4f} +/- {summ['test_unseen_acc_std']:.4f}")
        if tag == "bilinear_operad_k4_ortho":
            # Serialize seed-4 trained orthogonal S_4 matrix-operad (int8 quantized) under GMDL02!
            with torch.no_grad():
                E_cpu = mod.E.detach().cpu().numpy()
                tau_val = float(F.softplus(mod.temp).detach().cpu().item())
                sc_q = float(np.max(np.abs(E_cpu)) / 127.0)
                q_int8 = np.clip(np.rint(E_cpu / max(sc_q, 1e-8)), -127, 127).astype(np.int8)
            gb_s4_tr = (b"RT01" + struct.pack("<6B", 2, 0, 4, 4, 1, 24)
                        + struct.pack("<2f", sc_q, tau_val) + q_int8.tobytes())
            m_tr_dec = op_reconstruct(gb_s4_tr, device="cpu")
            # Evaluate quantized reconstructed model on Phase 1 group_s4 (CPU)
            grp_cpu = load_group_task("s4", device="cpu", seed=42)
            q_eval = grp_cpu.evaluate(m_tr_dec, use_pairs=True)
            flops_est = float(1200 * len(tr_p) * (2 * 64 + 24 * 32) * 3)
            rep_tr = account_p2_model(
                method_name="trained_s4_bilinear_operad_k4_int8",
                task_name="group_s4_70_15_15",
                capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
                decoder_source=DECODER_SOURCE,
                genome_bytes=gb_s4_tr,
                reference_model=m_tr_dec,
                probe_inputs=grp_cpu.test_pairs[:16],
                compute_ledger=ComputeLedger(
                    train_steps=1200,
                    train_flops_est=flops_est,
                    search_candidates_evaluated=1,
                    train_wall_sec=round(wall / 5.0, 3),
                ),
                marginal_breakdown=MarginalBitBreakdown(
                    precision_bits=64, architecture_bits=80, constants_bits=len(q_int8.tobytes()) * 8
                ),
                device="cpu",
                verify_subprocess=True,
            )
            assert rep_tr.passed, f"Trained S_4 GMDL02 failed: {rep_tr.errors}"
            out["group_s4_trained_gmdl02"] = {
                "quantized_eval": q_eval,
                "genome_bytes_hex": gb_s4_tr.hex(),
                "accounting": rep_tr.to_dict(),
            }
            print(f"  [P2-ACCT PASS] trained_s4_bilinear_operad_k4_int8: unseen_acc={q_eval['test_unseen_acc']:.4f} | "
                  f"raw={rep_tr.marginal_genome_raw_bits}b coded={rep_tr.marginal_genome_coded_bits}b total={rep_tr.total_executable_bits}b")
    return out


def main() -> None:
    t_start = time.perf_counter()
    device = get_device("auto")
    print(f"Running H-RecTopo-1 on device={device} (PYTORCH_ENABLE_MPS_FALLBACK={os.environ.get('PYTORCH_ENABLE_MPS_FALLBACK')})")
    results = {
        "hypothesis": "H-RecTopo-1",
        "device": str(device),
        "exp1a_zero_training_exact": run_exp1a(device),
        "exp1b_obstructions_and_lyapunov_cliff": run_exp1b(device),
        "exp1c_cellular_automata_and_fractal_law": run_exp1c(device),
        "exp1d_trained_operad_associativity": run_exp1d(device),
        "total_wall_sec": round(time.perf_counter() - t_start, 3),
    }
    if device.type == "mps":
        results["peak_mps_memory_mb"] = round(torch.mps.driver_allocated_memory() / (1024 * 1024), 2)
    out_path = STREAM_DIR / "exp1_operad_ca_results.json"
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path} in {results['total_wall_sec']} s.")


if __name__ == "__main__":
    main()
