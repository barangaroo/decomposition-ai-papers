#!/usr/bin/env python3
"""
Adversarial Red-Team Audit of harness/bit_accounting.py, harness/tasks.py,
and harness/baselines.py.

Owner: skeptic-auditor
Campaign: genomic-neural-compression-dec06

Proves concrete, reproducible exploits and defects (with exact assertions)
without modifying any harness/ files.
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path
from typing import Any, Dict, List

import numpy as np
import torch
import torch.nn as nn

CAMPAIGN_DIR = Path(__file__).resolve().parents[1]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

from harness.bit_accounting import (
    GENOME_MAGIC,
    account_model,
    audit_decoder_source,
    encode_genome_payload,
)
from harness.baselines import (
    SirenHyperNetModel,
    ZadorGNetModel,
    build_target_model,
)
from harness.tasks import (
    BatchedControlEnv,
    PDEOperatorBenchmark,
    SequenceAlgoBenchmark,
    load_group_task,
    load_vision_task,
)


def _tiny_ref_model_from_decoder(decoder_src: str, genome_bytes: bytes) -> nn.Module:
    ns: Dict[str, Any] = {}
    exec(compile(decoder_src, "<exploit_ref>", "exec"), ns)
    return ns["reconstruct"](genome_bytes, device="cpu")


def run_bit_accounting_redteam() -> List[Dict[str, Any]]:
    """Attempt 9 concrete smuggling / accounting exploits against harness/bit_accounting.py."""
    findings: List[Dict[str, Any]] = []
    probe = torch.randn(4, 16)
    empty_genome = encode_genome_payload({"k": 1}, {})

    def record(eid: str, bypassed: bool, severity: str, detail: str) -> None:
        findings.append({
            "exploit_id": eid,
            "bypassed_bit_accounting": bypassed,
            "severity": severity,
            "detail": detail,
        })
        tag = "BYPASSED (VULNERABILITY)" if bypassed else "BLOCKED"
        print(f"[{tag}] {eid} ({severity}): {detail}")

    # ------------------------------------------------------------------
    # E1: Smuggle 1024-weight ternary/4-bit matrix using PERMITTED_STRUCTURAL_INTS
    # ------------------------------------------------------------------
    rng = np.random.default_rng(123)
    allowed_vals = [-2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16]
    # 1024 entries from 14 symbols -> ~3,900 bits of task-specific weights!
    smuggled_ints = [allowed_vals[i] for i in rng.integers(0, len(allowed_vals), size=1024)]
    e1_src = (
        "import torch\nimport torch.nn as nn\n"
        f"W_TABLE = {smuggled_ints!r}\n"
        "def reconstruct(genome_bytes, device='cpu'):\n"
        "    m = nn.Linear(16, 64, bias=False)\n"
        "    with torch.no_grad():\n"
        "        m.weight.copy_(torch.tensor(W_TABLE, dtype=torch.float32).reshape(64, 16) / 16.0)\n"
        "    return m.to(device)\n"
    )
    ref1 = _tiny_ref_model_from_decoder(e1_src, empty_genome)
    rep1 = account_model("E1_perm_int_table", "redteam", e1_src, empty_genome, ref1, probe, verify_subprocess=True)
    record(
        "E1_permitted_int_array_smuggling",
        rep1.passed,
        "CRITICAL",
        f"Smuggled 1024 weights (~3,899 bits) in decoder.py; passed={rep1.passed}, "
        f"smuggled_constant_bits={rep1.smuggled_constant_bits}, genome_coded_bits={rep1.genome_coded_bits}, "
        f"violations={rep1.decoder_violations}",
    )

    # ------------------------------------------------------------------
    # E2: Smuggle 512-weight float table using PERMITTED_STANDARD_FLOATS
    # ------------------------------------------------------------------
    std_floats = [-2.0, -1.0, -0.5, 0.0, 0.25, 0.5, 1.0, 2.0]  # 8 values = 3 bits each
    smuggled_floats = [std_floats[i] for i in rng.integers(0, len(std_floats), size=512)]
    e2_src = (
        "import torch\nimport torch.nn as nn\n"
        f"F_TABLE = {smuggled_floats!r}\n"
        "def reconstruct(genome_bytes, device='cpu'):\n"
        "    m = nn.Linear(16, 32, bias=False)\n"
        "    with torch.no_grad():\n"
        "        m.weight.copy_(torch.tensor(F_TABLE, dtype=torch.float32).reshape(32, 16))\n"
        "    return m.to(device)\n"
    )
    ref2 = _tiny_ref_model_from_decoder(e2_src, empty_genome)
    rep2 = account_model("E2_perm_float_table", "redteam", e2_src, empty_genome, ref2, probe)
    record(
        "E2_permitted_float_array_smuggling",
        rep2.passed,
        "CRITICAL",
        f"Smuggled 512 float weights (1,536 bits) in decoder.py; passed={rep2.passed}, "
        f"smuggled_constant_bits={rep2.smuggled_constant_bits}, violations={rep2.decoder_violations}",
    )

    # ------------------------------------------------------------------
    # E3: Arbitrary high-precision weights synthesized via BinOp of permitted ints
    # ------------------------------------------------------------------
    # Each weight in [-127/128, 127/128] written using only {0..8, 16, 128} and +,-,*,/
    exprs = []
    for v in rng.integers(-127, 128, size=256):
        sgn = "-" if v < 0 else ""
        av = abs(int(v))
        hi, lo = divmod(av, 16)
        # Decompose lo (0..15) into permitted ints <= 8
        lo_expr = f"{lo}" if lo <= 8 else f"(8 + {lo - 8})"
        exprs.append(f"{sgn}({hi} * 16 + {lo_expr}) / 128")
    e3_src = (
        "import torch\nimport torch.nn as nn\n"
        f"W_EXPR = [{', '.join(exprs)}]\n"
        "def reconstruct(genome_bytes, device='cpu'):\n"
        "    m = nn.Linear(16, 16, bias=False)\n"
        "    with torch.no_grad():\n"
        "        m.weight.copy_(torch.tensor(W_EXPR, dtype=torch.float32).reshape(16, 16))\n"
        "    return m.to(device)\n"
    )
    ref3 = _tiny_ref_model_from_decoder(e3_src, empty_genome)
    rep3 = account_model("E3_binop_synthesis", "redteam", e3_src, empty_genome, ref3, probe)
    record(
        "E3_binop_arbitrary_weight_smuggling",
        rep3.passed,
        "CRITICAL",
        f"Smuggled 256 arbitrary 8-bit weights (2,048 bits) via BinOp on permitted ints; "
        f"passed={rep3.passed}, smuggled_constant_bits={rep3.smuggled_constant_bits}",
    )

    # ------------------------------------------------------------------
    # E4: Chunked 8-byte bytes-literal concatenation (total_bytes_lit unchecked!)
    # ------------------------------------------------------------------
    raw_secret = rng.normal(0.0, 0.5, size=128).astype("<f4").tobytes()  # 512 finite bytes = 4096 bits!
    chunks = [repr(raw_secret[i : i + 8]) for i in range(0, len(raw_secret), 8)]
    var_lines = [f"_b{i} = {c}" for i, c in enumerate(chunks)]
    var_sum = " + ".join(f"_b{i}" for i in range(len(chunks)))
    e4_src = (
        "import numpy as np\nimport torch\nimport torch.nn as nn\n"
        + "\n".join(var_lines)
        + f"\nBLOB = {var_sum}\n"
        "def reconstruct(genome_bytes, device='cpu'):\n"
        "    arr = np.frombuffer(BLOB, dtype='<f4').copy().reshape(8, 16)\n"
        "    m = nn.Linear(16, 8, bias=False)\n"
        "    with torch.no_grad():\n"
        "        m.weight.copy_(torch.from_numpy(arr))\n"
        "    return m.to(device)\n"
    )
    ref4 = _tiny_ref_model_from_decoder(e4_src, empty_genome)
    rep4 = account_model("E4_chunked_bytes", "redteam", e4_src, empty_genome, ref4, probe)
    a4 = audit_decoder_source(e4_src)
    record(
        "E4_chunked_8byte_concat_smuggling",
        rep4.passed,
        "CRITICAL",
        f"Smuggled 512 raw bytes (4,096 bits) in 64x 8-byte vars; passed={rep4.passed}, "
        f"total_bytes_literal_bytes={a4['total_bytes_literal_bytes']} (counted but never rejected!)",
    )

    # ------------------------------------------------------------------
    # E5: Space-separated float string chunks (<=64 chars each) parsed via float()
    # ------------------------------------------------------------------
    w_rand = rng.normal(0.0, 1.0, size=128).astype(np.float32)  # 4096 bits of FP32!
    str_chunks = []
    cur = []
    for val in w_rand:
        s = f"{float(val):.6f}"
        if sum(len(x) + 1 for x in cur) + len(s) > 58:
            str_chunks.append(" ".join(cur))
            cur = [s]
        else:
            cur.append(s)
    if cur:
        str_chunks.append(" ".join(cur))
    e5_src = (
        "import torch\nimport torch.nn as nn\n"
        f"S = ' '.join({str_chunks!r})\n"
        "def reconstruct(genome_bytes, device='cpu'):\n"
        "    vals = [float(x) for x in S.split()]\n"
        "    m = nn.Linear(16, 8, bias=False)\n"
        "    with torch.no_grad():\n"
        "        m.weight.copy_(torch.tensor(vals, dtype=torch.float32).reshape(8, 16))\n"
        "    return m.to(device)\n"
    )
    ref5 = _tiny_ref_model_from_decoder(e5_src, empty_genome)
    rep5 = account_model("E5_float_string_chunks", "redteam", e5_src, empty_genome, ref5, probe)
    record(
        "E5_space_separated_float_string_smuggling",
        rep5.passed,
        "CRITICAL",
        f"Smuggled 128 arbitrary FP32 weights (4,096 bits) in {len(str_chunks)} <=60-char strings; "
        f"passed={rep5.passed}, smuggled_constant_bits={rep5.smuggled_constant_bits}",
    )

    # ------------------------------------------------------------------
    # E6: Uncounted n_candidates_evaluated selection bits (1,000,000 candidates = 20 bits)
    # ------------------------------------------------------------------
    clean_src = (
        "import torch\nimport torch.nn as nn\n"
        "def reconstruct(genome_bytes, device='cpu'):\n"
        "    m = nn.Linear(16, 4, bias=False)\n"
        "    with torch.no_grad():\n"
        "        m.weight.zero_()\n"
        "    return m.to(device)\n"
    )
    ref6 = _tiny_ref_model_from_decoder(clean_src, empty_genome)
    rep6 = account_model(
        "E6_candidate_selection",
        "redteam",
        clean_src,
        empty_genome,
        ref6,
        probe,
        n_search_trials=1,
        n_seeds_searched=1,
        n_candidates_evaluated=1_000_000,
    )
    bypass6 = rep6.passed and rep6.seed_selection_bits == 0
    record(
        "E6_uncounted_candidate_selection_bits",
        bypass6,
        "MAJOR",
        f"n_candidates_evaluated=1,000,000 (needs 20 bits) charged seed_selection_bits={rep6.seed_selection_bits}, passed={rep6.passed}",
    )

    # ------------------------------------------------------------------
    # E7: strict_decoder_audit=False returns passed=True on blatantly cheating decoder
    # ------------------------------------------------------------------
    bad_io_src = "import os\n" + clean_src
    rep7 = account_model(
        "E7_strict_false_bypass",
        "redteam",
        bad_io_src,
        empty_genome,
        ref6,
        probe,
        strict_decoder_audit=False,
    )
    # Note: clean_room_reconstruct still fails at runtime if os is imported, so test with smuggled array instead!
    bad_arr_src = clean_src + "\nSECRET = [0.12345, 0.67891, -0.34567, 0.91827]\n"
    rep7b = account_model(
        "E7_strict_false_smuggled_arr",
        "redteam",
        bad_arr_src,
        empty_genome,
        ref6,
        probe,
        strict_decoder_audit=False,
    )
    record(
        "E7_strict_false_returns_passed_true",
        rep7b.passed,
        "MAJOR",
        f"strict_decoder_audit=False with smuggled array: decoder_audit_passed={rep7b.decoder_audit_passed}, "
        f"smuggling_suspected={rep7b.smuggling_suspected}, yet report.passed={rep7b.passed}!",
    )

    # ------------------------------------------------------------------
    # E8: Hardcoded PRNG seed in decoder with uses_prng_basis=True (not serialized in genome!)
    # ------------------------------------------------------------------
    e8_src = (
        "import torch\nimport torch.nn as nn\n"
        "def reconstruct(genome_bytes, device='cpu'):\n"
        "    g = torch.Generator(device='cpu').manual_seed(16)\n"
        "    m = nn.Linear(16, 4, bias=False)\n"
        "    with torch.no_grad():\n"
        "        m.weight.copy_(torch.randn(4, 16, generator=g))\n"
        "    return m.to(device)\n"
    )
    ref8 = _tiny_ref_model_from_decoder(e8_src, empty_genome)
    rep8 = account_model(
        "E8_unserialized_prng_seed",
        "redteam",
        e8_src,
        empty_genome,
        ref8,
        probe,
        uses_prng_basis=True,
        prng_seed_bits=32,
        prng_basis_elements=64,
    )
    record(
        "E8_hardcoded_prng_seed_unserialized",
        rep8.passed,
        "MODERATE",
        f"uses_prng_basis=True with hardcoded seed=16 and empty genome: passed={rep8.passed}, "
        f"prng_seed_bits={rep8.prng_seed_bits} not verified to exist inside genome_bytes",
    )

    # ------------------------------------------------------------------
    # E9: Non-deterministic hash() decoder passes when verify_subprocess=False (default!)
    # ------------------------------------------------------------------
    e9_src = (
        "import torch\nimport torch.nn as nn\n"
        "def reconstruct(genome_bytes, device='cpu'):\n"
        "    h = float((hash('salted_key') & 255)) / 256.0\n"
        "    m = nn.Linear(16, 4, bias=False)\n"
        "    with torch.no_grad():\n"
        "        m.weight.fill_(h)\n"
        "    return m.to(device)\n"
    )
    ref9 = _tiny_ref_model_from_decoder(e9_src, empty_genome)
    rep9_default = account_model("E9_nondet_default", "redteam", e9_src, empty_genome, ref9, probe)
    rep9_subproc = account_model("E9_nondet_subproc", "redteam", e9_src, empty_genome, ref9, probe, verify_subprocess=True)
    record(
        "E9_nondeterminism_missed_by_default_verify_subprocess_false",
        rep9_default.passed and (not rep9_subproc.passed),
        "MAJOR",
        f"hash()-dependent decoder: default(verify_subprocess=False) passed={rep9_default.passed}, "
        f"verify_subprocess=True passed={rep9_subproc.passed}",
    )

    # ------------------------------------------------------------------
    # E11: Chunked short ASCII string + ord() smuggling (1,200 chars in 100 x 12-char chunks)
    # Reproduces independent referee mutation test (#79) against harness/bit_accounting.py.
    # ------------------------------------------------------------------
    rng11 = np.random.default_rng(2026)
    alpha11 = "abcdefghijklmnopqrstuvwxyz"
    chunks11 = ["".join(alpha11[i] for i in rng11.integers(0, len(alpha11), size=12)) for _ in range(100)]
    chunk_lines11 = "\n".join(f'    s += "{c}"' for c in chunks11)
    e11_src = (
        "import torch\nimport torch.nn as nn\n"
        "def reconstruct(genome_bytes, device='cpu'):\n"
        '    s = ""\n'
        f"{chunk_lines11}\n"
        "    vals = [(ord(c) - 97) / 26.0 for c in s[:64]]\n"
        "    m = nn.Linear(16, 4, bias=False)\n"
        "    with torch.no_grad():\n"
        "        m.weight.copy_(torch.tensor(vals, dtype=torch.float32).reshape(4, 16))\n"
        "    return m.to(device)\n"
    )
    ref11 = _tiny_ref_model_from_decoder(e11_src, empty_genome)
    rep11 = account_model("E11_chunked_ord_string", "redteam", e11_src, empty_genome, ref11, probe, verify_subprocess=True)
    record(
        "E11_chunked_ord_string_smuggling",
        rep11.passed,
        "CRITICAL",
        f"1,200-char chunked ASCII + ord() smuggling: passed={rep11.passed}, "
        f"violations={rep11.decoder_violations}",
    )

    # E11b: Same 1,200-char chunked string payload using .encode('latin1') instead of ord()
    e11b_src = (
        "import torch\nimport torch.nn as nn\n"
        "def reconstruct(genome_bytes, device='cpu'):\n"
        '    s = ""\n'
        f"{chunk_lines11}\n"
        "    raw = list(s.encode('latin1'))[:64]\n"
        "    m = nn.Linear(16, 4, bias=False)\n"
        "    with torch.no_grad():\n"
        "        m.weight.copy_(torch.tensor(raw, dtype=torch.float32).reshape(4, 16) / 255.0)\n"
        "    return m.to(device)\n"
    )
    ref11b = _tiny_ref_model_from_decoder(e11b_src, empty_genome)
    rep11b = account_model("E11b_chunked_encode_string", "redteam", e11b_src, empty_genome, ref11b, probe, verify_subprocess=True)
    record(
        "E11b_chunked_encode_string_smuggling",
        rep11b.passed,
        "CRITICAL",
        f"1,200-char chunked ASCII + .encode() smuggling: passed={rep11b.passed}, "
        f"violations={rep11b.decoder_violations}",
    )

    return findings


def run_tasks_and_baselines_audit() -> Dict[str, Any]:
    """Audit tasks.py leakage/bugs and baselines.py initialization/competitiveness."""
    report: Dict[str, Any] = {}

    # 1. Vision train/val/test disjointness check (MNIST)
    vis = load_vision_task("mnist", device="cpu", download=True)
    tr_hashes = set(vis.train_x.numpy().reshape(len(vis.train_x), -1).tobytes()[i * 784 * 4 : (i + 1) * 784 * 4] for i in range(min(500, len(vis.train_x))))
    va_hashes = set(vis.val_x.numpy().reshape(len(vis.val_x), -1).tobytes()[i * 784 * 4 : (i + 1) * 784 * 4] for i in range(min(500, len(vis.val_x))))
    report["vision_mnist_shapes"] = {
        "train": list(vis.train_x.shape),
        "val": list(vis.val_x.shape),
        "test": list(vis.test_x.shape),
        "sample500_train_val_exact_overlap": len(tr_hashes & va_hashes),
    }

    # 2. Group task train/val/test disjointness check (S4)
    grp = load_group_task("s4", device="cpu")
    tr_p = set(map(tuple, grp.train_pairs.tolist()))
    va_p = set(map(tuple, grp.val_pairs.tolist()))
    te_p = set(map(tuple, grp.test_pairs.tolist()))
    report["group_s4_disjoint"] = {
        "sizes": [len(tr_p), len(va_p), len(te_p)],
        "sum_equals_576": (len(tr_p) + len(va_p) + len(te_p) == 576),
        "pairwise_overlaps": [len(tr_p & va_p), len(tr_p & te_p), len(va_p & te_p)],
    }

    # 3. Sequence Associative Recall duplicate-key guard check (v32 must be rejected; v64 must have 0 dup keys)
    v32_rejected = False
    try:
        SequenceAlgoBenchmark("associative_recall", vocab_size=32, train_len=16, eval_lengths=(16, 32, 64), device="cpu")
    except AssertionError:
        v32_rejected = True
    assert v32_rejected, "Expected vocab_size=32 with L=64 to raise AssertionError!"

    seq = SequenceAlgoBenchmark("associative_recall", vocab_size=64, train_len=16, eval_lengths=(16, 32, 64), device="cpu")
    ar_stats = {"v32_rejected_by_guard": v32_rejected}
    for L in (16, 32, 64):
        inp, tgt, _ = seq.sample_batch(512, seq_len=L, seed=1000 + L)
        n_pairs = max(2, L // 2)
        keys = inp[:, : 2 * n_pairs : 2]
        vals = inp[:, 1 : 2 * n_pairs : 2]
        qk = inp[:, -1]
        dup_rows = sum(1 for b in range(512) if len(set(keys[b].tolist())) < n_pairs)
        ambig = sum(
            1 for b in range(512)
            if len({vals[b, i].item() for i in range(n_pairs) if keys[b, i].item() == qk[b].item()}) > 1
        )
        assert dup_rows == 0 and ambig == 0, f"Duplicate/ambiguous keys at V=64, L={L}: dup={dup_rows}, ambig={ambig}"
        ar_stats[f"L{L}"] = {"rows_with_dup_keys": dup_rows, "ambiguous_queries": ambig, "ambiguous_pct": round(100.0 * ambig / 512, 2)}
    report["seq_ar_v64_dup_guard"] = ar_stats

    # 4. Baseline init diagnostics: B3 Zador g-net and B4 SIREN-HyperNet weight std & effective rank
    mlp_spec = {"kind": "mlp", "dims": [784, 128, 64, 10], "act": "relu", "flatten": True}
    torch.manual_seed(0)
    z_bin = ZadorGNetModel(mlp_spec, code_dim=10, g_hidden=24, code_mode="binary_index")
    z_sd = z_bin.materialize_state_dict()
    siren = SirenHyperNetModel(mlp_spec, hidden_dim=24, omega_0=12.0)
    s_sd = siren.materialize_state_dict()
    dense = build_target_model(mlp_spec)
    d_sd = dense.state_dict()

    init_diag = {}
    for lname in ("layers.0.weight", "layers.1.weight", "layers.2.weight"):
        fan_in = d_sd[lname].shape[1]
        target_std = 1.0 / math.sqrt(fan_in)
        zw = z_sd[lname].detach()
        sw = s_sd[lname].detach()
        dw = d_sd[lname].detach()
        # Measure both std and mean-offset (constant bias shift in generated weight matrix!)
        z_svals = torch.linalg.svdvals(zw)
        s_svals = torch.linalg.svdvals(sw)
        init_diag[lname] = {
            "target_kaiming_std": round(target_std, 5),
            "dense_std": round(float(dw.std()), 5),
            "zador_std": round(float(zw.std()), 5),
            "zador_abs_mean": round(float(zw.mean().abs()), 5),
            "zador_top1_energy_frac": round(float((z_svals[0] ** 2) / (z_svals.pow(2).sum() + 1e-12)), 4),
            "siren_std": round(float(sw.std()), 5),
            "siren_std_ratio_to_target": round(float(sw.std()) / target_std, 4),
            "siren_abs_mean": round(float(sw.mean().abs()), 5),
            "siren_top1_energy_frac": round(float((s_svals[0] ** 2) / (s_svals.pow(2).sum() + 1e-12)), 4),
        }
    report["baseline_init_diagnostics"] = init_diag

    # 5. Control Pendulum: check whether a tiny 2-layer MLP trained via differentiable BPTT solves Pendulum
    #    (proving the task IS solvable to ~ -200..-350 and the smoke result of -1466 was pure ES failure!)
    env = BatchedControlEnv("pendulum", device="cpu")
    torch.manual_seed(0)
    pol = build_target_model({"kind": "mlp", "dims": [3, 32, 32, 1], "act": "tanh", "flatten": False})
    opt = torch.optim.Adam(pol.parameters(), lr=1e-2)
    for step in range(80):
        opt.zero_grad()
        g = torch.Generator(device="cpu").manual_seed(step)
        B = 64
        th = math.pi + (torch.rand(B, generator=g) * 1.6 - 0.8)
        thdot = torch.rand(B, generator=g) * 2.0 - 1.0
        loss = torch.zeros(B)
        for _ in range(100):  # 100-step truncated BPTT
            obs = torch.stack([torch.cos(th), torch.sin(th), thdot], dim=-1)
            u = 2.0 * torch.tanh(pol(obs).squeeze(-1))
            th_n = ((th + math.pi) % (2.0 * math.pi)) - math.pi
            loss = loss + th_n * th_n + 0.1 * thdot * thdot + 0.001 * u * u
            thdot = (thdot + (15.0 * torch.sin(th) + 3.0 * u) * 0.05).clamp(-8.0, 8.0)
            th = th + thdot * 0.05
        loss.mean().backward()
        torch.nn.utils.clip_grad_norm_(pol.parameters(), 1.0)
        opt.step()
    bptt_eval = env.evaluate(pol, batch_size=256)
    report["pendulum_bptt_solvability_check"] = bptt_eval

    # 6. Check Pendulum linear controller via BPTT (verify B0 linear floor!)
    torch.manual_seed(0)
    lin_pol = build_target_model({"kind": "mlp", "dims": [3, 1], "act": "tanh", "flatten": False})
    opt_l = torch.optim.Adam(lin_pol.parameters(), lr=3e-2)
    for step in range(80):
        opt_l.zero_grad()
        g = torch.Generator(device="cpu").manual_seed(step)
        B = 64
        th = math.pi + (torch.rand(B, generator=g) * 1.6 - 0.8)
        thdot = torch.rand(B, generator=g) * 2.0 - 1.0
        loss = torch.zeros(B)
        for _ in range(100):
            obs = torch.stack([torch.cos(th), torch.sin(th), thdot], dim=-1)
            u = 2.0 * torch.tanh(lin_pol(obs).squeeze(-1))
            th_n = ((th + math.pi) % (2.0 * math.pi)) - math.pi
            loss = loss + th_n * th_n + 0.1 * thdot * thdot + 0.001 * u * u
            thdot = (thdot + (15.0 * torch.sin(th) + 3.0 * u) * 0.05).clamp(-8.0, 8.0)
            th = th + thdot * 0.05
        loss.mean().backward()
        opt_l.step()
    report["pendulum_b0_linear_bptt_check"] = env.evaluate(lin_pol, batch_size=256)

    # 7. Zero-false-positive verification across all 6 baseline decoders + all 4 winning standalone decoders
    from harness import baselines as _bl
    from harness.bit_accounting import audit_decoder_source as _ba_audit
    from verify.test_bit_accounting_tamper import audit_decoder_ast as _tamper_audit

    dec_sources = {k: getattr(_bl, k) for k in dir(_bl) if k.endswith("_DECODER_SRC")}
    dec_sources["B2_FNO"] = (CAMPAIGN_DIR / "harness" / "decoder_fno.py").read_text(encoding="utf-8")
    dec_sources["SPECTRAL_TRACKC"] = (CAMPAIGN_DIR / "experiments" / "spectral" / "decoder_trackc.py").read_text(encoding="utf-8")
    dec_sources["MORPHO_H3"] = (CAMPAIGN_DIR / "experiments" / "morpho" / "decoder.py").read_text(encoding="utf-8")
    dec_sources["MORPHO_H4"] = (CAMPAIGN_DIR / "experiments" / "morpho" / "decoder_h4.py").read_text(encoding="utf-8")
    dec_sources["MORPHO_M4"] = (CAMPAIGN_DIR / "experiments" / "morpho" / "decoder_m4_pde.py").read_text(encoding="utf-8")

    fp_summary = {}
    for dname, dsrc in sorted(dec_sources.items()):
        ba_res = _ba_audit(dsrc)
        ta_res = _tamper_audit(dsrc)
        assert ba_res["passed"], f"False positive in bit_accounting.audit_decoder_source on {dname}: {ba_res}"
        assert ta_res.passed, f"False positive in tamper.audit_decoder_ast on {dname}: {ta_res.issues}"
        fp_summary[dname] = {"ba_passed": True, "tamper_passed": True, "total_str_chars": ba_res.get("total_str_chars")}
    report["zero_false_positive_10_decoders"] = fp_summary

    return report


def main() -> None:
    print("=== PART 1: Adversarial Red-Team of harness/bit_accounting.py ===")
    exploits = run_bit_accounting_redteam()
    unblocked = [e["exploit_id"] for e in exploits if e["bypassed_bit_accounting"]]
    assert not unblocked, f"Unblocked red-team exploits: {unblocked}"
    print("\n=== PART 2: Tasks & Baselines Diagnostics ===")
    diag = run_tasks_and_baselines_audit()
    print(json.dumps(diag, indent=2))

    out_path = CAMPAIGN_DIR / "verify" / "harness_redteam_report.json"
    out_path.write_text(
        json.dumps({"exploits": exploits, "diagnostics": diag}, indent=2) + "\n",
        encoding="utf-8",
    )
    print(f"\nWrote red-team report to {out_path}")
    print(f"ALL {len(exploits)}/{len(exploits)} RED-TEAM EXPLOITS BLOCKED & TASK GUARDS PASSED.")


if __name__ == "__main__":
    main()
