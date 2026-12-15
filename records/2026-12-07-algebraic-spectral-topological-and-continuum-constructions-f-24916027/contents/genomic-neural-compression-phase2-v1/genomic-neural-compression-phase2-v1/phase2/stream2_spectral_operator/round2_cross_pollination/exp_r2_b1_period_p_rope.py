#!/usr/bin/env python3
"""Phase 2 Round 2 Hybrid B1 — Generalized Period-p RoPE Harmonic Resonance Law (p in {2, 3, 4}).

1. Part 1 (ZERO_TRAINING_EXACT_CAPABILITY, GMDL02 clean-room verified):
   - Verifies generalized Period-p collision ceiling A_p^*(m, V) = (1/m) sum_{r=0}^{m-1} (1 - 1/(V-2))^{(p-1)r}.
   - Verifies standalone `decoder_rope_period_p.py` (<= 2.6 KiB, dual-AST clean, 72 b marginal) across
     p in {2, 3, 4} and m in {8, 16, 32, 64} tuples (L up to 256 payload tokens):
       * res_on=0 (StdRoPE) closely tracks A_p^*(m, 64).
       * res_on=1 (w = 2*pi/p) hits 100.00% EXACT across ALL p in {2, 3, 4} and ALL m in {8..64}!

2. Part 2 (Causal 3 x 4 Gradient-Trained Harmonic Resonance Matrix, 5 seeds, 0 extra params/FLOPs/bits):
   - Tasks: Period-2 (k, v), Period-3 (k, tag, v), Period-4 (k, m1, m2, v) at V=64 (m_train=8 tuples,
     zero-shot eval m_eval=(8, 16, 32, 64) tuples).
   - Treatments (replacing ONLY omega_7 = 10000^{-7/8}):
       {StdRoPE, w=2pi/2 (pi), w=2pi/3, w=2pi/4 (pi/2)}
   - Predicts exact number-theoretic divisibility resonance:
       * Diagonal (q = p): FULL resonance -> sharp ID/OOD lift + spontaneous Layer-1 QK energy lock!
       * Sub-harmonic (q | p, q < p; i.e., w=pi on p=4): PARTIAL resonance (eliminates 2/3 collisions -> lifts toward A_2^*).
       * Non-dividing / super-harmonic (q nmid p; e.g., w=2pi/3 on p=2,4; w=pi/2 on p=2,3): NO resonance!
"""
from __future__ import annotations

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
import torch.nn as nn
import torch.nn.functional as F

from harness.tasks import get_device, sync_device
from phase2.infra.p2_accounting import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    account_p2_model,
)


def exact_period_p_ceiling(m: int, V: int, p: int) -> float:
    """Exact collision ceiling for monotone single-shift (Delta = p - 1) induction heads without mod-p phase."""
    q = 1.0 - 1.0 / float(V - 2)
    return sum((q ** ((p - 1) * r)) for r in range(m)) / float(m)


class PeriodPAssociativeRecallBenchmark:
    """Structured period-p tuple associative recall: [k_0, a1_0, ..., v_0, ..., SEP, k_q] -> v_{q_idx}.

    Keys are strictly unique for m <= V-2 (and q_k strictly unique for m > V-2, zero ambiguity).
    Non-key fields (tags + values) are drawn i.i.d. uniformly from [1, V-2]; SEP = V-1.
    """

    def __init__(
        self,
        period: int,
        vocab_size: int = 64,
        train_tuples: int = 8,
        eval_tuples: tuple[int, ...] = (8, 16, 32, 64),
        device: torch.device | str = "auto",
        seed: int = 42,
    ) -> None:
        assert period >= 2 and vocab_size >= 8
        self.period = int(period)
        self.vocab_size = int(vocab_size)
        self.sep_token = self.vocab_size - 1
        self.train_tuples = int(train_tuples)
        self.eval_tuples = tuple(int(m) for m in eval_tuples)
        self.device = get_device(device) if isinstance(device, str) else device
        self.seed = int(seed)

    def sample_batch(self, batch_size: int, n_tuples: int | None = None, *, seed: int | None = None) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        m = int(n_tuples or self.train_tuples)
        p = self.period
        V = self.vocab_size - 1  # payload tokens in [1, V-1], sep = V
        n_avail = V - 1
        g = torch.Generator(device="cpu").manual_seed(int(seed)) if seed is not None else None
        B = int(batch_size)
        if m <= n_avail:
            scores = torch.rand((B, n_avail), generator=g)
            keys = scores.argsort(dim=-1)[:, :m] + 1
            q_idx = torch.randint(0, m, (B,), generator=g)
            q_k = keys[torch.arange(B), q_idx]
        else:
            q_k = torch.randint(1, V, (B,), generator=g)
            q_idx = torch.randint(0, m, (B,), generator=g)
            raw_d = torch.randint(1, V - 1, (B, m), generator=g)
            keys = torch.where(raw_d >= q_k[:, None], raw_d + 1, raw_d)
            keys[torch.arange(B), q_idx] = q_k
        # Sample p-1 non-key fields per tuple (last one is the target value v_j)
        fields = torch.randint(1, V, (B, m, p - 1), generator=g)
        q_v = fields[torch.arange(B), q_idx, -1]

        seq_len = p * m + 2
        inp = torch.zeros((B, seq_len), dtype=torch.long)
        tgt = torch.full((B, seq_len), -100, dtype=torch.long)
        msk = torch.zeros((B, seq_len), dtype=torch.bool)
        inp[:, 0 : p * m : p] = keys
        for off in range(1, p):
            inp[:, off : p * m : p] = fields[:, :, off - 1]
        inp[:, p * m] = self.sep_token
        inp[:, p * m + 1] = q_k
        tgt[:, p * m + 1] = q_v
        msk[:, p * m + 1] = True
        return inp.to(self.device), tgt.to(self.device), msk.to(self.device)

    @torch.no_grad()
    def evaluate(self, model: nn.Module, batch_size: int = 512) -> dict[str, float]:
        model.eval()
        out: dict[str, float] = {}
        for m in self.eval_tuples:
            inp, tgt, msk = self.sample_batch(batch_size, n_tuples=m, seed=self.seed + 1009 * self.period + 37 * m)
            preds = model(inp).argmax(dim=-1)
            acc = float((preds[msk] == tgt[msk]).float().mean().item())
            tag = "id" if m == self.train_tuples else f"ood_m{m}"
            out[f"{tag}_tok_acc"] = round(acc, 5)
        return out


class ResonantRoPETransformer(nn.Module):
    """Standard 2-layer SmallRoPETransformer with configurable last RoPE frequency omega_{h-1} (0 extra params/FLOPs)."""

    def __init__(self, vocab: int = 64, d_model: int = 64, n_heads: int = 4, n_layers: int = 2, d_ff: int = 128, custom_omega_last: float | None = None) -> None:
        super().__init__()
        self.d_model = d_model
        self.n_heads = n_heads
        self.hd = d_model // n_heads
        self.h = self.hd // 2
        self.custom_omega_last = custom_omega_last
        self.e = nn.Embedding(vocab, d_model)
        self.f = nn.LayerNorm(d_model)
        self.h_out = nn.Linear(d_model, vocab)
        self.b = nn.ModuleList([
            nn.ModuleList([
                nn.LayerNorm(d_model),
                nn.Linear(d_model, 3 * d_model),
                nn.Linear(d_model, d_model),
                nn.LayerNorm(d_model),
                nn.Linear(d_model, d_ff),
                nn.Linear(d_ff, d_model),
            ])
            for _ in range(n_layers)
        ])

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        dv = x.device
        x = self.e(x)
        b, n, _ = x.shape
        h = self.h
        om = (10.0 ** 4) ** (-torch.arange(float(h), device=dv) / float(h))
        if self.custom_omega_last is not None:
            om = om.clone()
            om[-1] = float(self.custom_omega_last)
        ag = torch.arange(float(n), device=dv)[:, None] * om[None, :]
        c, sn = ag.cos(), ag.sin()
        def _rt(z: torch.Tensor) -> torch.Tensor:
            return torch.cat((z[..., :h] * c - z[..., h:] * sn, z[..., :h] * sn + z[..., h:] * c), dim=-1)
        for l in self.b:
            q, k, v = l[1](l[0](x)).view(b, n, 3, self.n_heads, self.hd).permute(2, 0, 3, 1, 4)
            x = x + l[2](F.scaled_dot_product_attention(_rt(q), _rt(k), v, is_causal=True).transpose(1, 2).flatten(2))
            x = x + l[5](F.gelu(l[4](l[3](x))))
        return self.h_out(self.f(x))


@torch.no_grad()
def inspect_last_freq_energy(model: ResonantRoPETransformer) -> dict[str, float]:
    d, nh, hd, h = model.d_model, model.n_heads, model.hd, model.h
    out: dict[str, float] = {}
    for li, blk in enumerate(model.b):
        W = blk[1].weight.detach().cpu().float()
        Wq = W[:d].view(nh, hd, d)
        Wk = W[d : 2 * d].view(nh, hd, d)
        fe = np.zeros(h, dtype=np.float64)
        for hi in range(nh):
            for r in range(h):
                qr = torch.stack([Wq[hi, r], Wq[hi, r + h]], 0)
                kr = torch.stack([Wk[hi, r], Wk[hi, r + h]], 0)
                G = (qr @ kr.T).numpy().astype(np.float64)
                fe[r] += float((G * G).sum())
        out[f"l{li}_last_freq_energy_frac"] = round(float(fe[-1] / (fe.sum() + 1e-12)), 5)
    return out


def _stats(vals: list[float]) -> dict[str, float]:
    a = np.asarray(vals, dtype=np.float64)
    n = len(a)
    mean = float(a.mean())
    std = float(a.std(ddof=1)) if n > 1 else 0.0
    ci = float(stats.t.ppf(0.975, df=n - 1)) * std / math.sqrt(n) if n > 1 else 0.0
    return {"n": n, "mean": round(mean, 5), "std": round(std, 5), "ci95_half": round(ci, 5)}


def main() -> None:
    t0 = time.perf_counter()
    dev = get_device("auto")

    # =========================================================================
    # PART 1: Zero-Training Exact Period-p Compiler (GMDL02 Verified)
    # =========================================================================
    print("=== [R2-B1 Part 1] Zero-Training Exact Period-p RoPE Compiler (p=2,3,4; m=8..64 tuples) ===", flush=True)
    dec_p = R2_DIR / "decoder_rope_period_p.py"
    dec_src = dec_p.read_text(encoding="utf-8")
    spec = importlib.util.spec_from_file_location("decoder_rope_period_p", str(dec_p))
    assert spec and spec.loader
    dec_mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(dec_mod)

    zero_l = ComputeLedger(train_steps=0, train_flops_est=0, search_candidates_evaluated=1)
    exact_records: list[dict[str, Any]] = []
    V, d_model = 64, 256
    for per in (2, 3, 4):
        bm = PeriodPAssociativeRecallBenchmark(per, vocab_size=V, train_tuples=8, eval_tuples=(8, 16, 32, 64), device=torch.device("cpu"))
        px, _, _ = bm.sample_batch(4, n_tuples=8, seed=0)
        th = {f"m={m}": round(exact_period_p_ceiling(m, V, per) * 100.0, 2) for m in (8, 16, 32, 64)}
        for ro, tag in [(0, f"StdRoPE_p{per}"), (1, f"Resonant2pi_p{per}")]:
            gb = struct.pack("<2H5B", V, d_model, per, ro, V - 1, 15, 35)
            ref = dec_mod.reconstruct(gb, device="cpu")
            ev = bm.evaluate(ref, batch_size=512)
            rep = account_p2_model(
                method_name=f"R2B1_{tag}", task_name=f"period{per}_ar_V64",
                capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
                decoder_source=dec_src, genome_bytes=gb, reference_model=ref, probe_inputs=px,
                compute_ledger=zero_l,
                marginal_breakdown=MarginalBitBreakdown(architecture_bits=56, constants_bits=16),
                verify_subprocess=True,
            )
            assert rep.passed, f"FAILED {tag}: {rep.errors}"
            if ro == 1:
                assert all(v == 1.0 for v in ev.values()), f"Expected 100% for {tag}, got {ev}"
            sm = {f"m={m}": round(ev["id_tok_acc" if m == 8 else f"ood_m{m}_tok_acc"] * 100.0, 2) for m in (8, 16, 32, 64)}
            exact_records.append({
                "period": per, "res_on": ro, "tag": tag, "summary_pct": sm,
                "theory_ceiling_pct": th, "metrics": ev, "accounting": rep.to_dict(),
            })
            print(f"  PASS {tag:20s} | marg={rep.marginal_genome_total_bits:2d}b tot={rep.total_executable_bits:5d}b | {sm}", flush=True)
            if ro == 0:
                print(f"       {'Theory A_p*(m,64)':20s} | {' ':18s}| {th}", flush=True)

    # =========================================================================
    # PART 2: Causal 3 x 4 Gradient-Trained Harmonic Resonance Matrix (5 seeds)
    # =========================================================================
    print("\n=== [R2-B1 Part 2] Causal 3 x 4 Trained-Transformer Resonance Matrix (5 seeds, 0 extra params/FLOPs/bits) ===", flush=True)
    treatments: list[tuple[str, float | None]] = [
        ("StdRoPE", None),
        ("w_2pi_2_pi", math.pi),
        ("w_2pi_3", 2.0 * math.pi / 3.0),
        ("w_2pi_4_pi2", math.pi / 2.0),
    ]
    seeds = (0, 1, 2, 3, 4)
    steps = 2200
    matrix_runs: dict[str, dict[str, list[dict[str, Any]]]] = {}
    matrix_summary: dict[str, Any] = {}

    for per in (2, 3, 4):
        pkey = f"period_{per}"
        matrix_runs[pkey] = {}
        matrix_summary[pkey] = {
            "theory_ceiling": {f"m={m}": round(exact_period_p_ceiling(m, V, per), 5) for m in (8, 16, 32, 64)},
            "treatments": {},
            "vs_std_welch_mwu": {},
        }
        bm = PeriodPAssociativeRecallBenchmark(per, vocab_size=V, train_tuples=8, eval_tuples=(8, 16, 32, 64), device=dev, seed=42)
        print(f"\n  --- Task: Period-{per} (m_train=8 tuples -> L_train={8*per}; m_eval=8,16,32,64) ---", flush=True)
        for tname, om_last in treatments:
            t_rows: list[dict[str, Any]] = []
            for seed in seeds:
                # IDENTICAL init & IDENTICAL data stream across all 4 treatments for each (per, seed)!
                torch.manual_seed(77000 + 1000 * per + seed)
                t_s = time.perf_counter()
                model = ResonantRoPETransformer(vocab=V, d_model=64, n_heads=4, n_layers=2, d_ff=128, custom_omega_last=om_last).to(dev)
                opt = torch.optim.AdamW(model.parameters(), lr=4e-3, weight_decay=1e-2)
                sch = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=2e-4)
                model.train()
                for st in range(steps):
                    inp, tgt, msk = bm.sample_batch(256, n_tuples=8, seed=200000 * per + 10000 * seed + st)
                    opt.zero_grad(set_to_none=True)
                    loss = F.cross_entropy(model(inp)[msk], tgt[msk])
                    loss.backward()
                    torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                    opt.step()
                    sch.step()
                sync_device(dev)
                dt = time.perf_counter() - t_s
                ev = bm.evaluate(model, batch_size=512)
                diag = inspect_last_freq_energy(model)
                t_rows.append({"seed": seed, "metrics": ev, "diagnostics": diag, "wall_sec": round(dt, 2)})
            matrix_runs[pkey][tname] = t_rows
            m_keys = ["id_tok_acc", "ood_m16_tok_acc", "ood_m32_tok_acc", "ood_m64_tok_acc"]
            tsum = {mk: _stats([r["metrics"][mk] for r in t_rows]) for mk in m_keys}
            tsum["l1_last_freq_energy_frac"] = _stats([r["diagnostics"]["l1_last_freq_energy_frac"] for r in t_rows])
            tsum["l0_last_freq_energy_frac"] = _stats([r["diagnostics"]["l0_last_freq_energy_frac"] for r in t_rows])
            matrix_summary[pkey]["treatments"][tname] = tsum
            print(
                f"    {tname:13s} | m8(ID)={tsum['id_tok_acc']['mean']*100:5.2f}±{tsum['id_tok_acc']['std']*100:4.2f}% "
                f"| m16={tsum['ood_m16_tok_acc']['mean']*100:5.2f}% m32={tsum['ood_m32_tok_acc']['mean']*100:5.2f}% m64={tsum['ood_m64_tok_acc']['mean']*100:5.2f}% "
                f"| rho_L1={tsum['l1_last_freq_energy_frac']['mean']:.3f} | {sum(r['wall_sec'] for r in t_rows):.1f}s",
                flush=True,
            )

        # Pairwise Welch/MWU of each resonant treatment vs StdRoPE on the same Period-p task
        std_rows = matrix_runs[pkey]["StdRoPE"]
        for tname, _ in treatments[1:]:
            t_rows = matrix_runs[pkey][tname]
            cmp_d: dict[str, Any] = {}
            for mk in ("id_tok_acc", "ood_m16_tok_acc", "ood_m32_tok_acc", "ood_m64_tok_acc"):
                av = [r["metrics"][mk] for r in t_rows]
                bv = [r["metrics"][mk] for r in std_rows]
                t_st, p_w = stats.ttest_ind(av, bv, equal_var=False)
                _, p_u = stats.mannwhitneyu(av, bv, alternative="two-sided")
                cmp_d[mk] = {
                    "lift_pp": round((float(np.mean(av)) - float(np.mean(bv))) * 100.0, 2),
                    "welch_p": round(float(p_w), 6) if math.isfinite(float(p_w)) else None,
                    "mwu_p": round(float(p_u), 6),
                }
            matrix_summary[pkey]["vs_std_welch_mwu"][tname] = cmp_d

    out = {
        "suite": "phase2_round2_b1_period_p_rope_resonance",
        "device": str(dev),
        "decoder_period_p": {
            "path": "phase2/stream2_spectral_operator/round2_cross_pollination/decoder_rope_period_p.py",
            "raw_bytes": len(dec_src.encode()),
        },
        "exact_zero_training_records": exact_records,
        "resonance_matrix_summary": matrix_summary,
        "resonance_matrix_runs": matrix_runs,
        "wall_sec": round(time.perf_counter() - t0, 2),
    }
    out_p = R2_DIR / "r2_b1_period_p_resonance.json"
    out_p.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\n=== R2-B1 COMPLETE ({out['wall_sec']}s) -> {out_p} ===", flush=True)


if __name__ == "__main__":
    main()
