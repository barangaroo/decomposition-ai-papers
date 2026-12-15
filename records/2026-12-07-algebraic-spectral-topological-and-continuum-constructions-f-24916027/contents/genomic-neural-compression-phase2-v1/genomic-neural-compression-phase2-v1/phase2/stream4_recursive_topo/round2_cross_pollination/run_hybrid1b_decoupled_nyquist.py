#!/usr/bin/env python3
"""Phase 2 Round 2 — Hybrid 1B Mechanistic Cure:
Decoupled Nyquist Delta-Basis (`fg & 16`) vs Smooth Legendre `H4_Q4_ord2 + NyquistPi`.

Diagnoses and tests the exact cure for the bimodal Legendre-discontinuity saddle observed
in Hybrid 1 (`run_hybrid1_h4_nyquist.py`), where smooth Legendre polynomials across r=0..7
coupled the discontinuous Nyquist parity spike (omega_7 = pi) into the smooth geometric band
(r=0..6), trapping 3/5 seeds of `H4_Q4_ord2_NyquistPi` in the pure-parity saddle (~1/m = 12.5%
at L=16 with QK_pi ~ 74-87%).

Mechanism (`fg & 16` in `decoder_h4_nyquist.py`, ZERO extra parameters vs smooth `ord2`!):
  - Restricts smooth Legendre basis [1, sqrt(3)*u] to the smooth monotone RoPE band r = 0..h-2;
  - Replaces the quadratic Legendre mode P_2 with an orthogonal Kronecker-delta atom
    sqrt(h)*delta_{r, h-1} isolated strictly on the discontinuous Nyquist pair r = h-1 (omega = pi).
  - Exact same parameter count & ~6 kb GMDL02 coded bit budget as smooth `H4_Q4_ord2_NyquistPi`!
"""
from __future__ import annotations

import importlib.util
import json
import math
import os
import sys
import time
from pathlib import Path
from typing import Any

os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"

R2_DIR = Path(__file__).resolve().parent
CAMPAIGN_DIR = R2_DIR.parents[2]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
from scipy import stats
import torch
import torch.nn as nn
import torch.nn.functional as F

from experiments.morpho.codec import pack_genome
from experiments.morpho.mechanisms import _reshape_and_norm_offset, ste_quant_sym
from harness.tasks import get_device, sync_device
from phase2.infra.p2_accounting import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    account_p2_model,
)
from phase2.infra.p2_benchmarks import LongRangeAssociativeRecallBenchmark

DECODER_PATH = R2_DIR / "decoder_h4_nyquist.py"
DECODER_SOURCE = DECODER_PATH.read_text(encoding="utf-8")


def _load_dec():
    spec = importlib.util.spec_from_file_location("decoder_h4_nyquist", str(DECODER_PATH))
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


DEC_MOD = _load_dec()
H4HostNet = DEC_MOD._N
h4_ny_reconstruct = DEC_MOD.reconstruct

TF64_SPEC = {"kind": "transformer", "vocab": 64, "d_model": 64, "n_heads": 4, "n_layers": 2, "d_ff": 128, "causal": True}
TF64_ARGS = (64, 64, 4, 2, 128, 1)
T_CRIT_DF4 = float(stats.t.ppf(0.975, df=4))


def _warmup_cosine(opt: torch.optim.Optimizer, total: int, wf: float = 0.04):
    ws = max(1, int(round(total * wf)))

    def fn(step: int) -> float:
        if step < ws:
            return float(step + 1) / float(ws)
        p = float(step - ws) / float(max(1, total - ws))
        return 0.02 + 0.98 * 0.5 * (1.0 + math.cos(math.pi * min(1.0, p)))

    return torch.optim.lr_scheduler.LambdaLR(opt, fn)


class H4DecoupledNyquistTrainer(nn.Module):
    """Exact bit-for-bit trainer for `decoder_h4_nyquist.py` with `fg & 16` decoupled Nyquist basis."""

    def __init__(self, Q_blk: int = 4, order: int = 2, use_const: bool = True, nyquist_pi: bool = True, decouple: bool = True):
        super().__init__()
        self.arch_spec = TF64_SPEC
        self.Q_blk = int(Q_blk)
        self.order = int(order)
        self.nyquist_pi = bool(nyquist_pi)
        self.decouple = bool(decouple)
        self.mech_flags = (1 | 2 | (4 if use_const else 0) | (8 if nyquist_pi else 0) | (16 if decouple else 0))
        self._template = H4HostNet(2, TF64_ARGS, ny=int(self.nyquist_pi))
        tmpl = self._template.state_dict()
        self.sorted_keys = sorted(tmpl.keys())
        self.shapes = [tuple(tmpl[k].shape) for k in self.sorted_keys]
        self.slices: list[tuple[int, int]] = []

        s3 = math.sqrt(float(3))
        s5 = math.sqrt(float(5))
        w_parts: list[torch.Tensor] = []
        g_parts: list[float] = []
        off = 0
        for lid, (k, s) in enumerate(zip(self.sorted_keys, self.shapes)):
            iw = len(s) >= 2
            m = s[0] * s[2] if len(s) == 4 else s[0]
            n = s[1] * s[3] if len(s) == 4 else (int(math.prod(s[1:])) if iw else 1)
            g = math.gcd(m, n) if iw else m
            b = g
            for qt in (self.Q_blk, 2, 1):
                if g >= qt and g % qt == 0:
                    b = g // qt
                    break
            bm = m // b
            bn = (n // b) if iw else 1
            ib = torch.arange(b)
            hb = max(1, b // 2)
            ir = ib % hb
            dc = self.decouple and b >= 4 and hb >= 3
            ms = (ir < hb - 1).float() if dc else torch.ones(b)
            mn = (ir == hb - 1).float()
            u = (2.0 * ir.float() / max(1.0, float(hb - (2 if dc else 1))) - 1.0) * ms
            sg = torch.where(ib < hb, 1.0, -1.0)
            p2 = math.sqrt(float(hb)) * mn if dc else (3.0 * u * u - 1.0) * 0.5
            gv = [ms]
            if b >= 4:
                gv.append(s3 * u if iw else u)
                if self.order >= 2:
                    gv.append((p2 if dc else s5 * p2) if iw else p2)
                if not iw:
                    gv.append(sg * ms)
                    if self.order >= 2:
                        gv.append(sg * (mn if dc else u))
            atoms: list[torch.Tensor] = []
            for bi in range(bm):
                for bj in range(bn):
                    for v in gv:
                        M = torch.zeros((m, n))
                        if iw:
                            M[bi * b + ib, bj * b + ib] = v
                        else:
                            M[bi * b : (bi + 1) * b, 0] = v
                        atoms.append(M)
                    if iw and b >= 4:
                        M = torch.zeros((m, n))
                        M[bi * b + ib, bj * b + ((ib + hb) % b)] = sg * ms
                        atoms.append(M)
                        if self.order >= 2:
                            M2 = torch.zeros((m, n))
                            M2[bi * b + ib, bj * b + ((ib + hb) % b)] = sg * (math.sqrt(float(hb)) * mn if dc else s3 * u)
                            atoms.append(M2)
                    if iw and use_const and b > 1:
                        M = torch.zeros((m, n))
                        M[bi * b : (bi + 1) * b, bj * b : (bj + 1) * b] = 1.0 / math.sqrt(float(b))
                        atoms.append(M)
            A = torch.stack(atoms, dim=-1)
            self.register_buffer(f"_A_{lid}", A)
            pn = int(A.shape[-1])
            self.slices.append((off, off + pn))
            off += pn
            w_parts.append(torch.randn(pn) * 0.08)
            g_parts.append(math.sqrt(float(n)) if k == "em.weight" else 1.0)

        self.layer_vec = nn.Parameter(torch.cat(w_parts))
        self.gain_vec = nn.Parameter(torch.tensor(g_parts, dtype=torch.float32))
        self.qat_bw_layer: int | None = None
        self.qat_bw_gain: int = 8

    def set_qat(self, bw_layer: int | None, bw_gain: int = 8) -> None:
        self.qat_bw_layer = bw_layer
        self.qat_bw_gain = bw_gain

    def materialize_state_dict(self) -> dict[str, torch.Tensor]:
        ly = ste_quant_sym(self.layer_vec, self.qat_bw_layer) if self.qat_bw_layer is not None else self.layer_vec
        gns = ste_quant_sym(self.gain_vec, self.qat_bw_gain) if self.qat_bw_layer is not None else self.gain_vec
        sd: dict[str, torch.Tensor] = {}
        for lid, (k, s) in enumerate(zip(self.sorted_keys, self.shapes)):
            a, b = self.slices[lid]
            A = getattr(self, f"_A_{lid}")
            W = torch.einsum("ijp,p->ij", A, ly[a:b]) * gns[lid]
            sd[k] = _reshape_and_norm_offset(s, W, k)
        return sd

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return torch.func.functional_call(self._template, self.materialize_state_dict(), (x,))

    def export_compressed(self, bw_layer: int = 4, bw_gain: int = 8) -> tuple[nn.Module, bytes, dict[str, int]]:
        gb, bd = pack_genome(
            self.arch_spec,
            mech_id=5,
            mech_flags=self.mech_flags,
            meta_u8=[self.Q_blk, self.order],
            groups=[(self.layer_vec, bw_layer), (self.gain_vec, bw_gain)],
        )
        ref = h4_ny_reconstruct(gb, device="cpu")
        return ref, gb, bd


@torch.no_grad()
def evaluate_long_range_ar(model: nn.Module, eval_batches: dict[int, tuple[torch.Tensor, torch.Tensor, torch.Tensor]]) -> dict[str, float]:
    model.eval()
    out: dict[str, float] = {}
    for L, (inp, tgt, mask) in eval_batches.items():
        preds = model(inp)[mask].argmax(dim=-1)
        out[f"L{L}"] = round(float((preds == tgt[mask]).float().mean().item()), 5)
    return out


@torch.no_grad()
def measure_layer1_qk_pi_energy(model: nn.Module) -> dict[str, float]:
    sd = model.state_dict()
    W_qkv = sd["ls.0.1.weight"].detach().cpu().float()
    n_heads, d_model, d_h, h = 4, 64, 16, 8
    Wq, Wk, _ = W_qkv.chunk(3, dim=0)
    Wq = Wq.view(n_heads, d_h, d_model)
    Wk = Wk.view(n_heads, d_h, d_model)
    per_pair = np.zeros(h, dtype=np.float64)
    head_fracs = []
    for a in range(n_heads):
        Qa, Ka = Wq[a], Wk[a]
        pes = []
        for r in range(h):
            Qr = torch.stack([Qa[r], Qa[r + h]], dim=0)
            Kr = torch.stack([Ka[r], Ka[r + h]], dim=0)
            er = float((Qr.T @ Kr).pow(2).sum().item())
            pes.append(er)
            per_pair[r] += er
        head_fracs.append(pes[-1] / (sum(pes) + 1e-30))
    return {
        "qk_pi_pair_frac_mean": round(float(np.mean(head_fracs)), 5),
        "qk_pi_pair_frac_max_head": round(float(np.max(head_fracs)), 5),
        "per_pair_fracs": [round(x, 4) for x in (per_pair / (per_pair.sum() + 1e-30)).tolist()],
    }


def _stat(vals: list[float]) -> dict[str, float]:
    a = np.asarray(vals, dtype=np.float64)
    m = float(a.mean())
    s = float(a.std(ddof=1)) if len(a) > 1 else 0.0
    return {"mean": round(m, 5), "std": round(s, 5), "ci95": round(T_CRIT_DF4 * s / math.sqrt(len(a)), 5)}


def _cmp(a: list[float], b: list[float]) -> dict[str, Any]:
    aa, bb = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
    _, pw = stats.ttest_ind(aa, bb, equal_var=False)
    _, pu = stats.mannwhitneyu(aa, bb, alternative="two-sided")
    _, pp = stats.ttest_rel(aa, bb)
    return {
        "diff_pp": round(float(aa.mean() - bb.mean()) * 100.0, 2),
        "welch_p": float(f"{pw:.3e}") if math.isfinite(float(pw)) else 1.0,
        "mwu_p": float(f"{pu:.3e}"),
        "paired_p": float(f"{pp:.3e}") if math.isfinite(float(pp)) else 1.0,
    }


def main() -> None:
    t0_all = time.perf_counter()
    dev = get_device("auto")
    print(f"Running Hybrid 1B (Decoupled Nyquist Delta-Basis Cure, 5 seeds) on device={dev}", flush=True)

    # First verify exact weight equality (max_diff == 0.0) between trainer and decoder_h4_nyquist!
    torch.manual_seed(0)
    chk = H4DecoupledNyquistTrainer(Q_blk=4, order=2, use_const=True, nyquist_pi=True, decouple=True)
    chk.set_qat(4, 8)
    sd_tr = chk.materialize_state_dict()
    ref_chk, _, _ = chk.export_compressed(4, 8)
    sd_dec = ref_chk.state_dict()
    max_w_diff = max(float((sd_tr[k] - sd_dec[k]).abs().max().item()) for k in sd_tr)
    assert max_w_diff < 1e-6, f"Trainer/decoder mismatch: {max_w_diff}"
    print(f"  [Bit-exact check] H4DecoupledNyquistTrainer vs decoder_h4_nyquist (fg&16): max_w_diff={max_w_diff:.2e}, latent_params={chk.layer_vec.numel() + chk.gain_vec.numel()}", flush=True)

    lengths = (16, 32, 64, 128, 256)
    bench = LongRangeAssociativeRecallBenchmark(vocab_size=64, train_len=16, eval_lengths=lengths, device=dev, seed=42)
    # Match run_hybrid1_h4_nyquist.py eval seeds verbatim!
    eval_batches = {L: bench.sample_batch(512, seq_len=L, seed=7000 + L) for L in lengths}
    probe_x = eval_batches[16][0][:8].cpu()

    # Load Hybrid 1 baseline results for direct matched-seed statistical comparisons!
    h1 = json.load(open(R2_DIR / "hybrid1_h4_nyquist_results.json"))

    results: dict[str, Any] = {"configs": {}, "summaries": {}, "comparisons_vs_hybrid1": {}, "saved_genomes_hex": {}}

    for steps in (1100, 2500):
        cname = f"H4_Q4_DecoupledNyquistPi_s{steps}"
        rows = []
        best_l256 = -1.0
        best_hex = ""
        for seed in range(5):
            torch.manual_seed(2026 + seed)
            t0 = time.perf_counter()
            tr_mod = H4DecoupledNyquistTrainer(Q_blk=4, order=2, use_const=True, nyquist_pi=True, decouple=True).to(dev)
            opt = torch.optim.AdamW(tr_mod.parameters(), lr=5e-3, weight_decay=1e-2)
            sch = _warmup_cosine(opt, steps)
            qat_start = int(steps * 0.65)
            tr_mod.train()
            for st in range(steps):
                if st == qat_start:
                    tr_mod.set_qat(4, 8)
                inp, tgt, msk = bench.sample_batch(128, seq_len=16, seed=100000 * seed + st)
                opt.zero_grad(set_to_none=True)
                loss = F.cross_entropy(tr_mod(inp)[msk], tgt[msk])
                loss.backward()
                torch.nn.utils.clip_grad_norm_(tr_mod.parameters(), 1.0)
                opt.step()
                sch.step()
            sync_device(dev)
            wall = time.perf_counter() - t0
            tr_mod.eval()
            ref_cpu, gb, bd = tr_mod.export_compressed(4, 8)
            ref_dev = h4_ny_reconstruct(gb, device=dev)
            ev = evaluate_long_range_ar(ref_dev, eval_batches)
            qd = measure_layer1_qk_pi_energy(ref_cpu)
            flops_est = float(steps * 128 * 16 * 75328 * 6)
            rep = account_p2_model(
                method_name=f"{cname}_seed{seed}",
                task_name="long_range_ar_V64_L16_to_256",
                capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
                decoder_source=DECODER_SOURCE,
                genome_bytes=gb,
                reference_model=ref_cpu,
                probe_inputs=probe_x,
                compute_ledger=ComputeLedger(train_steps=steps, train_flops_est=flops_est, search_candidates_evaluated=1, train_wall_sec=round(wall, 2)),
                marginal_breakdown=MarginalBitBreakdown(
                    architecture_bits=bd.get("header_bits", 0),
                    precision_bits=bd.get("scale_bits", 0),
                    constants_bits=bd.get("payload_bits", 0),
                ),
                device="cpu",
                verify_subprocess=True,
            )
            assert rep.passed, f"GMDL02 failed for {cname} s={seed}: {rep.errors}"
            rows.append({
                "seed": seed,
                "eval": ev,
                "qk_diag": qd,
                "wall_sec": round(wall, 2),
                "latent_params": int(tr_mod.layer_vec.numel() + tr_mod.gain_vec.numel()),
                "accounting": rep.to_dict(),
            })
            if ev["L256"] > best_l256:
                best_l256 = ev["L256"]
                best_hex = gb.hex()
            print(
                f"  [{cname}|s={seed}] L16={ev['L16']*100:5.1f} L32={ev['L32']*100:5.1f} L64={ev['L64']*100:5.1f} "
                f"L128={ev['L128']*100:5.1f} L256={ev['L256']*100:5.1f} | QK_pi={qd['qk_pi_pair_frac_mean']*100:4.1f}% "
                f"| cod={rep.marginal_genome_coded_bits}b tot={rep.total_executable_bits}b | {wall:.1f}s",
                flush=True,
            )

        summ = {f"L{L}": _stat([r["eval"][f"L{L}"] for r in rows]) for L in lengths}
        summ["qk_pi_frac"] = _stat([r["qk_diag"]["qk_pi_pair_frac_mean"] for r in rows])
        summ["coded_bits"] = _stat([float(r["accounting"]["marginal_genome_coded_bits"]) for r in rows])
        summ["total_bits"] = _stat([float(r["accounting"]["total_executable_bits"]) for r in rows])
        summ["converged_seeds_gt90_L16"] = sum(1 for r in rows if r["eval"]["L16"] > 0.90)
        results["configs"][cname] = rows
        results["summaries"][cname] = summ
        results["saved_genomes_hex"][cname] = best_hex
        print(
            f"  SUMMARY {cname:30s} ({summ['converged_seeds_gt90_L16']}/5 conv) | cod={summ['coded_bits']['mean']:.0f}b "
            f"| L16={summ['L16']['mean']*100:5.2f}±{summ['L16']['std']*100:4.2f}% "
            f"L32={summ['L32']['mean']*100:5.2f}±{summ['L32']['std']*100:4.2f}% "
            f"L64={summ['L64']['mean']*100:5.2f}±{summ['L64']['std']*100:4.2f}% "
            f"L128={summ['L128']['mean']*100:5.2f}±{summ['L128']['std']*100:4.2f}% "
            f"L256={summ['L256']['mean']*100:5.2f}±{summ['L256']['std']*100:4.2f}% | QK_pi={summ['qk_pi_frac']['mean']*100:4.1f}%",
            flush=True,
        )

        # Matched-seed comparisons against Hybrid 1 baselines!
        for base_name in (
            f"Dense_tf64_StdRoPE_s{steps}",
            f"Dense_tf64_NyquistPi_s{steps}",
            f"H4_Q4_ord2_StdRoPE_s{steps}",
            f"H4_Q4_ord2_NyquistPi_s{steps}",
        ):
            base_rows = h1["records"][base_name]
            comp = {}
            for L in lengths:
                comp[f"L{L}"] = _cmp([r["eval"][f"L{L}"] for r in rows], [r["eval"][f"L{L}"] for r in base_rows])
            results["comparisons_vs_hybrid1"][f"{cname}_vs_{base_name}"] = comp

    results["wall_sec"] = round(time.perf_counter() - t0_all, 2)
    out_path = R2_DIR / "hybrid1b_decoupled_nyquist_results.json"
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path} in {results['wall_sec']} s.", flush=True)


if __name__ == "__main__":
    main()
