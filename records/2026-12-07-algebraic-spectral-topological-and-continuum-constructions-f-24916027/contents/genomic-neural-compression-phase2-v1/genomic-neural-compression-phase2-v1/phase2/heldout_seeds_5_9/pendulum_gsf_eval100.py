"""Matched-evaluation check for the held-out GSF-v2 Pendulum comparison against Part I B1_tiny8_4bit.

The held-out reruns evaluate Phase 2 Pendulum policies on initial states drawn with seed 4100, while Part I's
seed 5-9 baselines were evaluated with the default seed 100. GSF-v2 Pendulum genomes were not stored, so this
script retrains GSFv2_K1_pendulum_d128_4b on seeds 5-9 exactly as run_hspec2_gsf.py does (CPU training, same
torch seeds), asserts that its seed-4100 returns reproduce the stored held-out records, and then evaluates the
same policies with seed 100. Writes pendulum_gsf_eval100.json next to this file.

Run from the archive root: python phase2/heldout_seeds_5_9/pendulum_gsf_eval100.py
"""
import json
import sys
from pathlib import Path

import numpy as np
import torch
from scipy import stats

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "phase2" / "stream2_spectral_operator"))

import run_hspec2_gsf as H  # noqa: E402

dev = H.get_device("auto") if hasattr(H, "get_device") else torch.device("cpu")
env_p = H.BatchedControlEnv("pendulum", device=dev)
arch_p = {"kind": "mlp", "dims": [3, 32, 32, 1], "act": "tanh", "flatten": False}
held = json.loads((HERE / "stream2_spectral_operator" / "h_spec2_results.json").read_text())
stored = {int(r["seed"]): r["metrics"]["id_return"] for r in held["records"] if r["method"] == "GSFv2_K1_pendulum_d128_4b"}
assert sorted(stored) == [5, 6, 7, 8, 9], stored

k_st, bw, ent = 1, 4, 0.0
rows = []
for seed in (5, 6, 7, 8, 9):
    torch.manual_seed(91000 + k_st * 1000 + bw * 100 + seed)
    m = H.GSFv2Net(arch_p, subspace_dim=128, cauchy_n=64, k_stages=k_st, init_on=True, layer_gains_on=True,
                   gain_bw=4, dm_bw=3, device="cpu")
    H.train_pendulum_gsf(m, torch.device("cpu"), steps=480, lr=5e-2, bw=bw, ent_reg=ent)
    ref_cpu, _, _ = m.export_compressed(bw)
    r4100 = env_p.evaluate(ref_cpu.to(dev), batch_size=512, seed=4100)["id_return"]
    r100 = env_p.evaluate(ref_cpu.to(dev), batch_size=512, seed=100)["id_return"]
    assert abs(r4100 - stored[seed]) <= 1e-3 * max(1.0, abs(stored[seed])), (seed, r4100, stored[seed])
    rows.append({"seed": seed, "id_return_eval4100": r4100, "id_return_eval4100_stored": stored[seed], "id_return_eval100": r100})
    print(f"seed {seed}: eval4100 {r4100:.4f} (stored {stored[seed]:.4f}) | eval100 {r100:.4f}", flush=True)

p1 = json.loads((ROOT / "heldout_seeds_5_9" / "harness" / "baseline_5seed_and_fno.json").read_text())
recs = sorted((r for r in p1["all_5seed_records"] if r["task"] == "ctrl_pendulum" and r["method"] == "B1_mlp_tiny8_4bit"), key=lambda r: r["seed"])
assert [r["seed"] for r in recs] == [5, 6, 7, 8, 9], [r["seed"] for r in recs]
b1 = [float(r["metrics"]["id_return"]) for r in recs]
assert b1 is not None and len(b1) == 5, "Part I B1_mlp_tiny8_4bit seed 5-9 records not found"
a = [r["id_return_eval100"] for r in rows]
out = {
    "gsf_k1_4b_eval100": a, "b1_tiny8_4bit_eval100": b1,
    "mean_gsf": float(np.mean(a)), "mean_b1": float(np.mean(b1)), "diff": float(np.mean(a) - np.mean(b1)),
    "p_W": float(stats.ttest_ind(a, b1, equal_var=False).pvalue),
    "p_U": float(stats.mannwhitneyu(a, b1, alternative="two-sided").pvalue),
    "rows": rows,
}
(HERE / "pendulum_gsf_eval100.json").write_text(json.dumps(out, indent=2))
print(json.dumps({k: v for k, v in out.items() if k != "rows"}, indent=2))
