# Held-out seed 5–9 reruns: how they were run

Date: 2026-12-07. Machine: Apple M5 Max, PyTorch 2.15.0, MPS, `PYTORCH_ENABLE_MPS_FALLBACK=0`, `PYTHONHASHSEED=0`.

All suites ran in a copy of the archive after `apply_heldout_patch.py`. `logs/STATUS` records every run in order; this file explains the entries that are not single clean runs. Logs of failed attempts were overwritten by the later successful run of the same script, so only the final log of each script is kept.

| Script | What happened |
|---|---|
| `run_r2_hybrid_c.py` | Attempt 1 (exit 1 after 1 s): the unseeded random-weight rANS self-test exceeded its `1e-4` tolerance (`1.0e-3`), before any training. The self-test was then seeded (`torch.manual_seed(0)`, now in the patch). Attempt 2 (exit 1 after 5 s): the Pendulum `B3_4b` genome failed the width-transfer tolerance on seed 5, and the runner's assertion aborted the suite. The patch then turned that assertion into a recorded `no_collapse` field and retargeted the seed-0-only accounting blocks to seed 5. Attempt 3 (listed as `chain5`, exit 0): the reported result. |
| `exp_hmorph1_width_rg.py` | Attempt 1 (exit 1 after 11 s): a block that runs only for seed 0 never ran under seeds 5–7, leaving a variable undefined. The patch retargets it to seed 5. Attempt 2 (`chain5`, exit 0): the reported result. |
| `exp_hmorph2_plasticity.py`, `exp1_operad_ca.py` | Both completed (exit 0) in the first pass. While the patch above was being extended, the working copy was reset to its unpatched state, and that reset also restored these two result files to their seed 0–4 versions. Both were rerun with the patch in place (`chain5`, exit 0); these are the reported results. |
| `exp3_meyer_quasicrystal.py` | The first pass may have started during that reset, so it was rerun once the patch was in place (`exp3_meyer(rerun)`, exit 0). The rerun is the reported result. |
| `run_hybrid1_h4_nyquist.py` | Ran with the version of the patch that does not move its seed-0-only block (which only saves one winner genome as hex for the verifiers) to seed 5, so the held-out file has no saved winner genomes. No statistic depends on it. |
| All other suites | One clean run each (exit 0). |

During attempt 3 of `run_r2_hybrid_c.py` the runner wrote its result to the absolute path of the original campaign folder (since changed to a path relative to the script). The original seed 0–4 file was restored from a copy taken before any rerun and checked against the campaign's SHA-256 manifest; the held-out result was moved here.

`pendulum_gsf_eval100.py` was run afterwards to compare the held-out `GSF-v2` Pendulum policies with Part I's held-out `B1_mlp_tiny8_4bit` on the same evaluation start states (seed 100). It asserts that the retrained policies reproduce the stored seed-4100 returns.

`selftest_flake.py` reproduces the self-test failure rate quoted in the paper (3 of 20 random initializations exceed `1e-4`).
