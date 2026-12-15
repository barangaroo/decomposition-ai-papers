# Algebraic, Spectral, Topological, and Continuum Constructions for Generative Neural Compression — code, proofs and data

Archive for the preprint *Algebraic, Spectral, Topological, and Continuum Constructions for Generative Neural Compression: 55 Core-Lean 4 Declarations, Task-Period-p RoPE Harmonic Resonance, 2-Unitary Cayley-Dirac Sheaves, and Sub-5-Kilobit Zero-PRNG Decoders* (Aditya Reddy Pullagurla, decomposition.ai, 2026), DOI [10.5281/zenodo.24916027](https://doi.org/10.5281/zenodo.24916027). Preprint, not peer reviewed. It continues *Algebraic-Spectral Generative Neural Compression* (Part I), DOI [10.5281/zenodo.24910469](https://doi.org/10.5281/zenodo.24910469).

## Contents

| Path | What it is |
|---|---|
| `paper/paper.pdf`, `paper/paper.md` | The paper (PDF and its Markdown source). |
| `phase2/lean_proofs/` | Lean 4 project (Lean `v4.36.0`, no Mathlib): the 55 declarations listed in Section 2.1, plus `audit_p2_axioms.lean`, which prints the axioms each one uses. Source only; no build directory. |
| `phase2/stream1_algebraic/`, `phase2/stream2_spectral_operator/`, `phase2/stream3_morpho_plasticity/`, `phase2/stream4_recursive_topo/` | The standalone decoders, the experiment scripts, their result files (seeds 0–4) and the verifiers run by `reproduce_and_verify_p2.sh`. |
| `phase2/infra/`, `phase2/audit/redteam_p2_infra.py` | Bit accounting, benchmarks, and the red-team tests of the accounting. |
| `phase2/heldout_seeds_5_9/` | Reruns of every multi-seed suite on unseen seeds 5–9 (Section 5, item 13 of the paper): the seed patch (`apply_heldout_patch.py`, `seed_patch.diff`), the rerun driver (`run_heldout.sh`), result files and logs, `compare_heldout_p2.py` and `make_heldout_table.py`. |
| `phase2/audit/phase1_snapshot_sha256.txt` | SHA-256 of the Part I files in this archive; the Phase 2 verifier checks that they are unchanged. |
| `phase2/reproduce_and_verify_p2.sh` | One command that runs all checks below. |
| `harness/`, `experiments/`, `verify/`, `02_lean_proofs/`, `02_theory_prototypes/`, `heldout_seeds_5_9/`, `reproduce_and_verify.sh` | Part I code and results, as in the Part I archive. Phase 2 imports its accounting, tasks and baselines, and compares against its seed 0–4 and 5–9 baselines. |
| `logs/` | Log of a run of `reproduce_and_verify_p2.sh` from a fresh unzip of this archive. |

## How to verify

Requirements: Python 3.12 with the packages in `requirements.txt`, and `elan` providing Lean `v4.36.0` (`lake` on `PATH`, or in `~/.elan/bin`). MNIST and Fashion-MNIST are downloaded by torchvision on first use (needs network access once). The runner expects the virtual environment at `.venv/` in the archive root.

```bash
python3.12 -m venv .venv && .venv/bin/pip install -r requirements.txt
PYTORCH_ENABLE_MPS_FALLBACK=0 bash phase2/reproduce_and_verify_p2.sh
.venv/bin/python phase2/heldout_seeds_5_9/compare_heldout_p2.py phase2 phase2/heldout_seeds_5_9 out.json --p1-base . --p1-heldout heldout_seeds_5_9
.venv/bin/python phase2/heldout_seeds_5_9/make_heldout_table.py out.json
```

Expected output: the first command runs 10 asserted stages and exits `0`; Stage 1 prints `All 55/55 Phase 2 theorems verified: 0 sorryAx, 0 ofReduceBool, 0 trustCompiler.` The second recomputes 62 comparisons on both seed sets and ends with `Paper self-check on seeds 0-4: ALL MATCH`; the third prints the table in Section 5, item 13 of the paper. Runtimes on an Apple M5 Max (macOS 27.2, PyTorch 2.15.0, MPS) are in `logs/`.

Without Apple MPS the stages that run models use whatever device PyTorch reports; their exact-parity assertions compare two replays on the same machine, so they should still pass, but we have only run them on MPS.

## What the checks do and do not cover

- Lean checks only the 55 declarations in Section 2.1. The extensions listed there as proved on paper are not formalized.
- The fast runner reconstructs every standalone decoder in clean subprocesses and asserts exact weight and output parity, and recomputes the multi-seed statistics from the stored per-seed records. It does not retrain the 5-seed suites (about 45 minutes on MPS).
- Model configurations were chosen after inspecting results on seeds 0–4 scored on the reported evaluation data, and p-values are not adjusted for this or for multiple comparisons; see Section 5, item 13 of the paper and `phase2/heldout_seeds_5_9/`. To regenerate the seed 5–9 records, copy the archive, run `python phase2/heldout_seeds_5_9/apply_heldout_patch.py .` in the copy, then `bash phase2/heldout_seeds_5_9/run_heldout.sh` from the copy's root (each suite writes over its seed 0–4 result file, which is why a copy is needed).
- The self-test of the lab's separate engine kit is skipped when the kit is absent, as it is in this archive; no reported result uses it.
- No third-party code is bundled.
