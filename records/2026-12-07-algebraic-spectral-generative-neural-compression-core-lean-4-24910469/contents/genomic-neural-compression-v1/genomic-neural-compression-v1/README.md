# Algebraic-Spectral Generative Neural Compression — code, proofs and data

Archive for the preprint *Algebraic-Spectral Generative Neural Compression: Core-Lean 4 Rational Cauchy-Trace Rank Bounds, a 4,094-Byte Zero-PRNG Cross-Architecture Decoder, and RoPE-Commutant Attention* (Aditya Reddy Pullagurla, decomposition.ai, 2026), DOI [10.5281/zenodo.24910469](https://doi.org/10.5281/zenodo.24910469). Preprint, not peer reviewed.

## Contents

| Path | What it is |
|---|---|
| `paper/paper.pdf`, `paper/paper.md` | The paper (PDF and its Markdown source). |
| `paper/theorems_and_proofs.md` | Full statements and paper proofs referred to in Section 3 of the paper. |
| `02_lean_proofs/` | Lean 4 project (Lean `v4.36.0`, no Mathlib): 19 declarations listed in Section 3.2, plus `audit_genomic_axioms.lean`, which prints the axioms each one uses. Source only; no build directory. |
| `02_theory_prototypes/` | Floating-point numerical checks of the paper-proved statements (sanity checks, not proofs). |
| `harness/` | Bit accounting (`bit_accounting.py`), tasks, baselines and the live decoder replay (`verify_live_decoders.py`); baseline result JSONs for seeds 0–4. |
| `experiments/` | The four standalone decoders (`spectral/decoder_trackc.py`, `morpho/decoder_h4.py`, `morpho/decoder_m4_pde.py`, `morpho/decoder.py`), training scripts, and result JSONs for seeds 0–4. |
| `verify/` | Independent auditors: AST tamper checker, red-team smuggling suite, and recomputation of every 5-seed statistic from the stored per-seed records. |
| `heldout_seeds_5_9/` | Reruns of every 5-seed configuration on unseen seeds 5–9, the seed-list patch used (`seed_patch.diff`), run logs, and `compare_heldout.py`, which rebuilds the held-out table in Section 8, item 8 of the paper. |
| `reproduce_and_verify.sh` | One command that runs all checks below. |
| `harness/baseline_pareto_summary.md`, `experiments/spectral/RESULTS.md` | Supporting results tables; the `verify/` audits check them cell by cell against the JSONs. |
| `logs/` | Log of a run of `reproduce_and_verify.sh` from a fresh unzip of this archive. |

## How to verify

Requirements: Python 3.12 with the packages in `requirements.txt`, and `elan` providing Lean `v4.36.0` (`lake` on `PATH`). MNIST and Fashion-MNIST are downloaded by torchvision on first use (needs network access once).

```bash
python3.12 -m venv .venv && .venv/bin/pip install -r requirements.txt
PYTORCH_ENABLE_MPS_FALLBACK=0 bash reproduce_and_verify.sh
.venv/bin/python heldout_seeds_5_9/compare_heldout.py . heldout_seeds_5_9 heldout_seeds_5_9/comparisons.json
```

Expected output: the first command ends with `ALL VERIFICATION STAGES SUCCEEDED (15/15)` and exits `0`; Stage 1 prints `All 19/19 theorems verified: 0 sorryAx, 0 ofReduceBool, 0 trustCompiler.` The second ends with `38 comparisons recomputed`. Runtime on an Apple M5 Max (macOS 27.2, PyTorch 2.15.0, MPS): see `logs/` (about 45–50 s for the first command after the datasets are downloaded; under 1 s for the second).

Without Apple MPS the stages that run models (4 and 5) use whatever device PyTorch reports; their exact-parity assertions compare two replays on the same machine, so they should still pass, but we have only run them on MPS.

## What the checks do and do not cover

- Lean checks only the 19 algebraic statements in Section 3.2 of the paper. Irreducible polynomials for $m > 3$, the bipartition rewriting, the extension from $\mathbb{Q}$ to $\mathbb{R}$, tensor-train core counting and all analytic and probabilistic results are proved on paper only.
- The trained 5-seed genomes are not stored. Stages 3d–3h recompute every mean, standard deviation, $p$-value and bit ratio from the stored per-seed records and check the per-seed accounting flags saved at training time. Stage 5 reconstructs fresh genomes through all four decoders in clean subprocesses and asserts exact weight and output parity.
- Retraining all models from scratch is not part of the one-command check (about 50 min for the two 5-seed mechanism suites on an M5 Max).
- Model configurations were selected using test-split scores; see Section 8, item 8 of the paper and `heldout_seeds_5_9/`.

## Names in the code

Code comments, log lines and file names use development labels: "Track C" (`decoder_trackc.py`, the cross-architecture decoder of Section 5), "Gate G0–G4" (the accounting checks in `harness/bit_accounting.py`), and family codes `B0`–`B5`, `M1`–`M7`, `H1`–`H4`, `TC_*`. They are names only.

## Licence

Text: CC BY 4.0. Code, Lean sources and data: MIT. See `LICENSE`.

Text and code were produced with substantial help from AI systems; the author directed the work.
