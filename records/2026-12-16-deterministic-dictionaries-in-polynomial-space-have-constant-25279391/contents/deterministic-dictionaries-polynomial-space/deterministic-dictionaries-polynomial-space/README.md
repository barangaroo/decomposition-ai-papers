# Deterministic dictionaries in polynomial space have constant amortized time only for short or very long keys

Aditya Reddy Pullagurla (decomposition.ai) · December 16, 2026 · doi:10.5281/zenodo.25279391 · Preprint, not peer reviewed.

## What this is

The paper `paper/main.pdf` (source `paper/main.md`, `paper/main.tex`, figures in `paper/figures/`) proves cell-probe lower bounds for deterministic dynamic membership structures with more than linear space, extending Yingchareonthawornchai and Zuzic, *Constant-Time Dynamic Dictionaries Need Randomness*, arXiv:2612.15100v1:

- **Theorem 3.** For each constant $c > 1$ and $S \le N^c$ cells of $w$ bits, no deterministic membership structure has constant amortized time when $w/\log_2 N \to \infty$ and $\log_2 w/\log_2 N \to 0$; with matching constructions (proved on paper), constant amortized time in space $N^c$ is possible if and only if $w = O(\log N)$ or $w = N^{\Omega(1)}$.
- **Corollary 2.** With $N^{1+\varepsilon}$ cells and $w = 2\lceil\log_2 N\rceil$: $\Omega(\min(1/\varepsilon, \log\log\log N))$ probes per operation, uniformly in $\varepsilon \in (0, 1/16]$.
- **Theorem 4.** An exact criterion for constant-time deterministic dynamic filters (no false negatives, at most $\delta 2^w$ false positives).

Version 2 adds Section 5, with lower bounds by the same method:

- **Theorems 10 and 11.** Randomized structures with $d$-probe lookups and $O(N)$ cell changes in space $N^c$ need random bits (or Shannon entropy) at least $e_d\log_2 N - O(1)$; linear-space versions with amortized cost; per-query, expected-cost and coins-on-demand variants.
- **Theorem 12.** Key length, cell width, space and a free internal memory of up to $\sqrt N$ bits as separate parameters, including external memory with blocks of $N^{o(1)}$ bits.
- **Theorem 13.** Failure probability with unlimited randomness, e.g. at least $2^{-(\log_2 N)^{25061}}$ for linear space and 2-probe lookups.
- **Theorem 14.** Lookups that read memory in $k$ parallel rounds: amortized cost $\Omega((\log\log N/\log\log\log N)^{1/k})$ under the stated conditions.

All lower bounds are formalised in Lean 4 (89 declarations). The upper bounds and the transfer to random-access machines are proved on paper only; Theorems 10–14 have proof outlines in the paper and complete proofs in Lean only.

## Contents

| Path | What |
|---|---|
| `paper/` | paper (PDF, Markdown and LaTeX source, TikZ figures) |
| `lean/` | Lean 4 project (Lean 4.36.0, Mathlib `fc4f59e577fe`), 26 files, 42,134 lines; `PROVENANCE.md` says which code comes from the ancillary files of arXiv:2612.15100v1 (CC BY 4.0) |
| `verify/verify.py` | exact checks: Lean sources and axioms log, the exponents $E(1), E(2), E_{\mathrm{par}}((1)), E_{\mathrm{par}}((2))$, parameter inequalities, cell-probe simulations of two constructions |
| `verify/stress.py` | independent recomputation, boundary cases, 18 mutations that must be rejected |
| `verify/lean_statements.py` | prints the 89 Lean statements reproduced in Appendix A of the paper |
| `logs/` | logs of the runs from a fresh unzip of this archive |
| `reproduce.sh` | runs everything |
| `PRIOR_WORK_SWEEP_2026-12-16.md` | dated prior-work search |

## How to verify

```bash
bash reproduce.sh --python      # about 4 to 7 s
bash reproduce.sh --lean        # needs elan; run `lake exe cache get` in lean/ first
```

Expected last lines: `[VERIFIED] ALL ASSERTIONS (...)` from `verify.py`, `[VERIFIED] STRESS ALL ASSERTIONS (18 mutations rejected)` from `stress.py`, then `Build completed successfully`, 89 `#print axioms` results listing only `propext`, `Classical.choice`, `Quot.sound` (or no axioms), the four exponent values 199, 25059, 209, 4201, and `leanchecker exit 0` for each of the seven top-level modules. Measured on Apple M5 Max, 18 cores, 128 GB, macOS 27.2.1: `verify.py` 3.7 to 5.5 s (several runs), `stress.py` 0.37 to 0.6 s, `lake build` about 154 s with Mathlib prebuilt, `leanchecker` 7 to 9 s per module.

The Python scripts use the standard library only and refuse to run under `python -O`. They check the constructions on small parameters; they do not prove the upper bounds.

## Licence

CC BY 4.0 (see `LICENSE`). Text and code were produced with substantial help from AI systems; the author directed the work.
