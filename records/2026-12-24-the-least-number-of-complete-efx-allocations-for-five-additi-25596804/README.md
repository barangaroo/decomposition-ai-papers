# The least number of complete EFX₀ allocations for five additive agents and seven goods is five; four-agent Lean 4 proofs

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25596804.svg)](https://doi.org/10.5281/zenodo.25596804)

- **Read:** [efx0-4agents-lean.pdf](efx0-4agents-lean.pdf) · [web page](https://decomposition.ai/papers/efx0-4agents-lean/) · [Zenodo record](https://zenodo.org/records/25596804)
- **Cite:** [doi:10.5281/zenodo.25596804](https://doi.org/10.5281/zenodo.25596804) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Optimization and Machine Learning · Optimization & Dynamics
- **Keywords:** EFX, envy-freeness up to any good, fair division, indivisible goods, additive valuations, counting allocations, Lean 4, formal verification, computer-assisted proof

## Abstract

**Version 2.** For five agents with additive valuations and seven goods, the least number of complete EFX_0 allocations (envy-free up to any good, zero-valued goods included) is exactly 5. The lower bound is Theorem 3.8 of Neoh and Teh (AAAI 2025, arXiv:2504.03951) for two more goods than agents; they state it for monotone valuations, but their written proof uses an additive step, so for monotone valuations we claim only the upper bound 5. We give a positive integer 5 × 7 additive profile with exactly 5 complete EFX_0 allocations out of 5^7 = 78,125, counted by two separately written exhaustive programs. Neoh and Teh had found such instances only for at most four agents and reported 14 as the smallest count they found for five agents.

**Correction.** Version 1 stated that it knew of no earlier four-agent profile with exactly four EFX_0 allocations for 7 ≤ m ≤ 10. M. Flanagan's public working paper and repositories (github.com/mfflanag1/additive-efx-counting and github.com/mfflanag1/bitsandpieces) give such profiles, and count-n profiles at (n, m) = (5, 8) and (6, 9), with Lean kernel checks of the exact counts at five of these cells; they come first. Neoh and Teh's Conjecture 6.1 (at least n EFX allocations) is false for general monotone valuations (Akrami et al., arXiv:2604.18216) and open for additive valuations. The existence status is updated with two December 2026 preprints: Cui, Wang and Wei (arXiv:2612.20620; monotone valuations, at most n+4 goods) and Y. Li (arXiv:2612.36871; four additive agents, at most ten goods, partly computer-assisted).

**Unchanged from version 1.** A Lean 4.34.1 proof, without Mathlib, that every profile of non-negative integer additive valuations with four agents and at most seven goods has a complete EFX_0 allocation. This is not a new theorem: it is the four-agent additive case of Mahara's theorem for m ≤ n+3 (Math. Oper. Res. 49 (2024), doi:10.1287/moor.2022.0044; Theorem 3 of arXiv:2107.09901). Also a Lean proof of the four-distinct-favourites lemma of Alkassar, Fouz and Mehlhorn (arXiv:2608.08590) for at most nine goods. The kernel accepts both with the axioms propext, Classical.choice, Quot.sound only. Four-agent integer profiles with exactly four EFX_0 allocations for 5 ≤ m ≤ 10, and version 1 also reported a seeded search at m = 10; it is kept only as an archived log, superseded by Li's preprint.

**What this does not show.** No new existence theorem; no exact value with two more goods than agents for six or more agents, where the bounds n and n^2 of Neoh and Teh remain; no lower bound beyond theirs; the Lean statements are over integers.

**How to verify.** Unzip and run `bash verify/run_verify.sh` (needs elan, python3 and a C++20 compiler); expected last line `== ALL CHECKS PASSED ==`. The five-agent count alone: `python3 -I verify/count_five_seven.py`, last line `FIVE-SEVEN COUNT PASS (5 of 78125)`.

This version: doi:10.5281/zenodo.25596804. Version 1: doi:10.5281/zenodo.24615834. Preprint, not peer reviewed. Text and code were produced with substantial help from AI systems. The author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [efx0-4agents-lean.pdf](efx0-4agents-lean.pdf) | 132,586 | `95512ff570b80daa8cfd7b958a6427d7` |
| [efx0-4agents-lean.zip](efx0-4agents-lean.zip) | 418,364 | `95f0caffc83d6516b77295680774da9a` |

## How to cite

```bibtex
@misc{pullagurla_efx0_4agents_lean,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The least number of complete EFX₀ allocations for five additive agents and seven goods is five; four-agent Lean 4 proofs},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25596804},
  url          = {https://doi.org/10.5281/zenodo.25596804}
}
```
