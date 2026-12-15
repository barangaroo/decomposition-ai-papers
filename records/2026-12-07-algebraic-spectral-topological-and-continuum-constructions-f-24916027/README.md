# Algebraic, Spectral, Topological, and Continuum Constructions for Generative Neural Compression: 55 Core-Lean 4 Declarations, Task-Period-p RoPE Harmonic Resonance, 2-Unitary Cayley-Dirac Sheaves, and Sub-5-Kilobit Zero-PRNG Decoders

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-07 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24916027.svg)](https://doi.org/10.5281/zenodo.24916027)

- **Read:** [genomic-neural-compression-phase2.pdf](genomic-neural-compression-phase2.pdf) · [web page](https://decomposition.ai/papers/genomic-neural-compression-phase2/) · [Zenodo record](https://zenodo.org/records/24916027)
- **Cite:** [doi:10.5281/zenodo.24916027](https://doi.org/10.5281/zenodo.24916027) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Optimization and Machine Learning · Machine Learning & Formal
- **Keywords:** neural network compression, indirect encoding, minimum description length, rotary position embedding, multi-unitary matrices, cellular sheaves, predictive coding, neural operators, Lean 4

## Abstract

This preprint continues Part I (DOI 10.5281/zenodo.24910469) on generating small neural networks from compact descriptions under end-to-end bit accounting (genome, entropy coding and decoder source, no pseudorandom projection bases). Its formal part is 55 declarations proved in Lean 4.36.0 without Mathlib (no `sorry`; axioms `propext`, `Quot.sound`, `Classical.choice` only). They include: no product $D_2 C D_1$ of diagonal and circulant (or Walsh–diagonal) matrices over an integral domain equals a non-shift permutation, while four factors suffice for $SL_2$ shears; symmetric-predictor and abelian-homomorphism accuracy ceilings for group multiplication with an exact 576/576 ReLU circuit on the 24-element rotation group of the cube; exact norm conservation of Cayley–Dirac sheaf propagators; flatness of the predictive-coding Gram operator $I_m + WW^\top$ exactly when $WW^\top = cI_m$; a characteristic-2 determinant identity ruling out 4-qubit binary quadratic-phase 2-unitaries, with exact real Hadamard 2-unitarity of a Cauchy–trace tensor over $\mathbb{F}_4$ and $\mathbb{F}_8$; and the Nyquist rotation $R(-1,0)^\Delta = (-1)^\Delta I_2$ as the unique period-2 rotation in $SO(2)$. Several extensions (general period-$p$ recall ceilings, a 4-parameter $\mathbb{F}_{2^m}$ 2-unitary family of size $(q-1)(q-2)(q^2+1)$, condition numbers for wide layers) are proved on paper only. Experimentally (Apple M5 Max, 5 seeds), setting one rotary-embedding frequency to $2\pi/p$ on period-$p$ recall tasks raises accuracy at twice the training length from 71.64% to 91.29%, 49.92% to 88.63% and 43.75% to 73.63% for $p = 2, 3, 4$ (5-seed means) at no bit or parameter cost, and $\omega = \pi$ on period 4 collapses in-distribution accuracy from 76.17% to 11.52%; all seven of these comparisons hold on unseen seeds 5–9. Preprint, not peer reviewed.

**Background.** The $2h$-dimensional RoPE commutant is due to earlier work (Wang & Wang 2026; Faroz 2026; Li et al. 2025; Yu et al. 2025); frequency choices for RoPE include Resonance RoPE (Wang et al. 2024) and HP-RoPE (Huo & Li 2026). Order-$d^2$ real Hadamard 2-unitaries are known (Bruzda, Rajchel-Mieldzioć & Życzkowski 2024), as is non-existence of AME(4,2) (Higuchi & Sudbery 2000); an associativity regularizer for neural reduction trees was introduced by Pert, Alrajeh & Russo (2026). We searched arXiv, Crossref, Zenodo and the web on 2026-12-07 (OpenAlex citation graphs only partly, because of an API quota); this is not a claim of priority.

**Method.** Every model is accounted by genome, coded genome and compressed decoder source, checked by static auditors and by clean-room subprocess replays with exact weight and output parity. Decoders combine finite-field Cauchy–trace mixing, continuum integral operators with analytic Laplace-rANS coding, orthogonal matrix operads with an associativity penalty, and local predictive-coding updates run without backpropagation.

**Verification.** `PYTORCH_ENABLE_MPS_FALLBACK=0 bash phase2/reproduce_and_verify_p2.sh` runs 10 asserted stages (clean Lean build with axiom audit, accounting tamper tests, live reconstruction of 18 standalone decoders of at most 4,096 bytes each, and recomputation of the multi-seed statistics from stored per-seed records) and exits 0 in about 3 minutes (189 s) from a fresh unzip on an Apple M5 Max, including the first MNIST download. `python phase2/heldout_seeds_5_9/compare_heldout_p2.py phase2 phase2/heldout_seeds_5_9 out.json --p1-base . --p1-heldout heldout_seeds_5_9` recomputes the held-out table. Retraining all suites takes about 40 minutes on MPS and is not part of the one-command check.

**Scope and limits.** Configurations were chosen after inspecting results on seeds 0–4 scored on the reported evaluation data, and $p$-values are not adjusted for this or for the 62 comparisons. On unseen seeds 5–9, 31 of the 47 comparisons significant on seeds 0–4 hold, 14 lose significance and 2 reverse without significance; among those that do not hold are the order-1 frequency-curriculum gains, most Dyck-1 associativity gains and several ablations, and one Pendulum genome is significantly worse than its Part I baseline on the held-out seeds (paper Section 5, item 13). Some held-out suites reuse their evaluation data (vision test splits, Burgers, the $S_4$ split, Dyck-1). Lean covers only the 55 listed declarations. No third-party code is bundled; MNIST and Fashion-MNIST are downloaded through torchvision.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [genomic-neural-compression-phase2.pdf](genomic-neural-compression-phase2.pdf) | 324,032 | `76d8807f5f6ac844e6922c09078cb84a` |
| [genomic-neural-compression-phase2-v1.zip](genomic-neural-compression-phase2-v1.zip) | 2,130,165 | `b27e5bd937b3e9f3d9d6702c39162d07` |

## How to cite

```bibtex
@misc{pullagurla_genomic_neural_compression_phase2,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Algebraic, Spectral, Topological, and Continuum Constructions for Generative Neural Compression: 55 Core-Lean 4 Declarations, Task-Period-p RoPE Harmonic Resonance, 2-Unitary Cayley-Dirac Sheaves, and Sub-5-Kilobit Zero-PRNG Decoders},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24916027},
  url          = {https://doi.org/10.5281/zenodo.24916027}
}
```
