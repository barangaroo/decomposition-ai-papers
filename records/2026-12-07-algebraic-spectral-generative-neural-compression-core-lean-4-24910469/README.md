# Algebraic-Spectral Generative Neural Compression: Core-Lean 4 Rational Cauchy-Trace Rank Bounds, a 4,094-Byte Zero-PRNG Cross-Architecture Decoder, and RoPE-Commutant Attention

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-07 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24910469.svg)](https://doi.org/10.5281/zenodo.24910469)

- **Read:** [genomic-neural-compression.pdf](genomic-neural-compression.pdf) · [web page](https://decomposition.ai/papers/genomic-neural-compression/) · [Zenodo record](https://zenodo.org/records/24910469)
- **Cite:** [doi:10.5281/zenodo.24910469](https://doi.org/10.5281/zenodo.24910469) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Optimization and Machine Learning · Machine Learning & Formal
- **Keywords:** neural network compression, indirect encoding, genomic bottleneck, minimum description length, finite fields, Cauchy matrices, rotary position embedding, neural operators, Lean 4

## Abstract

We study how few bits are needed to generate a working neural network when every bit is counted: all layers including embeddings, norms, biases and readout heads, the entropy-coded genome, and the compressed source code of the decoder, with no pseudorandom projection bases. We use an explicit $N \times N$ matrix $M$ with entries $\pm 1$, built from a Cauchy matrix over $\mathbb{F}_{2^m}$ through a quadratic trace form and described by $O(\log\log N)$ bits. Its balanced and $|S| = K-2$ digit unfoldings ($2^{sm} \times 2^{tm}$, $s \le t$) are row-orthogonal, so any rank-$r$ approximation of such an unfolding has squared Frobenius error at least $(2^{sm} - r)\,2^{tm}$ (Eckart–Young–Mirsky for equal singular values), and any approximation of $M$ with $k$ nonzero entries has squared error at least $N^2 - k$. The bounds themselves are standard; the construction is the contribution. The algebraic core is proved from scratch in Lean 4.36.0 without Mathlib (19 declarations, no `sorry`), with fully instantiated statements over $\mathbb{F}_4$ ($N=16$) and $\mathbb{F}_8$ ($N=512, 4096$). Extensions to real matrices, tensor-train cores, analytic coordinate generators, a PAC-Bayes bound and a RoPE-commutant analysis are proved on paper only. Experimentally (Apple M5 Max, 5 seeds), one 4,094-byte decoder generates MLP, CNN, RoPE Transformer and PDE models; a 3,800-byte attention generator reaches 60.23% zero-shot accuracy at sequence length 64 from about 4,600 genome bits, against 7.27%–15.86% for dense and pruned Transformers using 102,000–485,000 bits (held-out seeds). Preprint, not peer reviewed.

**Background.** The genomic-bottleneck view of Zador (2019) and the g-networks of Shuvaev, Lachi, Koulakov and Zador (2024) motivate the question; related indirect encodings include CPPNs/HyperNEAT, HyperNetworks, neural cellular automata and PRNG-subspace compression (SubLoRA, Lotfi et al. 2024). The Cauchy/MDS construction follows multiunitary and AME-state constructions (Helwig 2013; Goyeneche et al. 2015; Raissi et al. 2018), and the $2h$-dimensional RoPE commutant is due to earlier work (Wang & Wang 2026; Faroz 2026; Li et al. 2025; Yu et al. 2025). We searched arXiv, OpenAlex/Semantic Scholar citation graphs, Crossref, Zenodo and the web on 2026-12-06 and 2026-12-07; this is not a claim of priority.

**Method.** Every model is accounted by a four-number schema (raw genome, coded genome, compressed decoder source, total executable archive) and checked by two independent static auditors, which block 11 tested smuggling attacks, and by clean-room subprocess replays with exact weight and output parity. Generators use characteristic-2 Cauchy-trace orthogonal mixing with Gold–Kasami trace signs and inline rANS (cross-architecture decoder), a fixed 6-atom symplectic-Legendre Kronecker basis inside the RoPE commutant (attention), and an untruncated Fourier-space reaction–diffusion–advection semigroup (PDE).

**Verification.** `PYTORCH_ENABLE_MPS_FALLBACK=0 bash reproduce_and_verify.sh` runs 15 asserted stages: a clean Lean build with an axiom audit (only `propext`, `Quot.sound`, `Classical.choice`), floating-point checks of the paper-proved formulas, tamper and red-team tests of the bit accounting, recomputation of every 5-seed statistic from stored per-seed records, and live clean-room reconstruction through all four decoders. It exits 0 in 72–105 s from a fresh unzip on an Apple M5 Max (including the first MNIST download). `python heldout_seeds_5_9/compare_heldout.py . heldout_seeds_5_9 heldout_seeds_5_9/comparisons.json` recomputes the 38-row held-out table. Trained genomes are not archived; retraining takes about 50 minutes on MPS.

**Scope and limits.** Model configurations were selected using test-split screens on seeds 0–2. All 585 final runs were rerun on unseen seeds 5–9. Of the 34 comparisons where our method was ahead at $p < 0.05$ on seeds 0–4, 22 hold, 10 lose significance and 2 reverse direction without reaching significance (among them: the PDE generator is worse than FNO on resolution transfer, several vision advantages over CNN and Kronecker baselines and a head-alignment ablation are not significant); the cross-architecture decoder's Transformer gain was not significant on either seed set. p-values are not adjusted for selection or multiple comparisons (paper Section 8, item 8). Lean covers only the 19 algebraic statements; $m>3$ irreducible polynomials, the extension from $\mathbb{Q}$ to $\mathbb{R}$, tensor-train counting and all analytic and probabilistic results are proved on paper only. Total-bit savings are small when the decoder dominates (1.67 on Burgers). No third-party code is bundled; MNIST and Fashion-MNIST are downloaded through torchvision.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [genomic-neural-compression-v1.zip](genomic-neural-compression-v1.zip) | 1,319,108 | `6de22f487b91bac3c478144afb0336a4` |
| [genomic-neural-compression.pdf](genomic-neural-compression.pdf) | 248,066 | `2f97cfe396bb6fe4ac4c0cd5e85dcf59` |

## How to cite

```bibtex
@misc{pullagurla_genomic_neural_compression,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Algebraic-Spectral Generative Neural Compression: Core-Lean 4 Rational Cauchy-Trace Rank Bounds, a 4,094-Byte Zero-PRNG Cross-Architecture Decoder, and RoPE-Commutant Attention},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24910469},
  url          = {https://doi.org/10.5281/zenodo.24910469}
}
```
