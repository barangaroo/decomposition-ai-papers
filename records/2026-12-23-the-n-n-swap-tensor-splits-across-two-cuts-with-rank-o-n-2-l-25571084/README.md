# The N × N swap tensor splits across two cuts with rank O(N^√2 (ln N)^(√2−1/2)) over every field

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25571084.svg)](https://doi.org/10.5281/zenodo.25571084)

- **Read:** [swap-crossing-polylog-upper.pdf](swap-crossing-polylog-upper.pdf) · [web page](https://decomposition.ai/papers/swap-crossing-polylog-upper/) · [Zenodo record](https://zenodo.org/records/25571084)
- **Cite:** [doi:10.5281/zenodo.25571084](https://doi.org/10.5281/zenodo.25571084) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** swap tensor, crossing rank, Naslund's crossing problem, Hurwitz sum of squares, free fermions, exterior algebra, tensor decomposition, partition asymptotics

## Abstract

Let $P_K(N)$ be the least total rank of a decomposition of the $N\times N$ swap tensor $\delta_{ik}\delta_{j\ell}$ into a summand of low rank across the cut $(ij\mid k\ell)$ and one of low rank across $(i\ell\mid kj)$, over a field $K$ (Naslund's crossing problem). **Theorem 2:** over every field, including characteristic $2$, $P_K(N)\le(C^\star+o(1))\,N^{\sqrt2}(\ln N)^{\sqrt2-1/2}$ with $C^\star=2^{-3/4}\pi^{-(1+\sqrt2)/2}e^{\sqrt2/2}\approx 0.302836$, and the complex Hurwitz rank of $(\sum_ix_i^2)(\sum_jy_j^2)$ is at most $2P_{\mathbb Z}(N)$; a rectangular version holds for every aspect ratio. **Theorem 1** is the exact construction over $\mathbb Z$ on energy shells of the $d$-color exterior algebra. **Theorem 3** gives decompositions of $D=2^r$ identity wires with per-cut rank $O_r\big(n^{\sqrt D}(\ln n)^{\frac{3+\sqrt2}2(\sqrt D-1)}\big)$. **Theorem 4** gives, for $N=\binom d2$, a decomposition with $\binom d4+d^2+\binom d2+1$ terms whose factors have entries in $\{-1,0,1\}$ and at most two nonzero entries per row. At $N=2^{64}$ an exact integer count gives $\log_2P_{\mathbb Z}(N)\le 94.035$. Preprint, not peer reviewed.

**Background and credit.** Two-cut decompositions with exponent $\sqrt2$ appear in Appendix B of Anthropic's 3-SAT preprint (Hexagon 2610.00577), in Khoruzhii's integral fermionic construction (Lemmata 2611.00001) and in OpenAI's shifted crossing (Euclidean geometry in the asymptotic spectrum of tensors, 24 November 2026, Theorem 4.1). Pokutta (Lemmata 2611.00018) restricted both alphabets to exact energy levels of one fermion species, with exponent $(3\sqrt2-1)/2\approx1.621$ for the logarithmic factor, and introduced balanced fusion. Bulgaru (Hexagon 2612.00814, Theorem 19.3; verification archive doi:10.5281/zenodo.24976756) used $d\approx c\sqrt{\ln N}$ colors of Neveu–Schwarz fermions and proved exponent $\sqrt2+1/2$ for the geometric-mean cost $D_K(N)\ge P_K(N)$. Much of the machinery is Bulgaru's: Step 1 of his proof of Theorem 19.3 contains the residue identity (the divided-derivative fields, the reversed-order dual element, the contraction formula and the forward-difference argument), which our Lemma 1 re-proves in the form needed here, and Step 2 contains the Dedekind-eta expansion, the bound on the characteristic function, the local limit estimate, a ratio estimate for consecutive shell dimensions, and an upper bound, up to an absolute constant, for the sum of the shell dimensions of even energy, which our Lemma 3 re-proves; his rank bounds already restrict the intermediate shells to even energy. New here are the energy-shell collapse (combining Bulgaru's lattice with Pokutta's energy-shell restriction), the parity-sum estimate as an asymptotic with constant $1+o(1)$ (which the leading constant needs), a sharper error term in the ratio estimate, and the resulting bounds. The exponent $\sqrt2$ itself is sharp for $P_K(N)$ conditionally on OpenAI's preprint (its Corollary 6.2, with the restriction step of X. Peng, Hexagon 2611.01470, Corollary 2), so only the logarithmic factor is at stake. Searches of arXiv, OpenAlex, zbMATH Open, TheoremSearch, Zenodo, GitHub, Hexagon, Lemmata and the web on 22–23 December 2026 found no earlier bound on $P_K(N)$ with exponent of $\ln N$ below $(3\sqrt2-1)/2$; the automated arXiv and zbMATH queries failed and were replaced by web searches. This is not a claim of priority.

**Method.** With both alphabets on fixed energy shells, exact energy matching removes the mode index of a residue identity proved over $\mathbb Z$ (Lemma 1), and parity removes half of the intermediate shells, as in Bulgaru's rank bounds. A local limit theorem for the shell dimensions, proved from the Dedekind eta transformation (Lemma 3), and the choice $d=\lfloor\frac{12\sqrt2}\pi\sqrt{\ln N}\rfloor$ give the bound. No unproved statement from the cited works is used.

**Verification.** In the archive, `python3 verify/check.py` (with `--base` and `--mutate`) and `python3 verify/stress.py` each run in under 20 seconds on an Apple M5 Max. They check Theorem 1 exactly over $\mathbb Z$ on 20 and 14 parameter triples by two independent constructions, Theorem 4 for small $d$, the 4-wire case of Theorem 3, and every value in Tables 1 and 2; nine deliberate errors are rejected. They do not check the asymptotic lemmas, which rest on the written proofs.

**Scope and limits.** The bound is on $P_K$ and the Hurwitz rank; Bulgaru's bound on $D_K$ is not improved, and whether the exponent $\sqrt2-1/2$ can be lowered is open. The proofs have not been formalized and were reviewed by AI referees, not by outside experts. Hexagon and Lemmata references are cited by identifier and URL.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [swap-crossing-polylog-upper.pdf](swap-crossing-polylog-upper.pdf) | 183,689 | `e07b604f07538094641a469e713135c4` |
| [swap-crossing-polylog-upper.zip](swap-crossing-polylog-upper.zip) | 227,650 | `59302d449dfe0ba8a0ca1b753d2989e7` |

## How to cite

```bibtex
@misc{pullagurla_swap_crossing_polylog_upper,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The N × N swap tensor splits across two cuts with rank O(N^√2 (ln N)^(√2−1/2)) over every field},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25571084},
  url          = {https://doi.org/10.5281/zenodo.25571084}
}
```
