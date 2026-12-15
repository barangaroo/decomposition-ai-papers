# Premise Audit and Kronecker Interface Reduction for Conditional Subexponential Discrete-Logarithm Preprints

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24611927.svg)](https://doi.org/10.5281/zenodo.24611927)

- **Read:** [eth-tensor-contraction-dlp-audit.pdf](eth-tensor-contraction-dlp-audit.pdf) · [web page](https://decomposition.ai/papers/eth-tensor-contraction-dlp-audit/) · [Zenodo record](https://zenodo.org/records/24611927)
- **Cite:** [doi:10.5281/zenodo.24611927](https://doi.org/10.5281/zenodo.24611927) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Formal Verification · Formal Audits & Bridges
- **Keywords:** Exponential Time Hypothesis, tensor network contraction, discrete logarithm problem, Lean 4, formal verification, Kronecker substitution, exact certificates, computational complexity

## Abstract

Two late-2026 preprints on the discrete logarithm problem over $b$-bit prime fields $\mathbb{F}_p$ ($b=\lceil\log_2 p\rceil$) — Akshima, Bacho, Huang, Kiltz, Nishaburi, Nooripoor, Tittelbach, and Wiedijk (`bochum-crypto/subexponential-ecdl`, Las Vegas time $2^{O(b/(\log b)^{1/4})}$) and Liu, Zhang, and Ren (IACR ePrint 2026/3020, deterministic time $2^{O(b/\sqrt{\log\log b})}$, space $2^{O(b/(\log b)^{1/4})}$) — assume OpenAI's Appendix D Boolean tensor-network contraction theorem (`thm:tensor-contraction`). This note audits the machine-checked Lean 4 coverage and the finite-size activation threshold behind that external premise.

**Computational Result 1 (Lean 4 build and scope check).** Rebuilding OpenAI's `OAI.Algorithms.SubexponentialSAT.Main` (`12,014` Lake jobs) verifies the $3$ standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; `"enable_nanoda": false`) on width-$k$ CNF counting ($k\ge 2$, $n$ variables) at scale $n(\log\log(n+16))^2/\sqrt{\log(n+16)}$ and confirms $0$ declarations for Appendix D's `thm:tensor-contraction`.

**Theorem 2 (Kronecker-shift and supernode interface reduction).** For bipartite Boolean tensor networks on $\le Cs$ edges ($s\ge 2^{1440}$, maximum degree $\le\lceil s^{9/10}\rceil$) over $(\mathbb{Z}/2^{P_0}\mathbb{Z})[V]/(V^\ell)$, integer Kronecker substitution $V\mapsto 2^M$ with $M = U/2 + gP_0 + (g-1)(\lfloor\log_2\ell\rfloor+1)+2$, $B=\ell M+1$ and degree-ordered supernode clustering ($g=3K_\ell^8$, port load $O(s^{99/100})$, group-clique entry exponent $2gP/K_\ell = O(s^{799/800})$) reduce contraction to Anthropic's Lean 4 clique recursion (`CountedRecursion/Main.lean`, line 96). This preserves time $2^{O(s/\sqrt{\log s})}$, raises the plugged Lean state-size bound from $(s+\mathcal{L})^{O(1)}$ to $2^{\Theta(s/\sqrt{\log K_\ell})}$ via unary padding in `RoomWithin.lean` (line 106), and applies to closed bounded-degree networks rather than unbounded-arity partial contraction.

**Proposition 3 and Computational Result 4 (finite-size threshold and verifiers).** For OpenAI's constant $\varepsilon = 2^{-17}$, $\lfloor\varepsilon\rho\rfloor \ge \rho^{4/5}$ fails for all integers $1\le\rho\le 2^{85}-1$ and holds with equality at $\rho = 2^{85} = 38{,}685{,}626{,}227{,}668{,}133{,}590{,}597{,}632$, matching the $\varepsilon = 2^{-17}$ crossover analyses of Szeider (10.5281/zenodo.23688832) and Dias and Lima (arXiv:2611.00517). Under $\rho\le 2+\lfloor\log_2 m\rfloor$ with $m=\max\{2,\lceil(\lceil\log_2(b+2)\rceil)^{1/4}\rceil\}$, this requires $b > 2^{(2^{2^{85}-2}-1)^4}-2 > 2^{2^{2^{87}-9}}-2$. Two standalone zero-float verifiers (Python `int`/`Fraction` in `0.10 s`; C++20 `BigUInt` in `0.32 s`, `0.42 s` total on an Apple M5 Max) check $36$ level-schedule triples, the $2^{85}$ threshold, and exact Kronecker contraction on $6$ small networks ($6$ to $9$ vertices).

**What is and is not claimed.** Anthropic's `eth/` repository (`"enable_nanoda": true`) was inspected from source rather than rebuilt via `lake build`. Theorem 2 is a written proof (checked computationally on $6$ small graphs), not a Lean 4 formalization, and does not formalize partial contraction of networks with high-arity factor-base lookup tables. No priority is claimed on the $\varepsilon = 2^{-17}$ or $2^{85}$ crossover constants, and OpenAI's and Anthropic's ETH refutations are not audited for correctness here. Because `eprint.iacr.org` sits behind an interactive browser challenge, ePrint 2026/3020 is cited from its indexed public abstract and metadata. This note has not been refereed.

The archive contains the paper (`paper/main.tex` and `paper/main.pdf`), both verifiers, a one-command runner (`verify/run_verify.sh`, `0.42 s`), and path-scrubbed verification and Lean axiom logs.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [eth-tensor-contraction-dlp-audit-v1.zip](eth-tensor-contraction-dlp-audit-v1.zip) | 194,232 | `b37d8334430bb0ce8492ba474329f4bc` |
| [eth-tensor-contraction-dlp-audit.pdf](eth-tensor-contraction-dlp-audit.pdf) | 177,200 | `790cd3f5251d3ef0723af82a600932c7` |

## How to cite

```bibtex
@misc{pullagurla_eth_tensor_contraction_dlp_audit,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Premise Audit and Kronecker Interface Reduction for Conditional Subexponential Discrete-Logarithm Preprints},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24611927},
  url          = {https://doi.org/10.5281/zenodo.24611927}
}
```
