# Polynomial prime thresholds for generalized Alon–Jaeger–Tarsi matrix choosability via elimination of Nₖ-type sets

Aditya Reddy Pullagurla ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24887229.svg)](https://doi.org/10.5281/zenodo.24887229)

- **Read:** [ajt-polynomial-thresholds.pdf](ajt-polynomial-thresholds.pdf) · [web page](https://decomposition.ai/papers/ajt-polynomial-thresholds/) · [Zenodo record](https://zenodo.org/records/24887229)
- **Cite:** [doi:10.5281/zenodo.24887229](https://doi.org/10.5281/zenodo.24887229) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Extremal Combinatorics
- **Keywords:** Alon–Jaeger–Tarsi conjecture, matrix choosability, group ring, finite fields, balanced sets, computer-assisted verification

## Abstract

Nagy and Pach (J. Eur. Math. Soc., DOI 10.4171/JEMS/1640, arXiv:2107.03956v1) prove $(p-k,p-k)$-choosability of every $M\in\mathrm{GL}_n(\mathbb{F}_p)$ for primes $p>k^{Kk}$ ($K\ge 32$), under the condition $N_k(p)S_k(p)<p-1$ on the minimum sizes of $N_k$-type and $S_k$-type subsets of $\mathbb{F}_p$. This preprint removes the factor $N_k(p)$ from that condition and then bounds $S_k(p)$ explicitly.

- **Theorem 1.** For a prime $p$ and $k_1,k_2\ge 1$ with $p\ge 2\max(k_1,k_2)+1$ and $S_{k_1}(p)S_{k_2}(p)<p$, every $M\in\mathrm{GL}_n(\mathbb{F}_p)$ is $(p-k_1,p-k_2)$-choosable.
- **Theorem 2.** (a) Every $M$ is $(p-k,p-k)$-choosable for all primes $p\ge 85000\,k^7(k+1)^2$, an $O(k^9)$ threshold. (b) Every $M$ is $(p-1,p-k)$-choosable for all primes $p\ge\max(500,36k^2\lfloor\log_2 p\rfloor^2)$.
- **Theorem 3.** $N_k(p)\ge\lceil\sqrt p\rceil$ for $k\ge 2$, $p\ge 2k+1$; and $S_k(p)\le\exp\big(3\sqrt{\log p\cdot\log(4(k+1))}\big)$ for $p\ge(4(k+1))^9$.
- **Theorem 4.** For $k_1=k_2=1$: a minimal-dimension counterexample satisfies $d_{\min}(K^\perp)\ge p$ (sharp at $p=3$), any counterexample to $(p-1,p-1)$-choosability has $n\ge p-1$, and an exact MacWilliams identity for a unique-sum energy.

**Checks.** Two independent exact verifiers (Python standard library; C++17) re-check ten concrete $S_k$-type sets, the threshold inequalities on the tested ranges of $k$, small group-ring non-vanishing and the $p=3$ tetracode vanishing, and the Theorem 4 identities, with mutation tests. To run: unzip, then `python3 verify/verify_python.py` and `clang++ -O3 -std=c++17 verify/verify_cpp.cpp -o v && ./v`. Each finishes in under 0.1 s.

**What this does not show.** The verifiers check finite instances; the general proofs are on paper and are not machine-checked. Theorem 1 does not close any of the 17 open primes $\{5,7,\dots,61,79\}$ for $k_1=k_2=1$. Not read in full: Jaeger 1982, the body of arXiv:2604.26320, Nedev 2009, and the published JEMS version (the arguments cite arXiv v1). The prior-work search (arXiv, OpenAlex, Zenodo, web; 2026-12-06) found no earlier result of this kind, which does not rule one out. The proofs were written with substantial help from AI systems and reviewed by AI referees; no human specialist has read them.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [ajt-polynomial-thresholds.pdf](ajt-polynomial-thresholds.pdf) | 140,558 | `4cf864d9cc9f25ee25686c116e117432` |
| [ajt-polynomial-thresholds-v1.zip](ajt-polynomial-thresholds-v1.zip) | 176,057 | `6bd68aa734564ceb9cedd93e83281bc4` |

## How to cite

```bibtex
@misc{pullagurla_ajt_polynomial_thresholds,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Polynomial prime thresholds for generalized Alon–Jaeger–Tarsi matrix choosability via elimination of Nₖ-type sets},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24887229},
  url          = {https://doi.org/10.5281/zenodo.24887229}
}
```
