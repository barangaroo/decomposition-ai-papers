# Smaller upper bounds on independent sets in the (d+1)-th strong power of the cycle of length k·2ᵈ+1, k odd

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25566622.svg)](https://doi.org/10.5281/zenodo.25566622)

- **Read:** [odd-cycle-strong-powers-algebraic.pdf](odd-cycle-strong-powers-algebraic.pdf) · [web page](https://decomposition.ai/papers/odd-cycle-strong-powers-algebraic/) · [Zenodo record](https://zenodo.org/records/25566622)
- **Cite:** [doi:10.5281/zenodo.25566622](https://doi.org/10.5281/zenodo.25566622) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Graphs and Networks
- **Keywords:** independence number, strong product, odd cycles, Shannon capacity, zero-error codes, cube packing in the torus, stability

## Abstract

Let $d \ge 3$, let $k \ge 1$ be odd and let $p = k \cdot 2^d + 1$. We prove that every independent set in the strong power $C_p^{\boxtimes (d+1)}$ of the $p$-cycle (equivalently, every zero-error code of length $d+1$ for the channel with confusability graph $C_p$) has at most $\frac{k p^d}{2} - \frac{11}{32}\,\frac{p^{d-1}}{18^{d-2}}$ elements, and fewer than $\frac{k p^3}{2} - \frac{11}{192}\,p^2$ when $d = 3$. An exact integer form of the argument gives, for example, $\alpha(C_{17}^{\boxtimes 5}) \le 41{,}731$, $\alpha(C_{25}^{\boxtimes 4}) \le 23{,}381$ and $\alpha(C_{33}^{\boxtimes 6}) \le 19{,}567{,}396$. The proofs are on paper (not formalised); three separately written scripts check the lemmas on finite ranges, random near-maximum independent sets and every value in the tables. Preprint, not peer reviewed.

**Background.** The general upper bounds for $\alpha(C_{2\ell+1}^{\boxtimes D})$ are the Lovász bound $\vartheta(C_p)^D$ and the fractional bound $\lfloor \frac{p}{2}\alpha(C_p^{\boxtimes (D-1)}) \rfloor$. Bohman, Holzman and Natarajan (Electron. J. Combin. 20(3) (2013) #P10, doi:10.37236/2598) note that the only parameters with a better known bound (apart from two small examples) are $D \ge 3$, $\ell \equiv 2^{D-2} \pmod{2^{D-1}}$, where Baumert, McEliece, Rodemich, Rumsey, Stanley and Taylor (1971) proved the fractional bound minus $1$ (the author's companion record, which read the 1971 paper, says that it states this bound and gives the argument for $C_{13}^{\boxtimes 3}$); for $D = d + 1$ this is $\frac{k p^d - 3}{2}$ with $p = k \cdot 2^d + 1$, $k$ odd. Our bounds are below $\frac{k p^d - 3}{2}$ for every such pair with $D \ge 4$ (the case $D = 3$ is treated by Bohman, Holzman and Natarajan). In this family the Lovász bound is not stronger than the fractional bound except for $C_9^{\boxtimes 4}$, where it gives $361$. For $k = 1$ our bounds imply the bound $\frac{p^d - p}{2}$ of the author's companion record (doi:10.5281/zenodo.25557889). For $C_9^{\boxtimes 4}$ our method gives $358$, weaker than the computer-assisted $352$ of that record and than the bound $350$ that Bohman, Holzman and Natarajan report from unpublished work. We searched arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo, GitHub and the Hexagon preprint server on 23 December 2026, and listed the works citing the two papers of Bohman, Holzman and Natarajan (OpenAlex was partly rate-limited and zbMATH Open partly failed; the citing works were listed through Semantic Scholar). Apart from the companion record and the unpublished $350$ we found no upper bound below $\frac{k p^d - 3}{2}$ for these graphs; this is a report of our search, not a claim of priority.

**Method.** Starting from the classification of maximum independent sets in $C_{k 2^m + 1}^{\boxtimes m}$ by Bohman, Holzman and Natarajan (Electron. J. Combin. 16 (2009) #N26, doi:10.37236/264), we prove by induction on the dimension that an independent set within an explicit distance $\tau_m \ge (p/18)^{m-2} - 1$ of the maximum determines a unique affine hyperplane $H^*$ of that classification: every nearly maximum slice carries the hole hyperplane cut out of $H^*$, and on every full slice the holes are exactly those of $H^*$; their 2013 paper remarks that such structural information could possibly be obtained inductively, and they had earlier stability results for $C_{8n+5}^{\boxtimes 2}$ and (unpublished) for $C_9^{\boxtimes 2}$ and $C_9^{\boxtimes 3}$. For odd $k$, a $2$-adic valuation argument shows that no independent set in $C_p^{\boxtimes (d+1)}$ has nearly maximum slices on three axes at once (this fails for even $k$), and a counting argument around one slice gives the bound.

**Verification.** From the unpacked archive run `bash reproduce.sh`, `python3 cleanroom_check.py` and `python3 stress.py` in `verify/` (about 6 s, 2 s and 6 s on an Apple M5 Max with Python 3.15.3; standard library only). `reproduce.sh` scans the main verifier for floating-point use and runs it; the other two scripts were written separately and share no code with it or with each other. Together they check the lemmas on finite ranges, the even-$k$ examples showing where odd $k$ is needed, Theorem 1 on random near-maximum independent sets, and every table value (by bisection and by brute force), with the Lovász integer parts from rational and 50-digit decimal enclosures of $\pi$; 7 mutations, including dropping the hypothesis that $k$ is odd, are caught. The scripts do not check the general proofs.

**Scope and limits.** The general proofs are on paper only; they were read by AI reviewers and have not been reviewed by human specialists. The gain over $\frac{k p^d - 3}{2}$ is of order $p^{d-1}$ for fixed $d$, small compared with the gap $\frac{k p^{d-1}}{2}$ to the product lower bound; no independence number is determined, and the Shannon capacity bound $\vartheta(C_p)$ is not improved. The 1971 paper of Baumert et al., Hales (1973), Lovász (1979) and Shannon (1956) were not read; apart from the standard formula $\vartheta(C_p) = \frac{p\cos(\pi/p)}{1+\cos(\pi/p)}$ for odd $p$, used for the Lovász values, they are cited as stated by Bohman, Holzman and Natarajan. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [odd-cycle-strong-powers-algebraic.pdf](odd-cycle-strong-powers-algebraic.pdf) | 190,472 | `2fc27a7a691f7e62c34144302f28299d` |
| [odd-cycle-strong-powers-algebraic.zip](odd-cycle-strong-powers-algebraic.zip) | 255,267 | `c3ca4e85c32d78ff664ba69b5a25d89b` |

## How to cite

```bibtex
@misc{pullagurla_odd_cycle_strong_powers_algebraic,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Smaller upper bounds on independent sets in the (d+1)-th strong power of the cycle of length k·2ᵈ+1, k odd},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25566622},
  url          = {https://doi.org/10.5281/zenodo.25566622}
}
```
