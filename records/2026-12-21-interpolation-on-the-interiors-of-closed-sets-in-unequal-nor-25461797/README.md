# Interpolation on the interiors of closed sets in unequal norm-one grids, in every characteristic, by an elementary induction

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-21 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25461797.svg)](https://doi.org/10.5281/zenodo.25461797)

- **Read:** [gj26-interior-interpolation-elementary.pdf](gj26-interior-interpolation-elementary.pdf) · [web page](https://decomposition.ai/papers/gj26-interior-interpolation-elementary/) · [Zenodo record](https://zenodo.org/records/25461797)
- **Cite:** [doi:10.5281/zenodo.25461797](https://doi.org/10.5281/zenodo.25461797) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Polynomial Interpolation & Codes
- **Keywords:** polynomial interpolation, norm-one groups, Reed-Solomon codes, product expansion, inner generation, quantum locally testable codes, positive characteristic

## Abstract

Let $q_i=p^{a_i}$ ($1\le a_1<\dots

**Background.** Gay and Jeronimo use their Theorem 12.2 to prove product expansion of Reed–Solomon codes on unequal norm-one grids (their Theorem 13.1), an input to their asymptotically good quantum locally testable codes. Their proof uses results adapted from textbooks of Hartshorne and Eisenbud, and Bézoutians; at their parameters $p=2$, $\tau=2^{t-1}$ the constant is $7.601\cdot10^{22}$ for $t=4$ and $4.027\cdot10^{38541}$ for $t=8$. Chen, Huang, Liu and Tang (arXiv:2609.28028v1) prove inner generation of zero sets on norm-one grids in characteristic two, using a cylinder-gluing theorem proved by sheaf cohomology; Tan and Zhu (*Uniform product expansion of Reed–Solomon codes on coprime-degree subfield grids*, November 2026, GitHub repository guanyuzhu2014/Uniform-product-expansion---theory-and-Lean-certification, commit 5e07f3a; cited in arXiv:2611.23762v1) write that induction out for subfield grids. Our record doi:10.5281/zenodo.25454467 proves the cylinder-gluing statement over every field. We found no earlier proof of Theorem 12.2 of Gay and Jeronimo in odd characteristic or without its algebraic geometry (arXiv, OpenAlex including works citing arXiv:2609.20780 and arXiv:2609.28028, TheoremSearch, zbMATH Open, Zenodo, GitHub; searched 21 December 2026). This is not a claim of priority. Bafna, Li and Nguyen (arXiv:2609.26735v1) construct quantum locally testable codes assuming a product-expansion conjecture for Reed–Solomon codes on norm-one sets in characteristic two (their Conjecture 5.6); the case of it used in their Lemma 5.7, with dimensions in a two-sided window, is covered by Theorem 13.1 of Gay and Jeronimo and by our Theorem 6 at $p=2$; the case of small dimensions is not addressed here.

**Method.** Theorem 1 isolates one partial derivative at a time on norm-one grids, for every prime $p$ and all exponents, with degree factor $p^{D(\mathbf a)}$, $D(\mathbf a)=\mathrm{lcm}_{i<k}\gcd(a_i,a_k)$, generalizing a lemma of Chen–Huang–Liu–Tang. Proposition 5 runs the Tan–Zhu induction on norm-one grids with Theorem 1 for the isolation step, the cylinder-gluing theorem of doi:10.5281/zenodo.25454467 for the gluing step, and a coordinate-wise union bound that makes the bookkeeping collapse by Pascal's identity. The five linear-algebra lemmas of the Tan–Zhu manuscript that the induction uses are proved in every characteristic in an appendix. At $p=2$, $\tau=2^{t-1}$ the constant becomes $538{,}816$ (or $38{,}560$ with the second sequence) for $t=4$ and $4.763\cdot10^{139}$ (or $1.818\cdot10^{134}$) for $t=8$. The same route gives the product-expansion constant $\rho=\frac1t(\epsilon/(\kappa_t\tau))^t$, with $\log_{10}\rho=-23.53$ instead of $-102.96$ at $t=4$, $\tau=8$, $\epsilon=1/4$. For two directions the constant is $O(\tau^2)$ and no constant below $\sqrt\tau$ works. Figure 1 shows the lower-bound configuration and the constants.

**Verification.** The statements are proved on paper. `verify/check.py` checks the integer sequences, computes the constants as exact integers and fractions, runs the isolation construction in exact arithmetic over $\mathrm{GF}(p^s)$ for $p=2,3,5$, and checks the inner-generation conclusion at $H=\kappa^P_2 d$, the duality lemma, the parity test, the union lemma, the lower bound and the shift bound on finite cases. `verify/stress.py` recomputes these by other routes and rejects 7 mutations. Both run in a few seconds and refuse to run under `python3 -O`.

**Scope and limits.** Every statement is proved in the paper, except that Proposition 5, and hence Theorems 2 and 6 and the upper bound for two directions, use Theorem 1(2) of doi:10.5281/zenodo.25454467, our published record, which is not peer reviewed; the collective part of Theorem 6 also uses Lemma 6.2 of Gay and Jeronimo. The structure of the induction and the statements of the five appendix lemmas come from the unrefereed Tan–Zhu manuscript; the proofs given do not rely on it. The comparison with Gay and Jeronimo is at $p=2$, $\tau=2^{t-1}$, $t\le8$; for fixed $t$ and large $\tau$ their constants are smaller, and a constant polynomial in both $t$ and $\tau$ by an elementary proof remains open. The proofs were read by AI referees, not by specialists. Nothing is formalised in a proof assistant.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [gj26-interior-interpolation-elementary.zip](gj26-interior-interpolation-elementary.zip) | 349,751 | `88888a51b9d580a7b31d9103b8acebbb` |
| [gj26-interior-interpolation-elementary.pdf](gj26-interior-interpolation-elementary.pdf) | 247,799 | `16868ab0de255f861ad2b7046fbf9f4f` |

## How to cite

```bibtex
@misc{pullagurla_gj26_interior_interpolation_elementary,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Interpolation on the interiors of closed sets in unequal norm-one grids, in every characteristic, by an elementary induction},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25461797},
  url          = {https://doi.org/10.5281/zenodo.25461797}
}
```
