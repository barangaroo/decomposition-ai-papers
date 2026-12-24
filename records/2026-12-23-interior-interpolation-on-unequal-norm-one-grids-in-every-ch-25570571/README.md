# Interior interpolation on unequal norm-one grids in every characteristic: an elementary proof and a conditional linear-degree bound in dimension three

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25570571.svg)](https://doi.org/10.5281/zenodo.25570571)

- **Read:** [gj26-interior-interpolation-elementary-v2.pdf](gj26-interior-interpolation-elementary-v2.pdf) · [web page](https://decomposition.ai/papers/gj26-interior-interpolation-elementary/) · [Zenodo record](https://zenodo.org/records/25570571)
- **Cite:** [doi:10.5281/zenodo.25570571](https://doi.org/10.5281/zenodo.25570571) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Polynomial Interpolation & Codes
- **Keywords:** polynomial interpolation, norm-one groups, Reed-Solomon codes, product expansion, inner generation, quantum locally testable codes, positive characteristic, Frobenius elimination, conditional result

## Abstract

Let $q_i=p^{a_i}$ ($1\le a_1<\dotsconditionally on lemmas of Gay and Jeronimo, interpolation in degree linear in $\tau$ for three directions. Preprint, not peer reviewed.

**New in version 2.** Version 1 is doi:10.5281/zenodo.25461797; its statements keep their numbers. Theorem 15 combines $r$ Frobenius shifts of a polynomial $F$ linearly: at a zero $z$ of $F$ in $\Omega$ where no partial derivative of the underlying polynomial vanishes, it gives a polynomial vanishing at the other zeros of $F$ in $\Omega$, with degree at most $r\tau^{r-1}$ times that of $F$ in each variable (Theorem 16: $\tau+2$ for $r=3$). Theorem 21 shows that a single Frobenius shift with a monomial substitution $X_i\mapsto X_i^{c_i}$ cannot isolate the first variable cheaply: on a family with $\tau=p^{4k}$, every such substitution with $p\nmid c_0$ multiplies the degree in some variable by at least $p^{2k^2+k}$ (for the exponents themselves, $p\nmid c_j$ for some $j$ forces $\max_i|c_i|\ge p^{2k^2+k-1}$). These statements use no outside result. Theorems 19 and 20 are conditional: they assume Hypothesis (G$_p$), namely that Theorems 12.4, 12.5 and Lemmas 12.6, 12.8, 12.10–12.12, 12.14 and 12.15 of Gay and Jeronimo (an unrefereed preprint, version v2), stated there in characteristic two over an algebraically closed field, hold in characteristic $p$; for $p=2$ this is what that preprint states. Under it, Theorem 19 gives degree $216\lceil(1+p^{-1}+p^{-2})\tau\rceil\ell\le(378\tau+216)\ell$ for three directions ($24,192\,\ell$ at $\tau=64$, $p=2$, against $1.586\cdot10^{29}\,\ell$ from Theorem 12.2 of Gay and Jeronimo with $t=4$) and $2(\lceil\tau\rceil+1)\ell$ for two; Theorem 20 gives, for $r\le t$, $t\ge4$, a constant of order $\tau^{e_{t-2}}$ with $e_m=m!\sum_{j<m}1/j!$ ($e_2=4$, against the exponent $7$ of their constant at $t=4$).

**Background.** Gay and Jeronimo use their Theorem 12.2 to prove product expansion of Reed–Solomon codes on unequal norm-one grids (their Theorem 13.1), an input to their asymptotically good quantum locally testable codes. Their proof uses results adapted from textbooks of Hartshorne and Eisenbud, and Bézoutians; at their parameters $p=2$, $\tau=2^{t-1}$ the constant is $7.601\cdot10^{22}$ for $t=4$ and $4.027\cdot10^{38541}$ for $t=8$. Chen, Huang, Liu and Tang (arXiv:2609.28028v1) prove inner generation of zero sets on norm-one grids in characteristic two, using a cylinder-gluing theorem proved by sheaf cohomology; Tan and Zhu (*Uniform product expansion of Reed–Solomon codes on coprime-degree subfield grids*, November 2026, GitHub repository guanyuzhu2014/Uniform-product-expansion---theory-and-Lean-certification, commit 5e07f3a; cited in arXiv:2611.23762v1) write that induction out for subfield grids. Our record doi:10.5281/zenodo.25454467 proves the cylinder-gluing statement over every field. We found no earlier proof of Theorem 12.2 of Gay and Jeronimo in odd characteristic or without its algebraic geometry (arXiv, OpenAlex including works citing arXiv:2609.20780 and arXiv:2609.28028, TheoremSearch, zbMATH Open, Zenodo, GitHub; searched 21 December 2026), and no earlier statement of Theorems 15, 16, 19, 20 or 21 (searched again 23 December 2026). This is not a claim of priority. Bafna, Li and Nguyen (arXiv:2609.26735v1) construct quantum locally testable codes assuming a product-expansion conjecture for Reed–Solomon codes on norm-one sets in characteristic two (their Conjecture 5.6); the case of it used in their Lemma 5.7, with dimensions in a two-sided window, is covered by Theorem 13.1 of Gay and Jeronimo and by our Theorem 6 at $p=2$; the case of small dimensions is not addressed here.

**Method.** Theorem 1 isolates one partial derivative at a time on norm-one grids, for every prime $p$ and all exponents, with degree factor $p^{D(\mathbf a)}$, $D(\mathbf a)=\mathrm{lcm}_{i<k}\gcd(a_i,a_k)$, generalizing a lemma of Chen–Huang–Liu–Tang. Proposition 5 runs the Tan–Zhu induction on norm-one grids with Theorem 1 for the isolation step, the cylinder-gluing theorem of doi:10.5281/zenodo.25454467 for the gluing step, and a coordinate-wise union bound that makes the bookkeeping collapse by Pascal's identity. The five linear-algebra lemmas of the Tan–Zhu manuscript that the induction uses are proved in every characteristic in an appendix. At $p=2$, $\tau=2^{t-1}$ the constant becomes $538{,}816$ (or $38{,}560$ with the second sequence) for $t=4$ and $4.763\cdot10^{139}$ (or $1.818\cdot10^{134}$) for $t=8$. The same route gives the product-expansion constant $\rho=\frac1t(\epsilon/(\kappa_t\tau))^t$, with $\log_{10}\rho=-23.53$ instead of $-102.96$ at $t=4$, $\tau=8$, $\epsilon=1/4$. For two directions the constant is $O(\tau^2)$ and no constant below $\sqrt\tau$ works. In version 2, Corollary 17 of Theorems 15 and 16 replaces, inside the proof of Theorem 12.2 of Gay and Jeronimo, the step that needs a lowest degree level proportional to $\tau$; this gives Theorems 19 and 20. Figure 1 shows the lower-bound configuration and the constants, Figure 2 the constants of version 2.

**Verification.** The statements are proved on paper. `verify/check.py` checks the integer sequences, computes the constants as exact integers and fractions, runs the isolation construction in exact arithmetic over $\mathrm{GF}(p^s)$ for $p=2,3,5$, and checks the inner-generation conclusion at $H=\kappa^P_2 d$, the duality lemma, the parity test, the union lemma, the lower bound and the shift bound on finite cases. `verify/stress.py` recomputes these by other routes and rejects 7 mutations. `verify/multishift.py` checks Theorems 15 and 16 by exact polynomial identities over $\mathrm{GF}(2^{12})$ and $\mathrm{GF}(3^6)$, every inequality in the proofs of Theorems 19 and 20, the new tables and Theorem 21; `verify/stress_multishift.py` evaluates the construction pointwise with separate field arithmetic, recomputes the tables, searches a full period for Theorem 21 and rejects 6 mutations. All refuse to run under `python3 -O`.

**Scope and limits.** Every statement of version 1 is proved in the paper, except that Proposition 5, and hence Theorems 2 and 6 and the upper bound for two directions, use Theorem 1(2) of doi:10.5281/zenodo.25454467, our published record, which is not peer reviewed; the collective part of Theorem 6 also uses Lemma 6.2 of Gay and Jeronimo. The structure of the induction and the statements of the five appendix lemmas come from the unrefereed Tan–Zhu manuscript; the proofs given do not rely on it. Theorems 19 and 20 of version 2 are conditional on Hypothesis (G$_p$) (lemmas of an unrefereed preprint; for odd $p$ their proofs were read but are not written out here). At $\tau=2^{t-1}$ the elementary constants of Theorem 2 are smaller than those of Theorem 20; for fixed $t$ and large $\tau$ the constants of Gay and Jeronimo and of Theorem 20 are smaller than those of Theorem 2, and a constant polynomial in both $t$ and $\tau$ remains open. The proofs were read by AI referees, not by specialists. Nothing is formalised in a proof assistant.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [gj26-interior-interpolation-elementary-v2.pdf](gj26-interior-interpolation-elementary-v2.pdf) | 350,213 | `db1cb0e2a33d075a40d262898a093da6` |
| [gj26-interior-interpolation-elementary-v2.zip](gj26-interior-interpolation-elementary-v2.zip) | 498,469 | `163960cf24d36b131aff0e32d4eab1bb` |

## How to cite

```bibtex
@misc{pullagurla_gj26_interior_interpolation_elementary,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Interior interpolation on unequal norm-one grids in every characteristic: an elementary proof and a conditional linear-degree bound in dimension three},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25570571},
  url          = {https://doi.org/10.5281/zenodo.25570571}
}
```
