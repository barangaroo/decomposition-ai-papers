# Nonzero permanents in characteristic p: an independent proof of special cases of results of Jafari and Moghaddamzadeh

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25597835.svg)](https://doi.org/10.5281/zenodo.25597835)

- **Read:** [kahn-tarsi-char-p.pdf](kahn-tarsi-char-p.pdf) · [web page](https://decomposition.ai/papers/kahn-tarsi-char-p/) · [Zenodo record](https://zenodo.org/records/25597835)
- **Cite:** [doi:10.5281/zenodo.25597835](https://doi.org/10.5281/zenodo.25597835) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Algebra & Geometry
- **Keywords:** permanent, Kahn permanent conjecture, permanent rank, positive characteristic, products of linear forms, hyperplane arrangements, combinatorial nullstellensatz

## Abstract

**Correction (version 2).** Version 1 of this record (21 December 2026, doi:10.5281/zenodo.25461795) said that we had found no earlier statement of its Theorem 1. That was wrong. A. Jafari and M. J. Moghaddamzadeh, "On the support of a product of linear forms, weighted permanents and additive bases" (Hexagon, hexagon:2612.05078v1, dated 20 December 2026, one day before version 1; an unrefereed preprint), prove Theorem 1 in a stronger form: over every field, with the excess bound required only for proper connected flats (their Theorem 4.3; complete proofs in all characteristics in their Section 8), with the same sharpness example (their Example 4.4). Their Corollary 4.6 (characteristic $p\ge2n-1$, any $k$ rows with nonzero entries in at least $2k-1$ columns), Corollary 4.8 (two bases, $p\ge2n-2$) and Theorem D(i) ($[A\ A]$ for $p=3$, or $p\ge5$ and $n\le p/2+2$) contain our Corollaries 3, 4(1), 4(2), 5 and 6. Earlier still, Q. Peng and P. Wu (doi:10.5281/zenodo.25056221, 10 December 2026, Lemma 4.2) and P. Wu and Q. Peng (doi:10.5281/zenodo.25063292, 11 December 2026, Theorem 2.1) proved Kahn's conjecture for $n\le4$ in every characteristic other than $2$ and $3$, and for $n\le6$ over $\mathbb{F}_5$ and $n\le5$ over $\mathbb{F}_7$; version 1 did not cite them. Nothing of substance in this record is new. We keep it as an independent proof, written without knowledge of these preprints, of special cases of their results. The mathematics, the statement numbering and the verification programs are unchanged from version 1. A table in the paper matches each statement with its earlier source; not contained there are only Corollary 4(3), which describes when our all-flats hypothesis holds, the explicit counterexample of Lemma 8, two elementary statements, and the finite computations. Preprint, not peer reviewed.

**What the paper proves.** We show that the proof by Wu and Yang (arXiv:2612.29378v1, 17 December 2026, an unrefereed preprint) of their weighted coefficient theorem works over every field of prime characteristic $p$ under one more hypothesis. Their theorem, proved in characteristic zero, says that $\prod_iL_i^{p_i}$ has a monomial with nonzero coefficient whose exponent of each $x_j$ is at most $c_j$ when $\sum_{j\in J(S)}c_j\ge\sum_{i\in S}(p_i+1)$ for every nonempty $S$. The extra hypothesis is that, for a Hall pairing, every nonempty proper flat $F$ of the list $(x_1,\dots,x_n,L_1,\dots,L_r)$ has excess $m_F^+-m_F^-\le p$; the bound $p$ cannot be replaced by $p+1$. Consequences in characteristic $p$: an $r\times n$ matrix in which any $k$ rows have nonzero entries in at least $2k$ columns has an $r\times r$ submatrix with nonzero permanent when $r\le\lfloor p/2\rfloor$ (false for every $r\ge p$); for odd $p$ and invertible $A$, $[A\ A]$ has an $n\times n$ submatrix with nonzero permanent when $n\le(p+1)/2$, and when $n=(p+3)/2$ and every column of $A^{-1}$ has a zero entry; $[A\ B]$ has one for invertible $A,B$ when $n\le\lfloor p/2\rfloor$; the version with $2k-1$ columns holds for $r\le\lfloor p/4\rfloor$. All of these are contained in the results cited above.

**Background.** Kahn conjectured that $[A\ A]$ has an $n\times n$ submatrix with nonzero permanent for every invertible $A$ over every field (Yu, J. Combin. Theory Ser. A 85 (1999), Conjecture 2.2 of the preprint version); it holds in characteristic $2$ and $3$ and is recorded as open in google-deepmind/formal-conjectures. Wu and Yang proved it, and their other theorems, in characteristic zero; in characteristic $p$ their Theorem 1.1 fails for the all-ones $p\times2p$ matrix. Besides the preprints above, cases of the matrix statements follow from Yu (1999; Kahn's conjecture reported verified for $n\le4$, and the two-matrix version for $n\le3$), Kirkup (Trans. Amer. Math. Soc. 360 (2008), Lemma 21, Proposition 5, Corollary 6) and Yu's survey (Preprints.org 202603.0035, Corollary A6.1). Davis (December 2026) gave an independent proof in characteristic zero. Keevash (arXiv:2612.28575) and Zhou (doi:10.5281/zenodo.25294993) treat products with exponents $p-1$. Jafari (hexagon:2612.04492v1, 19 December 2026, Appendix A) adapts the exchanges of Wu and Yang to characteristic $p$ for a different statement. The searches behind version 1 (21 December 2026) covered arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo and GitHub but not the Hexagon server; the searches of 24 December 2026 added Hexagon, searched by hand and by the search tool. This is not a claim of priority.

**Method.** We locate the three places where the argument of Wu and Yang uses characteristic zero: the exterior algebra must be alternating (this matters in characteristic $2$); the existence half of their Lemma 3.3 fails in characteristic $p$ (for $x_1^p\omega$) but is never used; and in their Lemma 4.2 a denominator factor $\lambda_F+k$ vanishes at $\lambda=0$ when $p\mid k$. We replace the ordering of the exchange steps there by one that keeps the running count away from multiples of $p$; such an ordering exists exactly when the excess is at most $p$. Jafari and Moghaddamzadeh use an interleaved ordering for the same purpose (their Lemma 8.11). The other steps of Wu and Yang are used unchanged; Table 3 of the paper lists them. Figure 1 shows the two orderings.

**Verification.** The statements are proved on paper. `verify/check.py` tests the ordering lemma, the sharpness examples and the four corollaries on exhaustive and random matrices over $\mathbb{F}_p$ for $p\in\{2,3,5,7,11,13,17\}$ ($p=17$ only for the last corollary), with flat excesses computed from all flats; tests Theorem 1 in weighted form on random instances for $p=3,5,7$; checks two matrices over $\mathbb{F}_{11}$ against Kirkup's results; and runs the exchange construction of Wu and Yang $p$-adically for one $3\times3$ matrix and a Hall pairing, where some intermediate divisions are by non-units but the final identity holds. `verify/stress.py` recomputes the tests by other routes and rejects 9 altered copies of `check.py`. Both use exact arithmetic, run in under a minute and refuse to run under `python3 -O`. They are unchanged from version 1.

**Scope and limits.** No statement is claimed as new. Our proof of Theorem 1 depends on the steps of the unrefereed preprint of Wu and Yang that we use unchanged; we checked them in characteristic $p$ but did not rewrite them. We read the cited statements of Jafari and Moghaddamzadeh and the proofs of their Proposition 8.6, Lemma 8.11, Theorem 4.3 and Theorem D; we did not check their other proofs or the computation behind Theorem 2.1 of Wu and Peng. The proofs of this record were read by AI referees, not by specialists. Nothing is formalised in a proof assistant.

**Version 2** (24 December 2026) corrects the prior-work statements of version 1 as described above: it adds a correction section with a table of earlier sources, rewrites the abstract, the title, the prior-work and related-work paragraphs and the scope section, adds the four preprints to the references and to the table of known results, names for each unchanged step of Wu and Yang the corresponding statement of Section 8 of Jafari and Moghaddamzadeh (for comparison), and replaces the archived search log. The theorems, proofs and verification programs are unchanged.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [kahn-tarsi-char-p.pdf](kahn-tarsi-char-p.pdf) | 214,686 | `613097cabea96d3f89fe008bfae5303e` |
| [kahn-tarsi-char-p.zip](kahn-tarsi-char-p.zip) | 255,820 | `97ba9467b742e16e36dd5fe01d488dd5` |

## How to cite

```bibtex
@misc{pullagurla_kahn_tarsi_char_p,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Nonzero permanents in characteristic p: an independent proof of special cases of results of Jafari and Moghaddamzadeh},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25597835},
  url          = {https://doi.org/10.5281/zenodo.25597835}
}
```
