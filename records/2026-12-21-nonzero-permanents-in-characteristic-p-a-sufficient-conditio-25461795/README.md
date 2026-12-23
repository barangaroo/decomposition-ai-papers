# Nonzero permanents in characteristic p: a sufficient condition for the Wu–Yang theorem, with a uniform proof of small cases of Kahn's conjecture

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-21 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25461795.svg)](https://doi.org/10.5281/zenodo.25461795)

- **Read:** [kahn-tarsi-char-p.pdf](kahn-tarsi-char-p.pdf) · [web page](https://decomposition.ai/papers/kahn-tarsi-char-p/) · [Zenodo record](https://zenodo.org/records/25461795)
- **Cite:** [doi:10.5281/zenodo.25461795](https://doi.org/10.5281/zenodo.25461795) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Algebra & Geometry
- **Keywords:** permanent, Kahn permanent conjecture, permanent rank, positive characteristic, products of linear forms, hyperplane arrangements, combinatorial nullstellensatz

## Abstract

We show that the proof by Wu and Yang (arXiv:2612.29378v1, 17 December 2026, an unrefereed preprint) of their weighted coefficient theorem works over every field of prime characteristic $p$ under one more hypothesis. Their theorem, proved in characteristic zero, says that $\prod_iL_i^{p_i}$ has a monomial with nonzero coefficient whose exponent of each $x_j$ is at most $c_j$ when $\sum_{j\in J(S)}c_j\ge\sum_{i\in S}(p_i+1)$ for every nonempty $S$. The extra hypothesis is that, for a Hall pairing, every nonempty proper flat $F$ of the list $(x_1,\dots,x_n,L_1,\dots,L_r)$ has excess $m_F^+-m_F^-\le p$; the bound $p$ cannot be replaced by $p+1$. Consequences in characteristic $p$: an $r\times n$ matrix in which any $k$ rows have nonzero entries in at least $2k$ columns has an $r\times r$ submatrix with nonzero permanent when $r\le\lfloor p/2\rfloor$ (false for every $r\ge p$); for odd $p$ and invertible $A$, $[A\ A]$ has an $n\times n$ submatrix with nonzero permanent when $n\le(p+1)/2$, and when $n=(p+3)/2$ and every column of $A^{-1}$ has a zero entry; $[A\ B]$ has one for invertible $A,B$ when $n\le\lfloor p/2\rfloor$; the version with $2k-1$ columns holds for $r\le\lfloor p/4\rfloor$. Preprint, not peer reviewed.

**Background.** Kahn conjectured that $[A\ A]$ has an $n\times n$ submatrix with nonzero permanent for every invertible $A$ over every field (Yu, J. Combin. Theory Ser. A 85 (1999), Conjecture 2.2 of the preprint version); it holds in characteristic $2$ and $3$ and is recorded as open in google-deepmind/formal-conjectures. Wu and Yang proved it, and their other theorems, in characteristic zero; in characteristic $p$ their Theorem 1.1 fails for the all-ones $p\times2p$ matrix. Much of the four matrix statements was known: Yu reports Kahn's conjecture verified for $n\le4$, and his $3n/4$ theorem gives the two-matrix version for $n\le3$; Kirkup (Trans. Amer. Math. Soc. 360 (2008)) gives $[A\ A]$ for every invertible $A$ with a nonzero $(n-1)\times(n-1)$ subpermanent (Lemma 21, any field), and, when $d<p$, a nonzero $d\times d$ permanent for $d\times(2d-1)$ matrices with a configuration of his Proposition 5, including all matrices without zero entries (Corollary 6); Yu's survey (Preprints.org 202603.0035, Corollary A6.1) covers $n\times(2n-1)$ matrices with all $n\times n$ minors nonzero. We found no case of our corollaries that these results do not cover, and we claim no novelty for them; they are consequences of Theorem 1 with one uniform proof. Davis (December 2026) gave an independent proof in characteristic zero. Keevash (arXiv:2612.28575) and Zhou (doi:10.5281/zenodo.25294993, version of 18 December 2026) treat products with exponents $p-1$ in the algebra with square-zero variables; we did not find our statements implied by them. We found no earlier statement of the theorem (arXiv, OpenAlex including works citing arXiv:2612.29378 and Yu 1999, TheoremSearch, zbMATH Open, Zenodo, GitHub; searched 21 December 2026). This is not a claim of priority.

**Method.** We locate the three places where the argument of Wu and Yang uses characteristic zero: the exterior algebra must be alternating (this matters in characteristic $2$); the existence half of their Lemma 3.3 fails in characteristic $p$ (for $x_1^p\omega$) but is never used; and in their Lemma 4.2 a denominator factor $\lambda_F+k$ vanishes at $\lambda=0$ when $p\mid k$. We replace the ordering of the exchange steps there by one that keeps the running count away from multiples of $p$; such an ordering exists exactly when the excess is at most $p$. The other steps are used unchanged; Table 2 of the paper lists them. Figure 1 shows the two orderings.

**Verification.** The statements are proved on paper. `verify/check.py` tests the ordering lemma, the sharpness examples and the four corollaries on exhaustive and random matrices over $\mathbb{F}_p$ for $p\in\{2,3,5,7,11,13,17\}$ ($p=17$ only for the last corollary), with flat excesses computed from all flats; tests Theorem 1 in weighted form on random instances for $p=3,5,7$; checks two matrices over $\mathbb{F}_{11}$ against Kirkup's results; and runs the exchange construction of Wu and Yang $p$-adically for one $3\times3$ matrix and a Hall pairing, where some intermediate divisions are by non-units but the final identity holds. `verify/stress.py` recomputes the tests by other routes and rejects 9 altered copies of `check.py`. Both use exact arithmetic, run in under a minute and refuse to run under `python3 -O`.

**Scope and limits.** Theorem 1 depends on the steps of the unrefereed preprint of Wu and Yang that we use unchanged; we checked them in characteristic $p$ but did not rewrite them. The proofs were read by AI referees, not by specialists. We did not reproduce Yu's verification for $n\le4$. The largest $r$ in the matrix corollaries, Kahn's conjecture for larger $n$, and the Alon–Jaeger–Tarsi conjecture are not addressed. Nothing is formalised in a proof assistant.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [kahn-tarsi-char-p.zip](kahn-tarsi-char-p.zip) | 265,827 | `e58805738c764fbe280c6c1de89162a5` |
| [kahn-tarsi-char-p.pdf](kahn-tarsi-char-p.pdf) | 185,712 | `77f8612a4a05597ca945574eb8424d08` |

## How to cite

```bibtex
@misc{pullagurla_kahn_tarsi_char_p,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Nonzero permanents in characteristic p: a sufficient condition for the Wu–Yang theorem, with a uniform proof of small cases of Kahn's conjecture},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25461795},
  url          = {https://doi.org/10.5281/zenodo.25461795}
}
```
