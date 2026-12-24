# A divisibility criterion for simultaneous unrounded flattening ranks under two approximation errors

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25570129.svg)](https://doi.org/10.5281/zenodo.25570129)

- **Read:** [simultaneous-flattening-rank-divisibility.pdf](simultaneous-flattening-rank-divisibility.pdf) · [web page](https://decomposition.ai/papers/simultaneous-flattening-rank-divisibility/) · [Zenodo record](https://zenodo.org/records/25570129)
- **Cite:** [doi:10.5281/zenodo.25570129](https://doi.org/10.5281/zenodo.25570129) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** tensor flattening rank, two-error approximation, partial transpose, prime-power divisibility, simultaneous rank constraints, burst-erasure codes, Smith normal form, ordinary tensor rank

## Abstract

Let $Y$ be the zero-one tensor that equals one exactly when all copies of each shared label agree, with total alphabet product $N$. Approximate it as $Y=Z+G+E$ with two errors: $\ell^b Z$ is integral, every entry of $G$ is an integer multiple of $\ell^q$, and $\|E\|_F\le\epsilon\|Y\|_F$. Write $q/(b+q)=a/p$ in lowest terms and $d=\gcd(b,q)$. For a prime $\ell$ and $(\ell^{2d}-1)^{-1/2}\le\epsilon\le 1/(2\sqrt{NL})$, where $L$ is the largest requested flattening rank of $Y$, one approximation $Z$ has rank exactly $(a/p)$ times the rank of $Y$ on every requested cut if and only if $p$ divides the product of the sizes of the labels that every requested cut splits in the same way. The sufficiency holds for every denominator $p$ and every integer base. The rank lower bound is asserted only on requested cuts, and an explicit example shows it can fail on another cut. Further results count the largest number of saturated cuts, give an NP-complete graph decision problem, treat composite bases, and, for bipartite graphs of pair labels with fixed $0<\epsilon<1$, give the limit $(1-\epsilon^2)/(1+\lambda)$ of the normalized ordinary tensor rank as the alphabet product and $q$ grow with $b/q\to\lambda$. Preprint, not peer reviewed.

**Background.** The two-error model extends the dyadic model of OpenAI's unrefereed manuscript *Arithmetic tensor geometry* (Section 2) to a prime or integer base. Pullagurla (doi:10.5281/zenodo.25135691) proved necessity of the divisibility condition in the dyadic case and sufficiency for primes, powers of two and $p\le 13$; later records (doi:10.5281/zenodo.25181257, doi:10.5281/zenodo.25188615) covered further families, with $p=49$ the first denominator left unchecked. The one-digit frame is a signed form, from doi:10.5281/zenodo.25188615, of the burst-erasure frame of Hollmann and Tolhuizen (arXiv:0712.2182v1); the Smith-form step follows Nilsson's Research Note 04, Lemma 8. Searches of arXiv, Zenodo, GitHub and the web on 16 and 23 December 2026 found no earlier proof of sufficiency for every denominator; OpenAlex and GitHub rate limits restricted the citation searches. This is not a claim of priority.

**Method.** A recursion over mixed-radix digits keeps two prefix matrices whose ranks differ by one. A complementary rank identity on the last digit gives an integer matrix with diagonal one, cyclic band width $P-t$ and rank $t$ over every field after every subset of digit exchanges, with a weighted bound on its upper entries for nondecreasing prime digits. Inserted on the common labels, it gives the approximation. The converse uses integral minors, determinant rigidity and Smith forms.

**Verification.** From the unpacked archive run `check.py`, `stress.py`, `bases.py`, `train.py`, `products.py` and `outside.py` in `verify/` with Python 3.9 or later; together about one minute on one Apple M5 Max core. They check 31490 exchanged matrices over $\mathbb Q$ and $\mathbb F_2$, including every sorted prime factorization of sizes up to 50, and reject altered witnesses, in exact arithmetic. Lean 4.37.0 checks the complementary rank identity (Lemma 3) with axioms `propext`, `Classical.choice` and `Quot.sound`.

**Scope and limits.** All statements other than Lemma 3 are proved on paper, checked by AI referees and not by human experts. The finite checks do not replace the induction. Simultaneous attainment of rounded ranks, and composite bases with common labels at low precision, are not decided here. Text and code were produced with substantial help from AI systems, including OpenAI Codex; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [simultaneous-flattening-rank-divisibility.pdf](simultaneous-flattening-rank-divisibility.pdf) | 165,880 | `801605bcb75887379fae4f2d99bd4e0f` |
| [simultaneous-flattening-rank-divisibility.zip](simultaneous-flattening-rank-divisibility.zip) | 222,984 | `61a7438c2509a24e9dcf8c8e764250e2` |

## How to cite

```bibtex
@misc{pullagurla_simultaneous_flattening_rank_divisibility,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A divisibility criterion for simultaneous unrounded flattening ranks under two approximation errors},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25570129},
  url          = {https://doi.org/10.5281/zenodo.25570129}
}
```
