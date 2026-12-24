# Over every field, b identical copies of an order-d tensor can have rank about the (d−1)th root of b times one copy

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25573353.svg)](https://doi.org/10.5281/zenodo.25573353)

- **Read:** [order-d-identical-direct-sums.pdf](order-d-identical-direct-sums.pdf) · [web page](https://decomposition.ai/papers/order-d-identical-direct-sums/) · [Zenodo record](https://zenodo.org/records/25573353)
- **Cite:** [doi:10.5281/zenodo.25573353](https://doi.org/10.5281/zenodo.25573353) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** tensor rank, direct sum, Strassen's direct sum conjecture, identical copies, higher-order tensors, thin matrix multiplication, border rank, symmetric rank, Waring rank

## Abstract

For a tensor $T$ of order $d$ over a field, let $R(T)$ be its rank and $T^{\oplus b}$ the direct sum of $b$ copies of $T$ in disjoint coordinates. For every field, every order $d\ge3$, every $B\ge2$ and every $\varepsilon>0$, we prove that there are order-$d$ tensors of arbitrarily large rank with $R(T^{\oplus b})\le b^{1/(d-1)+\varepsilon}R(T)$ for all $1\le b\le B$, and likewise for symmetric tensors under ordinary rank and under weighted symmetric rank. Hence the infimum of $R(T^{\oplus b})/(bR(T))$ over order-$d$ tensors lies in $[1/b,\,b^{-(d-2)/(d-1)}]$, and its infimum over all orders is $1/b$. The proof uses no unrefereed result. We also show that over every field the thin order-$d$ star-contraction tensor $S_{d-1}(L;u)$, $u\le\frac12L^{\alpha_d}$, has rank between $L^{d-1}$ and $L^{d-1}$ times a polylogarithmic factor, and that concise symmetric tensors in dimension $n$ can save order $n^{d-1}$ on two copies. At order 3 such a bound follows over every field from Coppersmith's bound and restriction of scalars, and at order 4 the exponent $d-1$ was known over the complex numbers (Christandl and Zuiddam); the bound over every field with a polylogarithmic factor for orders $d\ge4$ is what we add. Preprint, not peer reviewed.

**Background.** Chen and Friedland (arXiv:1708.08578v2, equations (5)–(6)) state the conjecture $R(T^{\oplus k})=kR(T)$ for identical copies of complex tensors. Strassen's direct sum conjecture fails for two different summands over every infinite field (Shitov, arXiv:1712.08660v1, Theorem 4) and over the binary field (Siyuan Li, Hexagon preprint 2612.04423v1). On MathOverflow (question 444412), Shitov (order four) and Jin Xie (order three, complex numbers) give different summands whose joint rank over the sum of ranks tends to $1/2$; neither answer is refereed. For border rank, Christandl, Gesmundo, Michałek and Zuiddam (arXiv:2007.05458v2, Construction 4 and Theorem 3.5) give a direct-sum saving at order 4 from a grid identity of the same type as ours, with a much larger second summand, and Christandl and Zuiddam (arXiv:1606.04085v3, Lemma 4.2) show that the order-4 dome tensor, our $S_3(L;u)$ with $u=L^{1/4}$, has rank $L^{3+o(1)}$ over the complex numbers. Our earlier record doi:10.5281/zenodo.25555845 proved the order-3 case $R(T^{\oplus b})\le b^{1/2+\varepsilon}R(T)$ assuming Keewoo Lee's unrefereed theorem on thin matrix multiplication (arXiv:2612.07975v2, Theorem 1.1); without it, that record states only the two-copy range $[1/2,\,1-1/1240]$. Its argument also works with Coppersmith's bound $O(N^2\log^2N)$ for thin matrix multiplication (as stated by Lee, Theorem 4.1), applied over an extension field and followed by restriction of scalars over small finite fields, because polylogarithmic factors are absorbed. So the order-3 case, with two-copy range $[1/2,\,1/\sqrt2]$ over every field, follows from earlier work; the present note gives a self-contained proof of it and extends the result to every order $d\ge4$, which is new. Our searches on 23 December 2026 covered arXiv (four automated queries were rate-limited and repeated by web search), OpenAlex, TheoremSearch, zbMATH Open, Zenodo, GitHub, MathOverflow and the web. These searches missed the two papers of Christandl, Gesmundo, Michałek and Zuiddam and of Christandl and Zuiddam, which a referee pointed out and which we read at source on 24 December 2026. We found no earlier proof of Theorem 1 for orders $d\ge4$, of the flag identity, or of a rank bound for the thin star contraction with a polylogarithmic factor over every field for orders $d\ge4$. This is not a claim of priority.

**Method.** An identity with integer coefficients over nested flags of copy labels, which generalizes the subset identity of doi:10.5281/zenodo.25555845, splits $k$ copies along $d-1$ mode cuts into about $(d+1)k^{1/(d-1)}$ cut tensors per flag. Each group of cut tensors is a restriction of a thin star-contraction tensor. Its rank is bounded over every field by a border-rank identity on a grid of side $2d-1$ or $2d$, a variant for every order of Schönhage's construction for partial matrix multiplication and of Construction 4 of Christandl, Gesmundo, Michałek and Zuiddam, followed, as in Coppersmith's thin matrix multiplication bound (doi:10.1137/0211037, as reviewed by Lee), by Kronecker powering, Lagrange interpolation and restriction of scalars. A counting argument, an inclusion–exclusion symmetrization valid in every characteristic and a choice of the number of copies, as in the earlier record, give Theorem 1.

**Verification.** All theorems are proved on paper. From the unpacked archive, `python3 verify/micro_test.py`, `python3 verify/independent_check.py` and `python3 verify/stress.py` check finite instances of the identities and constants in exact arithmetic: for example, the construction of Theorem 3 entry by entry over $\mathbb{F}_{101}$ (1,500,704 entries for the flag identity alone, 988,480 entries including the step through an explicit decomposition of $S_{d-1}(2;u)$), the grid identity coefficient by coefficient with its lower coefficients zero, and explicit decompositions over $\mathbb{F}_2$ and $\mathbb{F}_5$. The character sums of the grid identity are computed exactly for orders 3 to 8; for orders 5 to 8 they are computed by counting exponents. `micro_test.py --mutate` rejects 4 mutations, `stress.py` checks that a fifth is rejected by two checks, and every program refuses `python3 -O`. Each program took under 1 second on an Apple M5 Max with Python 3.9 or later (tested with 3.9.6 and 3.15.3).

**Scope and limits.** At each fixed order the identical-copy infimum is only located in $[1/b,\,b^{-(d-2)/(d-1)}]$; the value $1/b$ is an infimum over all orders. The tensors of Theorem 1 come from a counting argument, not an explicit family. The thin-contraction bound carries a polylogarithmic factor and a small exponent range. At order 3, Theorem 1 also follows over every field from the earlier record with Coppersmith's bound and restriction of scalars; the new cases are orders 4 and up. We did not read Coppersmith's or Schönhage's papers and cite them for the origin of the method only, through the reviews of Lee and of Christandl, Gesmundo, Michałek and Zuiddam; no result depends on them or on Lee's preprint. The proofs have been checked by AI referees and the author, not by peer review, and are not formalized. Code is MIT licensed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [order-d-identical-direct-sums.pdf](order-d-identical-direct-sums.pdf) | 231,007 | `5690bdf453e068e446b6273ec6cc1b89` |
| [order-d-identical-direct-sums.zip](order-d-identical-direct-sums.zip) | 308,383 | `91409c1bf94ab2eabd8397f18ede0b04` |

## How to cite

```bibtex
@misc{pullagurla_order_d_identical_direct_sums,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Over every field, b identical copies of an order-d tensor can have rank about the (d−1)th root of b times one copy},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25573353},
  url          = {https://doi.org/10.5281/zenodo.25573353}
}
```
