# When does a random graph contain a given graph? The second Kahn–Kalai bound with coefficient 51.4

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-31 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25807134.svg)](https://doi.org/10.5281/zenodo.25807134)

- **Read:** [second-kahn-kalai-bound-v2.pdf](second-kahn-kalai-bound-v2.pdf) · [web page](https://decomposition.ai/papers/second-kahn-kalai-bound/) · [Zenodo record](https://zenodo.org/records/25807134)
- **Cite:** [doi:10.5281/zenodo.25807134](https://doi.org/10.5281/zenodo.25807134) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Probability and Stochastic Geometry · Random Graphs
- **Keywords:** random graphs, thresholds, expectation threshold, second Kahn-Kalai conjecture, subgraph containment, spread lemma, computer-assisted proof

## Abstract

**Result.** For every $n\ge2$ and every finite simple graph $H$ with $h\ge1$ edges and at most $n$ vertices, $p_c(n,H)\le\min\{1,60\,p_E(n,H)\max(1,\lfloor\log_2 h\rfloor)\}$. Here $p_c(n,H)$ is the least edge density at which the random graph $G(n,p)$ contains a copy of $H$ with probability at least $1/2$, and $p_E(n,H)$ is the least density at which every subgraph of $H$ has at least $1/2$ expected copies (ordinary copies). For $h\ge2$ also $p_c(n,H)\le p_E(n,H)\big(49\log_2h+\sqrt{363.3\log_2h+87}+11.72\big)$, which is smaller than $60\,p_E\lfloor\log_2h\rfloor$ for every $h\ge4096$. Hence $p_c\le51.4\,p_E(1+\log_2h)$ for every $h\ge1$. The first bound gives $p_c\le60\,p_E(1+\log_2 h)$ and $p_c\le120\,p_E\log_2|V(H)|\le120\,p_E\log_2 n$. Preprint, not peer reviewed.

**Version 2** adds the second bound (Theorem 2) with its proof, a comparison figure and three programs. Theorem 1 and its proof are unchanged.

**Background.** Kahn and Kalai (Combin. Probab. Comput. 16 (2007); arXiv:math/0603218v2, Conjecture 2) conjectured that $p_c(H)$ is at most a universal constant times $p_E(H)$ times a logarithm, the second Kahn–Kalai conjecture. OpenAI proved it in a manuscript dated 24 September 2026 (openai/math, commit 0364b3e0, Theorem 1.1) with the coefficient $2048e^{50}\approx1.062\times10^{25}$ for $p_E(1+\log_2 h)$. A public draft of 9 October 2026 (acprk/openai-math-remarks, R13) reports $99\,379$. Earlier partial results concern variants: Mossel, Niles-Weed, Sun and Zadik (arXiv:2209.03326v1) a modified threshold, Dubroff, Kahn and Park (arXiv:2508.14269v1) the bound with $\log^3 n$, and Tran (arXiv:2609.20546v2) the fractional threshold and special classes. We found no earlier bound with a coefficient as small as these (arXiv, OpenAlex, Semantic Scholar, Crossref, zbMATH Open, Zenodo, DataCite, GitHub and the web; searched 30–31 December 2026). This is not a claim of priority.

**Method.** The proof of the first bound refines the tree of disjoint graph extensions of OpenAI's manuscript, using the copy-count identity of Mossel, Niles-Weed, Sun and Zadik (arXiv:2209.03326v1) and the maximization of Tran (arXiv:2609.20546v2). It pairs consecutive extension steps, bounds the mass of failed starting choices by one second-moment estimate before any child is selected, treats the first level by a Laplace-transform inequality with positive association, and lets each round of the reduction stop as soon as it succeeds, reusing the samples it saves. The probability of finishing all rounds within the sample budget is bounded by an exact recurrence for at most 99 rounds and a variance bound beyond. For the second bound each tree node carries a deficit in place of a good or bad mark, only the increase of the deficit in a round is bounded, and a threshold is needed only at the root.

**Verification.** The first proof reduces to finitely many rational inequalities: 26 rows of a table, an estimate for all larger sizes, two moments and a recurrence for 99 distribution functions. Three separate programs check them in exact arithmetic (the third written from the paper alone); further programs enumerate small trees exactly and run mutation and damaged-table controls. The constants of the second bound rest on 372 rational rows, checked by two separate programs with rigorous rounding or exact fractions, and its key inequality is tested exactly on random small trees. The archive contains logs from a fresh unpacking.

**Scope and limits.** The programs check the finite arithmetic only; the probabilistic and combinatorial arguments are written proofs, checked by the author and by independent AI referees, not peer reviewed or formalised in a proof assistant. For small $h$ the first bound can be the better one. None of these coefficients is claimed to be optimal: the least coefficient for $p_E(1+\log_2 h)$ lies between $2\log 2$ and 51.4. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [second-kahn-kalai-bound-v2.zip](second-kahn-kalai-bound-v2.zip) | 304,935 | `2a29f9758fd95eb81ba87c3e52c3a910` |
| [second-kahn-kalai-bound-v2.pdf](second-kahn-kalai-bound-v2.pdf) | 204,007 | `ce601d0035bfb5238ba2213f937e0c12` |

## How to cite

```bibtex
@misc{pullagurla_second_kahn_kalai_bound,
  author       = {Pullagurla, Aditya Reddy},
  title        = {When does a random graph contain a given graph? The second Kahn–Kalai bound with coefficient 51.4},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25807134},
  url          = {https://doi.org/10.5281/zenodo.25807134}
}
```
