# Ordinary and symmetric border rank agree for cubics in n variables of border rank n+1 with a noncommuting nonsingular polar

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25594953.svg)](https://doi.org/10.5281/zenodo.25594953)

- **Read:** [cubic-border-rank-n-plus-one.pdf](cubic-border-rank-n-plus-one.pdf) · [web page](https://decomposition.ai/papers/cubic-comon-low-rank-border-rank/) · [Zenodo record](https://zenodo.org/records/25594953)
- **Cite:** [doi:10.5281/zenodo.25594953](https://doi.org/10.5281/zenodo.25594953) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** border rank, symmetric border rank, Waring rank, Comon's conjecture, Friedland's conjecture, cubic forms, secant varieties, Frobenius algebras, smoothable algebras

## Abstract

Let $F$ be a cubic form in $n$ essential variables over $\mathbb{K}=\mathbb{R}$ or $\mathbb{C}$ whose polar $T(e,\cdot,\cdot)$ at some point $e$ is nonsingular (its Hessian is not identically zero), and let $L_x=T(e,\cdot,\cdot)^{-1}T(x,\cdot,\cdot)$. The operators $L_x$ fail to commute exactly when $F$ is not the cubic $v\mapsto\lambda(v^3)$ of a commutative associative algebra with nondegenerate trace form $\lambda(xy)$. We prove that if the operators $L_x$ do not all commute and the ordinary border rank of $F$ over $\mathbb{K}$ is at most $n+1$, then the ordinary and the symmetric (Waring) border rank of $F$ over $\mathbb{K}$ both equal $n+1$, with no bound on $n$. Over $\mathbb{C}$, when the $L_x$ commute and $n\le 13$, smoothability of Gorenstein algebras of length at most 13 gives symmetric border rank at most $n$; together with the known case of minimal border rank, for complex cubics in at most 13 essential variables whose Hessian is not identically zero, ordinary border rank at most $n+1$ implies that the two border ranks agree. These are cases of Friedland's Conjecture 8.2. The result of version 1 for every complex cubic in at most seven essential variables is kept. Preprint, not peer reviewed.

**Changes in version 2.** Version 1 (doi:10.5281/zenodo.24864382, 5 December 2026) proved the first statement only over $\mathbb{C}$ and only when certain commutator two-forms have no common linear factor, and the second only for $n\le 11$. Version 2 removes the no-common-factor condition, adds the real case, extends the bound to $n\le 13$, omits the common-factor branch of version 1 (now a special case), adds a figure of the construction, a comparison table, a proof map, a new verification program and a stress program, and cites later work. The section on vanishing Hessians and the version 1 programs are unchanged apart from a guard against running without assertions.

**Background.** Friedland (arXiv:1505.00860v4, Conjecture 8.2) asked for equality of the two border ranks when the border rank is at most one more than the number of essential variables and smaller than the rank. Seigal (arXiv:1801.05377v1) proved equality for complex cubics in at most four variables; Mańdziuk and Ventura (arXiv:2411.05721v2) for large classes of concise tensors of minimal border rank; Koide (doi:10.5281/zenodo.24102154, Corollary 1.3) for concise complex cubics of minimal border rank in at most seven variables; Li (arXiv:2610.24982v1, Theorem 2.7(ii)) for complex cubics in at most five variables at every rank. As Mańdziuk and Ventura note (Section 1 and Remark 5.6), equality at minimal border rank is known for every concise cubic with a nonsingular polar, in any number of variables (Landsberg, Geometry and Complexity Theory, Cambridge University Press 2017, Proposition 5.6.1.6); version 2 adds a short proof of this case over the reals and complex numbers. Later preprints of the author treat complex cubics in at most six variables and of ordinary border rank at most eight (doi:10.5281/zenodo.25591833) and propose a 90-variable counterexample whose normalized polars commute (doi:10.5281/zenodo.25287230). A search on 24 December 2026 (arXiv, OpenAlex citers and later works, TheoremSearch, zbMATH Open, Zenodo, the Hexagon catalogue, GitHub repositories and code) found no earlier proof of the new statements. No priority is claimed.

**Method.** Take any sequence of sums of $n+1$ products converging to the cubic and normalize the first factors at a suitable point. In a basis adapted to the normalized slices, the commuting diagonal matrices have a convergent $n\times n$ block and bordered blocks that may be unbounded, with only the commutator identity under control. Contracting the cube of one such matrix with two slightly corrected vectors gives $n+1$ weighted cubes that converge to the cubic. The commuting case uses the trace cubic of a Frobenius algebra and the smoothability theorem of Casnati, Jelisiejew and Notari, as stated by Gałązka, Keneshlou and Šivic (arXiv:2512.09428v1, Theorem 1.10).

**Verification.** Run `bash verify/run_all.sh` from the unpacked archive; it takes about one second and uses only the Python standard library and exact rational arithmetic. The programs run the construction of the proof on explicit cubics, including a five-term family converging to a cubic outside the hypothesis of version 1, check every finite-stage identity exactly, and run nine mutation tests. They do not check the general proofs.

**Scope and limits.** Only ordinary border rank $n+1$ is treated. Over $\mathbb{C}$ the open cases at this rank are commuting normalized polars with $n\ge 14$ and an identically vanishing Hessian with $n\ge 8$; over $\mathbb{R}$, commuting polars and vanishing Hessians are not treated. The minimal-border-rank input for $n\le 7$ is Koide's unrefereed preprint, and the smoothability theorem is used as stated by Gałązka, Keneshlou and Šivic. The proofs were checked only by independent AI reviews. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [cubic-border-rank-n-plus-one.pdf](cubic-border-rank-n-plus-one.pdf) | 191,240 | `75bf25e6f59f99900c493130363f496d` |
| [cubic-border-rank-n-plus-one.zip](cubic-border-rank-n-plus-one.zip) | 234,419 | `673c3553d712fa252316bf1f7b290881` |

## How to cite

```bibtex
@misc{pullagurla_cubic_comon_low_rank_border_rank,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Ordinary and symmetric border rank agree for cubics in n variables of border rank n+1 with a noncommuting nonsingular polar},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25594953},
  url          = {https://doi.org/10.5281/zenodo.25594953}
}
```
