# Ordinary and symmetric border rank of complex cubics one above the flattening bound

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-05 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24864382.svg)](https://doi.org/10.5281/zenodo.24864382)

- **Read:** [cubic-border-rank-n-plus-one.pdf](cubic-border-rank-n-plus-one.pdf) · [web page](https://decomposition.ai/papers/cubic-comon-low-rank-border-rank/) · [Zenodo record](https://zenodo.org/records/24864382)
- **Cite:** [doi:10.5281/zenodo.24864382](https://doi.org/10.5281/zenodo.24864382) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Algebra & Geometry
- **Keywords:** border rank, symmetric border rank, Waring rank, Comon's conjecture, cubic forms, secant varieties, Frobenius algebras, smoothable algebras

## Abstract

Let $F$ be a concise complex cubic form in $n$ variables, so that its ordinary tensor border rank is at least $n$. Suppose its ordinary border rank is exactly $n+1$. We prove that its symmetric (Waring) border rank is also $n+1$ in three cases: (i) $F$ has a nonsingular polar $T(e,\cdot,\cdot)$ and the commutator two-forms built from that polar have no common linear factor, in any number of variables; (ii) $F$ has a nonsingular polar and $n\le 11$; (iii) $n\le 7$. Combined with Koide's theorem for ordinary border rank $n$ in at most seven variables, (iii) gives equality of ordinary and symmetric border rank for every concise complex cubic in at most seven variables whose ordinary border rank is at most $n+1$, which covers the complex cubic instances of Friedland's Conjecture 8.2 in at most seven essential variables. Preprint, not peer reviewed.

**Background.** Friedland stated the conjecture (arXiv:1505.00860v4, Conjecture 8.2) and proved it at border rank two. For minimal border rank $n$, Mańdziuk and Ventura proved equality for sharp tensors (arXiv:2411.05721v2, Theorem 5.13), together with equality at minimal border rank in at most five variables and whenever the symmetric border rank is at most six (Proposition 5.14 and Corollary 5.15 there), and Koide deduced equality for every concise cubic of minimal border rank in at most seven variables (doi:10.5281/zenodo.24102154, version of 10 November 2026, Corollary 1.3, a preprint); we use that result and do not reprove it. Seigal proved border-rank equality for cubics in at most four variables (arXiv:1801.05377v1, Theorem 1.5), and Li proved it for all complex cubics in at most five variables (arXiv:2610.24982v1, Theorem 2.7(ii), a preprint). The new statements here are (i) in all dimensions, (ii) for $6\le n\le 11$, and (iii) for $n=6,7$. We found no earlier proof of these (web, Zenodo, and Semantic Scholar citation lists of the key papers, searched 5 December 2026; the arXiv and OpenAlex APIs refused queries that day, so those searches are incomplete); this is not a claim of priority.

**Method.** The approach follows Li's five-variable argument (arXiv:2610.24982v1, Section 9.2): use the multiplication operators of a nonsingular polar, and either extend them by one dimension to a Frobenius algebra or find a hyperplane on which they commute. Li controls the commutators in four dimensions with Chow's theorem; we instead analyse an approximating $(n+1)$-term decomposition in Strassen's normal form. When its leading column map has rank at least two, the decomposition itself yields commuting bordered operators whose trace cubic specializes to $F$ from sums of $n+1$ cubes, with no dimension bound. Otherwise the commutator two-forms share a linear factor, the operators commute on a hyperplane, and smoothability of Gorenstein algebras of length at most 13 and of local algebras of length at most 10 with socle dimension two (as stated by Gałązka, Keneshlou and Šivic, arXiv:2512.09428v1) gives the bound for $n\le 11$. Cubics with vanishing Hessian in six and seven variables are handled with the Gondim–Russo normal forms (arXiv:1312.1618v3), which apply because a concise cubic with vanishing Hessian in at least four variables is irreducible (Koide's Lemma 2.2, reproved in the paper), and a five-term Perazzo degeneration in the style of Huang, Michałek and Ventura.

**Verification.** The proofs are written out in the paper. Two Python scripts using only exact rational arithmetic check the explicit degenerations of the vanishing-Hessian case, the two Terracini ranks used, and the constructions on two explicit cubics: `python3 verify_singular_hessian.py` and `python3 verify_border_examples.py`, each under one second on an Apple M-series laptop. Every printed line follows an assertion; mutation runs that change one coefficient fail as expected. The scripts illustrate and check identities; they do not check the general proofs.

**Scope and limits.** Only border rank $n+1$ is treated. Not covered: eight variables with vanishing Hessian, and twelve or more variables with a nonsingular polar when the commutator forms share a factor. The corollary for at most seven variables depends on Koide's and Li's preprints, whose proofs we did not recheck; the smoothability theorems are used as stated in arXiv:2512.09428v1, and the Gondim–Russo classification is used without re-derivation. The real case and higher orders are not addressed. The proofs were reviewed only by independent AI referees, not by specialists.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [cubic-border-rank-n-plus-one.zip](cubic-border-rank-n-plus-one.zip) | 188,354 | `c56d30fda393e2370a014b18fe1c4529` |
| [cubic-border-rank-n-plus-one.pdf](cubic-border-rank-n-plus-one.pdf) | 164,519 | `b33e9aefb8abd5f72034ed14f03bdf9e` |

## How to cite

```bibtex
@misc{pullagurla_cubic_comon_low_rank_border_rank,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Ordinary and symmetric border rank of complex cubics one above the flattening bound},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24864382},
  url          = {https://doi.org/10.5281/zenodo.24864382}
}
```
