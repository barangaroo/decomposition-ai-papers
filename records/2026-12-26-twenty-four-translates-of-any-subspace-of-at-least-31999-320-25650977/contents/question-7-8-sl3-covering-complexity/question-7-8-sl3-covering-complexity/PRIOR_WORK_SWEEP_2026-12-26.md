# Prior-work search, 26 December 2026

Question: has Question 7.8 of Jezernik and Špenko (arXiv:2609.03882v1, p. 29) been answered before, or has a bound on the additive diameters of large Borel-stable subspaces of all irreducible $\mathrm{SL}_3(\mathbb C)$ modules $V(a,b)$, or on their covering complexity, been published or claimed?

## 1. Searches

Date: 26 December 2026.

- Queries in words: "additive diameters covering complexity irreducible representations"; "Borel stable subspace SL3 additive diameter"; "Jezernik Špenko Question 7.8"; "translates of tensor subspaces covering complexity". A second pass on arXiv searched the phrases "additive diameter", "additive diameters" and "covering complexity", and the author names Jezernik and Špenko.
- Works whose citing papers were listed: arXiv:2609.03882 and arXiv:2504.07573; later works of their first author were listed as well.
- Services: arXiv; OpenAlex (with Crossref as fallback when rate-limited); TheoremSearch (theorem statements); zbMATH Open; Zenodo; DataCite (including Figshare); the Palomar registry; Hexagon; GitHub repositories, forks, code, issues and pull requests, including trackers of AI-produced mathematics; and local copies of the public formal-mathematics repositories of OpenAI, Google DeepMind, Anthropic and others, searched as text.
- Outcome: 418 results over 53 query and service combinations, no service error left unresolved. No result answers Question 7.8 or bounds the covering complexity of the mixed modules $V(a,b)$.

## 2. Reading of the relevant works

| Work | Relation to this paper |
|---|---|
| U. Jezernik and Š. Špenko, arXiv:2609.03882v1 (3 September 2026); Definition 3.6, Proposition 7.1, Lemma 7.2, Theorem 7.6, §7.4 with Questions 7.8 and 7.9, read at source | States the question. Theorem 7.6: $C(\mathrm{Sym}^k\mathbb C^3)<16$ (and $V(0,k)$ by the outer automorphism). §7.4: the method would extend if large Borel-stable subspaces of $V(a,b)$ had bounded diameter, which the authors could not show. |
| U. Jezernik and Š. Špenko, arXiv:2504.07573v2 (abstract read) | Introduces the group-additive diameter; $\mathrm{SL}_2(\mathbb C)$ and the conjugation representation of $\mathrm{SL}_n(\mathbb C)$. Does not treat $V(a,b)$. |
| E. Ingrosso, arXiv:2609.06023v1 (abstract read) | Corrects Proposition 5.3 of the first version of arXiv:2504.07573 (conjugation on $\mathfrak{sl}_n$) and proves $\operatorname{diam}^G_+\le\operatorname{diam}^{\mathfrak g}_+$. The only work citing arXiv:2609.03882 that OpenAlex indexed on the search date. A Lean formalization of this note is in Google DeepMind's `formal-papers-2026` repository; it concerns the same two results. |
| M. Giesbrecht and D. S. Roche, arXiv:0810.5685v6, Computational Complexity 19 (2010); Fact 2.2 read on p. 5 | Quotes a theorem of Lakshman and Saunders on the uniqueness of sparsest shifts, with counts of nonzero nonconstant terms. Inequality (3) of the paper counts all terms at the two centres $0$ and $1$ and is proved there directly. |
| A public GitHub repository (ArtificialZeng/AI-Has-Taste) with an exact certificate for one case, $(n,k)=(4,3)$, of Question 8.5 of arXiv:2609.03882v1 | Monomial diameters in the Lie algebra $\mathfrak{sl}_4$: a different question of the same paper. Nothing on Question 7.8. |
| Later arXiv papers of U. Jezernik (October–December 2026: diameters of $\mathrm{SL}_n(\mathbb F_q)$, representation and abelianization growth, dimension expanders; titles read) | None concerns additive diameters of $V(a,b)$. |

## 3. Pinned statements used as credits

- Google DeepMind, `formal-papers` at commit `a83cc06f548cf3e81555fba2de928e8d66fbe8e5`, `PaperLib/Analysis/TotalPositivity/PascalMatrix.lean`, lines 758–777: `Matrix.det_submatrix_lowerPascal_ne_zero` (admissible minors of the lower-triangular Pascal matrix are nonzero in characteristic zero, for strictly increasing row and column lists with each column index at most its row index). Read on 26 December 2026.
- OpenAI, `math` at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`, `lean/OAI/Analysis/MutuallyUnbiased/Bases/SmallMatrices.lean`, lines 14–26: the matrices `H3` and `G3 = diag(1, ω, ω)·H3` and their normalizations. Read on 26 December 2026.

Outcome: no earlier answer to Question 7.8 was found, and nothing found contradicts Theorem 1. Text searches miss differently worded results and index coverage is incomplete; this is not a claim of priority.
