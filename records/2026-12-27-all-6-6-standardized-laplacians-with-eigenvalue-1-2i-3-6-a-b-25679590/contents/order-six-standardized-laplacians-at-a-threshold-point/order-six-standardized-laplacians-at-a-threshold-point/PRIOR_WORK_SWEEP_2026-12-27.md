# Literature search, 27 December 2026

Question: is there an earlier proof that the point (1+2i/√3)/6 lies on the boundary of the eigenvalue region of
standardized Laplacians of order six, or that the two-parameter family of Chebotarev and Manjunath (arXiv:2612.39068v1,
Section 11) contains every realization of this point up to relabeling?

**Channels.** arXiv, OpenAlex (works citing arXiv:2612.39068 and arXiv:2611.02249, and later works of their first author),
Semantic Scholar and Crossref fallbacks, zbMATH Open, Zenodo, DataCite (including ResearchGate and figshare DOIs),
TheoremSearch (theorem statements), Hexagon, the Palomar registry, GitHub (repositories, forks, code, issues and pull
requests, and four public trackers of AI-assisted results) and a collection of 230 public Lean and proof repositories.
One automated sweep with six queries returned 606 hits; no channel reported an error. By hand: GitHub code search for the
arXiv number, arXiv author listings of P. Chebotarev and H. Manjunath, and the arXiv abstract page of 2612.39068
(only version 1 exists).

**Queries.** "standardized Laplacians order six"; "eigenvalue region of standardized Laplacians boundary";
"Laplacian matrix bounded off-diagonal entries eigenvalue region"; "digraph Laplacian spectra polygon conjecture";
"realizations of a boundary eigenvalue of weighted directed six-cycle Laplacian"; "inverse eigenvalue problem stochastic
matrices bounded entries Karpelevich".

**Read.** P. Chebotarev and H. Manjunath, arXiv:2612.39068v1: pages 1, 2, 18, 26 and 27 and the reference list. P. Chebotarev,
arXiv:2611.02249v1: Theorem 7 (p. 4) and Section 7 (pp. 7-9). The Zenodo
and DataCite abstracts of R. Li and J. Ji (doi:10.5281/zenodo.24073838) and of the computational supplement
doi:10.5281/zenodo.25429619. Titles of the two GitHub issues found (the-omega-institute/trureturing #26086 and #27022).

**Findings.**

- Chebotarev and Manjunath, Section 11 (pp. 26-27): a two-parameter family of order-six standardized Laplacians with the
  eigenvalue (1+2i/√3)/6, a verification that every member has it, and three questions: whether the point lies on the
  boundary, whether the family exhausts its realizations up to relabeling, and whether continuation can start from a family.
  They credit a four-chord member of the family to an unpublished manuscript of the second author.
- Chebotarev, arXiv:2611.02249v1, Section 7: numerically, the boundary of the order-six region over the edge from λ1 to
  λ2 returns to the edge at a corner at 0.3333 ± 10⁻⁴ through a four-chord family; the local threshold of Theorem 7 is
  1/3 for n = 6. A numerical prediction, not a proof of either statement.
- No work citing arXiv:2612.39068 was found (OpenAlex, 27 December 2026).
- Li and Ji (November 2026): by its abstract, a second-order inequality for circulant standardized Laplacians, strict
  above a chord-weight threshold, with a local bound under perturbations. It does not state the boundary or exhaustion
  results asked for in Section 11 (read: abstract only).
- The computational supplement concerns order five. The two GitHub issues concern a global exterior arc and coefficient
  signs, other questions. The remaining hits concern other objects.

We found no earlier proof of either statement. This is not a claim of priority.
