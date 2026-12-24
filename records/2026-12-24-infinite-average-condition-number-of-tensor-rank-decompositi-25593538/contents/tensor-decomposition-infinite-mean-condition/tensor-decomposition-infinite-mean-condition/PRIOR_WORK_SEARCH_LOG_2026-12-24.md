# Literature search log for version 2

Date: 24 December 2026. Object searched: the average (expected) condition number of the tensor rank decomposition for random tensors; Gaussian identifiable tensors; the conjecture of Beltrán, Breiding and Vannieuwenhoven that this average is infinite in every generically identifiable format; the dimension of the join of the tangential variety of a Segre variety with copies of the Segre variety, in particular for many factors and for three factors of large balanced size. The search of 23 December 2026 for version 1 is in PRIOR_WORK_SEARCH_LOG_2026-12-23.md.

## Queries

1. average condition number tensor rank decomposition
2. expected condition number canonical polyadic decomposition infinite
3. join of tangential variety and secant variety of Segre variety
4. tangential variety Segre join expected dimension
5. boundary of secant variety Segre tangential join nondefective
6. Gaussian identifiable tensor condition number
7. TR-05 infinite mean condition number identifiable tensor format

Key papers whose citing works and later works of the first author were requested: arXiv:1903.05527 (Beltrán, Breiding, Vannieuwenhoven), arXiv:1708.01029 (Ballico), arXiv:1801.01673 (Breiding, Vannieuwenhoven).

## Channels

| Channel | Outcome |
|---|---|
| arXiv API, queries 1–7 | query 3 timed out in the first run and returned no hit when rerun; the others answered. Hand queries of the arXiv API on the abstract words "tangential variety", "Segre", "join", "secant" and "condition number", "tensor rank decomposition" returned arXiv:2106.00450, arXiv:1708.01029, arXiv:1903.05527, arXiv:1807.04159, arXiv:1801.01673, arXiv:1604.00052, arXiv:1805.11964, arXiv:1210.7976 and older work on tangential varieties; none gives the dimension of the join of one tangential variety with copies of a Segre variety beyond arXiv:1708.01029, Theorem 1.3 |
| OpenAlex with Crossref and Semantic Scholar fallback | query 5 was rate limited (HTTP 429) in the first run and answered in the rerun; the others answered. Relevant hits: the two average-condition-number papers (doi:10.1007/s10208-022-09551-1, doi:10.1093/imanum/drz026), Vannieuwenhoven, Condition numbers for the tensor rank decomposition (doi:10.1016/j.laa.2017.08.014), Dewaele, Breiding, Vannieuwenhoven (doi:10.1007/s11075-023-01526-9), Oeding on equations of the tangential variety of the Segre variety (doi:10.1016/j.jpaa.2010.09.009), Ballico on the join of a tangential variety and copies of a variety in the plane (doi:10.56947/gjom.v6i1.121), Catalisano and Oneto on secant varieties of tangential varieties of Segre–Veronese surfaces (doi:10.1007/s13163-019-00305-2). None treats the join used here for Segre varieties with all degrees one, or the average condition number in new formats |
| Works citing the three key papers; later works of their first authors | answered; works by Beltrán, Breiding, Vannieuwenhoven and coauthors on condition numbers of join decompositions, Riemannian methods and Tucker compression, and Ballico's later work on secant and tangential varieties (including arXiv:2106.00450, Journal of Pure and Applied Algebra 226 (2022) 107132, read: it treats joins of copies of a variety with copies of its tangential variety mainly for Veronese and higher-degree Segre–Veronese embeddings) |
| TheoremSearch, queries 1–7 | queries 6 and 7 timed out in the first run and answered in the rerun. Statements found are from arXiv:1903.05527v2, arXiv:1801.01673v3, arXiv:1604.00052v1, arXiv:1809.01588v2 and work on identifiability; no statement on the new formats |
| zbMATH Open | answered; journal versions of arXiv:1903.05527, arXiv:1801.01673, arXiv:1708.01029 and arXiv:2106.00450 |
| Zenodo, queries 1–7, and hand queries sorted by relevance and by date | query 3 timed out in the rerun and answered in the first run. No record on the average condition number of tensor decompositions other than version 1 of this record |
| GitHub repositories, forks and Lean repositories | answered; no repository with a statement about the average condition number of tensor decompositions |
| Open problem collection, problem TR-05 (github.com/ajt60gaibb/OpenProblemsInNLA) | read; status "Partially resolved", last checked 2026-09-10; no open or closed pull request or issue on TR-05 |
| Hexagon catalogue (hexagonmath.org), searches "condition number tensor", "tensor", "tangential variety", "identifiable" | no work on the average condition number or on joins of tangential varieties |
| Web search (three queries) | the papers above; nothing from 2024–2026 on this question |

## Verdict

The average condition number is proved infinite at rank two and, at higher ranks, under an additional identifiability hypothesis on a smaller format (arXiv:1903.05527v2, Theorems 1.5 and 1.6), and in the families of version 1 of this record. Ballico's Theorem 1.3 (arXiv:1708.01029v1) gives the dimension statement for some formats with at least four factors at ranks below the square root of the number of entries. No earlier statement was found of Theorems 20 and 21 or of Propositions 17 and 18. Channel failures are listed above; each failed query was rerun or searched by hand. A search that finds nothing does not show that a result is new; this is not a claim of priority.
