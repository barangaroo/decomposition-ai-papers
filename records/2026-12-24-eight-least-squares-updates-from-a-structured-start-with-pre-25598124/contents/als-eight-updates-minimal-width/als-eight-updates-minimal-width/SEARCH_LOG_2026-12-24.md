# Search for earlier work, 24 December 2026

Question: is it already stated or proved elsewhere that whole-mode alternating least squares (ALS), with ties broken only from the current affine set of least-squares minimizers, a step index and an input-independent random tape, fits a tensor with Gaussian-perturbed rank-r factors exactly at width 2r−1 (the least width for exact output by field operations) in a bounded number of updates (eight for r = 8, 11, 13, 14 and r ≥ 16; at most ten for r ≥ 6)?

## Automated channels

Queries: "alternating least squares exact tensor decomposition 2r-1 terms"; "alternating least squares minimal width exact fit smoothed tensor"; "whole-mode least squares updates tie-breaking affine set of minimizers tensor"; "TR-09 subquadratic overparameterization alternating least squares"; "CP-ALS exact recovery linear overparameterization constant number of updates"; "alternating least squares polynomial interpolation Krylov chains tensor decomposition". Source records for citation and later-work searches: doi:10.5281/zenodo.25313256 and doi:10.5281/zenodo.23585315.

Channels: arXiv API, OpenAlex (with Semantic Scholar and Crossref fallbacks), a theorem-statement search engine (TheoremSearch), zbMATH Open, Zenodo (records API and DataCite), GitHub (repositories, forks, code and Markdown files), an offline index of 230 pinned public proof repositories. 446 hits, no channel errors. Relevant hits: the author's earlier record doi:10.5281/zenodo.25313256 (four updates at width 8r−1; three updates at width 2r−1 with a residual-dependent tie) and Tan and Wang, doi:10.5281/zenodo.23585315, whose Theorem 2.1 shows that below width r^(d−1) (r² for three-way tensors), and so in particular at width 2r−1, almost every joint choice of target and start admits no finite sequence of whole-mode updates that fits exactly; the procedure here is consistent with it only because its start is rank-deficient (an exceptional start), and this is now discussed in the paper. Other hits concern ALS convergence, completion or unrelated least-squares methods.

## Hand searches

- The open-problem catalogue entry TR-09 (github.com/ajt60gaibb/OpenProblemsInNLA), read at its revision of 21 December 2026, with its commit history and all pull requests mentioning TR-09 (open and closed). It records E. Esa's resolution (preprint dated 21 December 2026: width 11r, 66r−4 column-block minimizations, unique minimizers), the record doi:10.5281/zenodo.25313256, S. Holden's report (algebraic recovery with 2r−1 terms, Theorem 7.1) and a November note for nearly orthogonal frames. None gives whole-mode ALS at width 2r−1 without residual information.
- E. Esa's preprint (LaTeX source): Section 1 discusses the earlier constructions; no width-2r−1 ALS method.
- Hexagon catalogue (hexagonmath.org), single-word searches with 50 results per page: "alternating", "PARAFAC", "CANDECOMP", "least-squares", "overparameterization", "overparametrization", "tensor-decomposition", "tensor", "smoothed". No record on ALS for tensor decomposition.
- GitHub code search: "alternating least squares 2r-1", "eight updates alternating least squares", "ALS exact fit width 2r-1", "affine set of minimizers tie", "tensor decomposition interpolation chain seeds"; repository search "alternating least squares tensor exact". No results.
- Zenodo phrase search ("alternating least squares", newest first): no record after 17 December 2026 on this question; records 25391194 (whitening and rank-one ALS) and 25108136 (instability of parallel ALS) concern other questions.
- Web search (alternating least squares, exact fit, 2r−1, overparameterization, 2026): the NeurIPS 2025 guarantee of Arvanitakis, Srinivas and Vijayaraghavan (width O(r²)), VALG (arXiv:2608.13060, extra assumptions) and older convergence papers.

## Verdict

No earlier statement of Theorems 1 and 2 was found. The width lower bound 2r−1 is from doi:10.5281/zenodo.25313256 (Theorem 3), and the interpolation geometry is that of Holden's Theorem 7.1. The search cannot rule out unindexed work; this is not a claim of priority.
