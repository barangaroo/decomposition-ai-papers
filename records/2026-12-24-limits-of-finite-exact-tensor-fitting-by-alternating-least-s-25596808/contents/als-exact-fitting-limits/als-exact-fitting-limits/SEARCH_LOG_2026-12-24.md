# Search for earlier work, 24 December 2026

Question: are any of the following already stated or proved elsewhere? (1) For alternating least squares (ALS) with whole-mode updates on an order-d tensor of rank r, from every fixed starting tuple of full column rank (mode sizes at least k + r), exact termination is impossible for every finite word when k < r^(d−1), and occurs at the first visit of all modes when k ≥ r^(d−1). (2) Exact fitting at width 2r−1 is impossible in three whole-mode updates when the first minimizer is chosen from its own least-squares objective only. (3)–(4) Exact fitting at width 2r−1 is impossible in four whole-mode updates under the information restrictions of Theorems 3 and 4.

## Automated channels

Queries: "alternating least squares exact fit lower bound number of updates"; "alternating least squares finite termination fixed initialization threshold"; "CP decomposition alternating least squares overparameterization subquadratic width"; "exact tensor decomposition 2r-1 terms interpolation alternating least squares"; "random initialization ALS overparameterized tensor decomposition open problem". Source papers for citation and later-work searches: doi:10.5281/zenodo.23585315 (Tan and Wang) and arXiv:2608.13060 (VALG).

Channels: arXiv API, OpenAlex (with Semantic Scholar and Crossref fallbacks), a theorem-statement search engine (TheoremSearch), zbMATH Open, Zenodo (records API and DataCite), GitHub (repositories, forks, code and Markdown files), an offline index of 230 pinned public proof repositories. 298 hits in total.

Failed channels, stated plainly: OpenAlex returned HTTP 429 (rate limit) for the query "exact tensor decomposition 2r-1 terms interpolation alternating least squares" and for the list of works citing arXiv:2608.13060; both fallbacks were also rate limited. The citation lookup for the Zenodo DOI of Tan and Wang returned only unrelated Zenodo-platform records (no indexed citers). These gaps were covered by the hand searches below.

## Hand searches

- The open-problem catalogue entry TR-09 (github.com/ajt60gaibb/OpenProblemsInNLA, tensor-computations/TR-09), read at its revision of 21 December 2026, its commit history and all its pull requests mentioning TR-09 (open and closed). The entry records the construction of E. Esa (preprint dated 21 December 2026; width 11r, 66r−4 column-block least-squares minimizations), the four- and three-update constructions of doi:10.5281/zenodo.25313256, S. Holden's report of 13 September 2026, and a November note for nearly orthogonal frames. None states a lower bound of the kind proved here.
- E. Esa's preprint (LaTeX source in the same repository): Section 1 discusses Tan and Wang and states that a statement for almost every start gives no conclusion at its singular starts, and that the preprint asserts no obstruction for whole-factor methods. No lower bound.
- Tan and Wang, doi:10.5281/zenodo.23585315, version 1.0 (read in full): Theorem 2.1 gives the threshold r^(d−1) for almost every joint target and initialization, one sweep at and above it, and every fixed target at k = r^(d−1); Corollary 7.6 states that the lower bound for every fixed target is not known to the authors. No statement for every fixed full-rank start; nothing on width 2r−1 or on information-restricted tie choices. Verdict: Theorem 1 here is a different quantifier order; credited.
- Arvanitakis, Srinivas and Vijayaraghavan, COLT 2026 open problem (read in full): Open Problems 1–3; no finite-termination lower bounds.
- VALG, arXiv:2608.13060v2: Theorems 4.2–4.3 are lower bounds for constrained variants (a factor confined to a fixed span; a half-relaxed parallel ALS), not for unconstrained whole-mode updates. Not overlapping.
- Zenodo records 25391194 (iterative whitening and rank-one ALS, 18 December 2026) and 25108136 (instability of parallel ALS, 12 December 2026): different questions; no exact-termination lower bound.
- Zenodo search by phrase ("alternating least squares", newest first; "ALS tensor exact fit"; "TR-09 tensor"): no further relevant record.
- GitHub code search: "alternating least squares finite termination", "exact fit whole-mode updates", "TR-09 lower bound ALS", "ALS exact termination fixed initialization", "three updates width 2r-1": no results.
- Web search (alternating least squares, exact fit, 2r−1, finite termination, 2026): only the NeurIPS 2025 guarantee, VALG and older convergence papers.

## Verdict

No earlier statement of Theorems 1–4 was found. Theorem 1 is the fixed-start counterpart of the threshold of Tan and Wang, who are credited for the threshold, the Fourier-witness idea and the jointly generic statements. The search cannot rule out unindexed work; this is not a claim of priority.
