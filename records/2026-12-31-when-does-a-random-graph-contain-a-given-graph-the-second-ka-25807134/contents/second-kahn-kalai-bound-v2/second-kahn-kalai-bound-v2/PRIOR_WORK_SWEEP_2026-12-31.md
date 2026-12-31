# Search for earlier work, 30–31 December 2026

Question: an explicit universal coefficient $C$ in $p_c(n,H)\le C\,p_E(n,H)(1+\log_2 h)$ (the second Kahn–Kalai conjecture, ordinary copies, both cutoffs $1/2$), smaller than the coefficients in OpenAI's manuscript of 24 September 2026 and later drafts.

## Queries

"second Kahn-Kalai constant"; "second Kahn Kalai conjecture"; "graph expectation threshold improved constant"; "probability tree covering graph threshold"; "Kahn-Kalai"; "Kahn Kalai"; "expectation threshold"; the arXiv identifiers 2609.20546 and 2209.03326 (works citing them).

## Sources searched

- 30 December 2026 (537 hits, duplicates included, no channel errors): arXiv; OpenAlex with Semantic Scholar and Crossref fallbacks (works citing arXiv:2609.20546 and arXiv:2209.03326); TheoremSearch; zbMATH Open; Zenodo; DataCite (including figshare and ResearchGate DOIs); Palomar registry; Hexagon; GitHub repositories, code, issues and pull requests; trackers of AI-assisted results. Separately, by an independent reader: arXiv, later work of Kahn, OpenCitations, Semantic Scholar, the web, Zenodo and GitHub.
- 31 December 2026: Zenodo records API sorted by newest; arXiv API sorted by submission date ("Kahn Kalai"); GitHub repository and code search ("Kahn-Kalai", "second Kahn-Kalai").

## Findings

- OpenAI, *The second Kahn–Kalai conjecture* (openai/math at commit 0364b3e0), Theorem 1.1: coefficient $2048e^{50}$ for $p_E(1+\log_2 h)$ and $6144e^{50}$ for $p_E\log_2 n$. Cited as [4].
- acprk/openai-math-remarks, R13 (commit 5d85bdd9, dated 9 October 2026): reports $99\,379$ and $197\,985$ by redoing the parameters of [4]. Cited as [5]; the strongest comparable coefficient found.
- T. Tran, arXiv:2609.20546v2, and E. Mossel, J. Niles-Weed, N. Sun, I. Zadik, arXiv:2209.03326v1: methods used and cited. Q. Dubroff, J. Kahn and J. Park, arXiv:2508.14269 (abstract: $p_c(H)=O(p_E(H)\log^3 n)$ with an unspecified constant) and arXiv:2510.02005 (simple cases of a stronger random graph statement for cliques, cycles and trees): weaker logarithmic power or special classes, no explicit coefficient for the stated bound.
- Zenodo: T. Correia, doi:10.5281/zenodo.25154252, and L. V. H. Le, doi:10.5281/zenodo.25602171, bound thresholds by fractional or integral cover weights, a different threshold from $p_E$. No Zenodo record states a smaller coefficient for $p_E$.
- GitHub: facebookresearch/atlas-lean pull request 13836 records the statements of [4] with their original constants; expositions (for example qpwo/ezmath2) restate the constant of [4]; staccDOTsol/park-pham-k12 concerns the first (Park–Pham) theorem. No smaller coefficient for the second conjecture was found.
- Rate limits: OpenAlex citation lists (HTTP 429) on 30 December were replaced by single-record queries, OpenCitations and Semantic Scholar; the unauthenticated Zenodo API (HTTP 429) on 31 December was replaced by authenticated queries.

- For version 2 (31 December 2026): arXiv, Zenodo and GitHub were searched again for any coefficient below 57.6, the leading coefficient in version 1. None was found. Some repeat Zenodo queries were rate limited, and no new citation or general web search was made.

We found no earlier bound for the second Kahn–Kalai conjecture with a coefficient as small as 60 (version 1) or 51.4 (version 2). This records our search; it is not a claim of priority. Private communications, unindexed attachments and paywalled databases were not searched.
