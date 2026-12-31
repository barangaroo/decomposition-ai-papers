# Search for earlier work, 29–30 December 2026

Question searched: is the domination polynomial of every finite tree, or forest, unimodal (the tree case of the question of Alikhani and Peng, as stated by Schaller, arXiv:2612.35698v1)? Is there an earlier proof for trees of every order?

## Queries

- Automated search on 29 December 2026 with "unimodality of domination polynomials of all trees", "domination polynomials forests gap unimodality", "Alikhani Peng tree domination binomial mixture": arXiv, OpenAlex and works citing arXiv:2612.35698 and arXiv:2610.07943 (answered through fallback indexes, among them Semantic Scholar and Crossref), TheoremSearch, zbMATH Open, Zenodo, DataCite (including Figshare), GitHub repositories, issues and pull requests, and public trackers of results on open problems. 319 rows, no failed channel.
- Manual searches on 29 December 2026 of GitHub code, issues and records, and of the web, with "tree" and "forest" and the wording "dominating sets of each size".
- Repeated on 30 December 2026 before release: Zenodo API, newest first, `"domination polynomial"`, `"domination polynomials"`, `"dominating sets" unimodal`, `Schaller domination`; arXiv API `abs:"domination polynomial"`; GitHub repository and issue searches "domination polynomial trees unimodal", "domination polynomial unimodal forests", "Alikhani-Peng trees", "domination unimodality trees"; one web search. Newest relevant Zenodo record: 27 December 2026 (Kim).

## Relevant works and verdicts

- Alikhani and Peng, arXiv:0905.2251v1: define the domination polynomial; the unimodality question for all graphs is attributed to them.
- Counterexamples for graphs with cycles: Zenodo doi:10.5281/zenodo.24511988 (anonymous, 24 November 2026) and the report prepared for S. Heilman, hexagon:2612.00651v1, Sections 3–4. Bipartite graphs with cycles; outside the forest case.
- Beaton and Schoonhoven, arXiv:2411.02288v1: trees need not be log-concave; unimodal for gap less than three.
- Schaller, arXiv:2612.35698v1: gap at most eight, order bound, enumeration through order 28; asks the question for all trees.
- Kim, doi:10.5281/zenodo.25678139: gap nine and the bound n ≤ min(g² − g/2, 63g²/64) on a counterexample. Cites Hong for forests with gap at most four (GitHub ARTHONG1/domination-polynomial-verification; title read only).
- Imanov, doi:10.5281/zenodo.24569605: all trees with at most 39 vertices reported unimodal.
- Report for Heilman, hexagon:2612.00651v1, Section 5, with code in GitHub sheilman77/dominating_sets_CLT_and_counterexamples: trees above a computable order, far beyond enumeration.
- Nikula-Gill, GitHub KalleNikula-Gill/math-results, alikhani-peng-few-leaf-trees: an eventual result for large trees in public working notes.
- Li, Vallier and Zhang, arXiv:2610.07943v1: unimodality of independence polynomials of forests by binomial mixtures; the method adapted here. Not about dominating sets.
- Other checked leads, none with the conclusion: a counterexample search (andyst-dev/conjecture-hunting), a negative screen (senamakel/conjectures-lean), a proof index entry (Matthew-Eucaristo/math-problems), a minimum-degree threshold (xyzzyy/domination-unimodality-threshold), balanced domination (FlareZ123/sniper), a Lean formalization of Kim's result (karma012382/tree-domination-unimodality-lean4-v1), and Zenodo doi:10.5281/zenodo.25646376 (domination-type polynomials of paths, cycles and other graphs, not trees).

No proof for all trees, or all forests, was found. Absence of a match is provisional: indexes lag, and work in progress elsewhere may not be public.
