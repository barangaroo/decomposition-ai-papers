# Search for earlier work, version 2 (24 December 2026)

Question searched: for the all-pairs network problem (conductance $w_e\ge0$ on every pair of $n$ nodes, budget $\sum_e w_e^{\alpha}=1$, objective the sum of all pairwise effective resistances), is it known that the equal star is the unique minimizer for every $n\ge7$ and $\alpha\le\alpha_6=\log(6/5)/\log(10/7)$, and for $n=6$ and $\alpha<\alpha_6$, with the six-node ring tying at $\alpha_6$; and that for $n=4,5,6$ and $\alpha\le45/88$ there is exactly one ring-to-star transition? The ring-versus-star crossing values themselves follow from two closed-form values and are credited to the code of Tovar et al.; the question is whether the matching lower bound over all networks is known.

Version 1 of this preprint was preceded by a search on 15 December 2026, which found no proof of star optimality over all networks for any $\alpha<1$ (summary at the end).

## Queries (24 December 2026)

1. star minimizes total effective resistance concave cost
2. Kirchhoff index minimization conductance budget power cost
3. resistance-optimal networks cost convexity
4. optimal network design sum of effective resistances star ring crossover
5. minimum Kirchhoff index weighted graph sum of powers of edge weights

Source papers whose citing works and later works of the first author were listed: arXiv:2610.03627 (Tovar et al.), doi:10.1137/050645452 (Ghosh, Boyd, Saberi).

## Channels

| Channel | Result |
|---|---|
| arXiv API, queries 1–5 | queries 1, 2 and 4 failed in the first run (rate limit); query 4 succeeded on a second run the same day; queries 1 and 2 were replaced by hand searches (below) |
| OpenAlex (Crossref and Semantic Scholar fallbacks), queries 1–5 | relevant rows: the Research Square preprint and the Physical Review E record of Tovar et al. (below); the rest unrelated |
| Citing works of arXiv:2610.03627 | two: a bioRxiv preprint on vascular trees by three of the same authors (doi:10.64898/2026.09.29.755319; single-network shear-stress question, not the all-pairs problem) and version 1 of this preprint |
| Citing works of doi:10.1137/050645452 | many works on resistance distances, augmentation and robustness; none on concave costs or star optimality |
| Later works of H. Tovar | failed in the first run (rate limit); second run: a book chapter on network visualization, a bioRxiv preprint on gene-regulatory networks, and the journal version of arXiv:2610.03627 |
| Later works of A. Ghosh | failed (rate limit); not searched by hand |
| TheoremSearch (theorem statements) | Thomson's principle and related classical statements only; one query timed out in the first run and succeeded in the second |
| zbMATH Open | one unrelated hit (tropical Kirchhoff formula); one query failed in the first run (proxy error) and succeeded in the second |
| Zenodo (automated, and by hand by title and by relevance: "total effective resistance star optimal concave", "Kirchhoff index conductance budget", "resistance-optimal networks", "cost convexity resistance networks", "stars minimize total pairwise resistance") | no relevant record other than version 1 of this preprint; "Reproducibility materials for Greedy Kirchhoff-Index Augmentation" (doi:10.5281/zenodo.23017630) concerns edge augmentation |
| GitHub repositories, forks, pull requests, issues and code | the code repository of Tovar et al. (github.com/Danpc11/cost-convexity, last commit 2 December 2026, release v2.0.0 of 1 December 2026, no forks); repository searches for "resistance-optimal", "Kirchhoff index concave cost" and "total effective resistance star optimal" found nothing relevant; three repositories of machine-generated results returned by the Lean channel were searched for "resistance" and "Kirchhoff" and contain no statement on this problem |
| Crossref (title search) | the Physical Review E record doi:10.1103/dlx2-f1l4, created 22 December 2026 |

Hand searches of arXiv (24 December 2026, newest first): `all:"effective resistance" AND all:star AND all:optimal` (2 results: arXiv:2610.03627; arXiv:2606.18061, on principal minors of resistance matrices); `all:"Kirchhoff index" AND all:conductance` (6 results, all on augmentation, reconstruction or subdivision networks: 2612.23043, 2609.29790, 2605.24479, 2412.02315, 1609.04642, 1605.01091); `all:"total effective resistance" AND all:minimizing` (5 results: 2612.14559 and 2609.29790 on edge augmentation, 2407.11521, 2309.08271, 2302.06835); `abs:"Kirchhoff index" AND abs:concave` (0); `all:"sum of effective resistances" AND all:network AND all:optimal` (0); `all:"effective resistance" AND all:"power law" AND all:cost AND all:network` (1: arXiv:2610.03627). Author searches: au:Hernández-Lemus (newest: arXiv:2610.33250, vascular remodeling with one flow, not all pairs); au:Vázquez-Victorio and au:Tovar with "resistance" (only arXiv:2610.03627).

## Relevant works and verdicts

- Tovar, Vázquez-Victorio, Hernández-Lemus, Cervera, Pérez-Calixto, arXiv:2610.03627v1 (2 October 2026; only version on arXiv on 24 December 2026), read in full for version 1: star versus complete graph crossing, numerical multistart searches, the star found at twelve nodes for $\alpha\le0.55$, certification of global optimality stated as not available. No proof of optimality over all networks. Credited.
- Same authors, *Physical Review E*, accepted 22 December 2026, doi:10.1103/dlx2-f1l4: abstract read on the journal's accepted-paper page (full text not available to us). It reports that the switch between the star and sparse regular competitors is abrupt and occurs at an exponent that grows with size, and that explicit competitors show no tree can be optimal above 0.694 at the sizes evaluated. These are numerical findings and upper bounds on where trees can be optimal; they do not prove star optimality. Credited.
- Code github.com/Danpc11/cost-convexity, release v2.0.0: states that the star is the unique optimal spanning tree and gives the exponent at which a uniformly weighted competitor beats the star (for the six-node ring this is $\alpha_6$), as certified upper bounds; its README says looped and tree states below $\alpha=1$ are not certified global optima. Credited for the tree lemma and the crossing values.
- Version 1 of this preprint (doi:10.5281/zenodo.25234163): proves the statements for $\alpha\le1/2$. Version 2 extends it.

No statement of the lower bound for $1/2<\alpha\le\alpha_6$ (or $\le45/88$ for $n\le6$) was found. Absence of a match is provisional; this is not a claim of priority.

## Summary of the search for version 1 (15 December 2026)

Automated sweep over arXiv, OpenAlex (failed that day with rate limits; citing works taken from Semantic Scholar), TheoremSearch, zbMATH Open, Zenodo and GitHub, and about fifteen web searches in words (Kirchhoff index or total effective resistance with a concave or power cost, all-pairs demand, fixed-volume costs, A-optimal design, network coherence, multicommodity transport). Read: arXiv:2610.03627v1 in full; arXiv:0905.4947v1, arXiv:2201.00929v2, INRIA research report RR-5201 and arXiv:2505.24818v3 in part. Verdict then: the star value is computable from Tovar et al., Eqs. (9) and (11); its optimality over all networks was not proved there or elsewhere that we found.
