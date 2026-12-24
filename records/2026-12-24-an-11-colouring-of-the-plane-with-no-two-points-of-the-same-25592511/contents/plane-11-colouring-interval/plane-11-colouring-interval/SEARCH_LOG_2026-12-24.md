# Search for earlier work, 24 December 2026

Question searched: is there a known colouring of the plane with 10 or 11 colours in which no two points of the same colour are at a distance in [1, d], for some d > √3 ≈ 1.732051? More generally, any improvement after March 2023 on the lower bounds (colourings) in Table 1 of J. Parts, arXiv:2303.14722.

## Queries

1. coloring the plane forbidden distance interval
2. plane coloring no two points same color distance between 1 and d
3. 11 colors plane forbidden interval
4. chromatic number of the plane distance interval colours tiling
5. polychromatic number plane interval Voronoi tiling colouring / Voronoi tiling colouring of the plane separated same colour tiles

Source papers whose citing works and later works of the first author were listed: arXiv:2303.14722 (Parts), arXiv:2206.12635 (de Grey and Parts), arXiv:2201.04499 (Chybowska-Sokół, Junosza-Szaniawski and Węsek).

## Channels

| Channel | Result |
|---|---|
| arXiv API, queries 1–5 | no relevant new work. The sweep was run twice; in the first run two queries failed (rate limit), in the second one query failed (timeout); every query succeeded in at least one run except the Voronoi query, which was replaced by the hand searches below |
| OpenAlex (Crossref and Semantic Scholar fallbacks), queries and citing works | mostly unrelated rows (interval colouring of graphs, 2-distance colouring of plane graphs); relevant rows listed below. In the first run the citing-works lookup resolved to unrelated records; in the second run one query and the two author lookups failed (rate limit of all three services). Citing works and author lists were repeated by hand (below). The fallback citing list of arXiv:2303.14722 includes chapters of A. Soifer's 2024 book on colouring problems (Springer, doi:10.1007/978-1-0716-3597-1), a survey; the chapters are behind a login and were not checked |
| TheoremSearch (theorem statements) | Voronov, arXiv:2304.10163 (lower bound 7 for a forbidden interval); Dunkelman et al., arXiv:2008.03675 (a different normalisation by tile area; no 10- or 11-colour values for the interval problem) |
| zbMATH Open | no relevant hits |
| Zenodo, by title and by relevance ("forbidden distance interval", "plane coloring forbidden interval", "chromatic number of the plane interval", others) | no plane colouring with 10 or 11 colours; records found concern higher dimensions, a covering problem by convex sets of diameter one, partial colourings and unit-distance graphs |
| GitHub: repositories, code, issues, pull requests (including google-deepmind/formal-conjectures) | no colouring with 10 or 11 colours beyond √3; library summaries of Parts's paper and an unrelated two-distance project |
| Hexagon repository (hexagonmath.org), searches "forbidden distance", "coloring the plane", "colouring the plane", "chromatic number plane", "forbidden interval" | no record on this question |
| Web search (general engine) | Parts's paper, Chybowska-Sokół et al., Voronov, Sokolov and Voronov, Mundinger et al.; nothing beyond √3 for 10 or 11 colours |

Hand searches on 24 December 2026:

- arXiv listing by author and title: Parts's papers on arXiv are from October 2020, June 2022 and March 2023; the last, arXiv:2303.14722, has only version 1.
- arXiv abstracts: `Voronoi AND "chromatic number of the plane"` (0 results), `tiling AND "forbidden distance"` (0), `"colouring of the plane" AND interval` (0), `"coloring of the plane" AND interval` (1: arXiv:2304.10163).
- arXiv titles containing "forbidden distance": nine papers 2018–2026; the only ones on plane colourings with an interval are arXiv:2303.14722 and arXiv:2304.10163 (a lower bound for intervals of the form [1−ε, 1+ε]).
- OpenAlex citing works of arXiv:2303.14722 (three): arXiv:2304.10163 (Voronov), arXiv:2611.06269 (5-chromatic unit-distance graphs in disks), and a Zenodo record on covering the plane by convex sets of diameter at most one. None gives an 11-colouring.
- Sokolov and Voronov, arXiv:2502.01958 (map-type colourings): no colouring with 10 or 11 colours.
- Mundinger, Zimmer, Kiem, Spiegel and Pokutta, arXiv:2501.18527v3: colourings with at most 7 colours in the plane; no 10- or 11-colour results.
- Later works of K. Junosza-Szaniawski and J. Chybowska-Sokół found in the citing lists (online colouring of disk graphs, 2024): unrelated.

## Relevant works found and verdicts

- J. Parts, arXiv:2303.14722v1 (Geombinatorics 32(4), 2023): Table 1 gives √3 as the largest d with a known colouring for 10 and for 11 colours; Sections 3 and 6 report failed attempts to beat √3; Section 7 asks to break √3 for 10 and 11 colours or prove it impossible. Source of the question.
- J. Chybowska-Sokół, K. Junosza-Szaniawski, K. Węsek, arXiv:2201.04499v1 (Discrete Mathematics 346, 2023): Section 6 notes that no 10- or 11-colouring for b > √3 was known. Consistent with Parts.
- A. de Grey, J. Parts, arXiv:2206.12635v1 (read: Sections 1–3, Table 1): tilings in which all tiles are congruent hexagons and the colour classes are congruent to one another; best value they found for 11 colours 1.674155 (Table 1); they state that their search was not exhaustive. Below √3; cited as the baseline for congruent tiles.
- L. L. Ivanov, Electronic Notes in Discrete Mathematics 29 (2007) 159–162, doi:10.1016/j.endm.2007.07.026: credited by Chybowska-Sokół et al. (Figure 4, Table 2) with the 9-colouring by regular hexagons that gives √3. Publisher page not accessible (HTTP 403); cited as credited there.
- A. Soifer, 2024 survey book on colouring problems (Springer): appears among the citing records of Parts's paper; not checked (no access). This is a gap in the search.
- V. Voronov, arXiv:2304.10163; G. Sokolov, V. Voronov, arXiv:2502.01958; Mundinger et al., arXiv:2501.18527: lower bounds or other variants; no overlap.

No 11-colouring of the plane avoiding [1, d] with d > √3 was found among the works we could read. Absence of a match is provisional.
