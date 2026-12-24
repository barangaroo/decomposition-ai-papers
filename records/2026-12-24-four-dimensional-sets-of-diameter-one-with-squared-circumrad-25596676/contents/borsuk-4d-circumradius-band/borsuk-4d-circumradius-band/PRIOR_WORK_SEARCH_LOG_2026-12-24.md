# Literature search log

Date: 24 December 2026. Object searched: partitions of sets of diameter one in four-dimensional Euclidean space into five sets of smaller diameter under conditions on the circumradius, in particular for squared circumradius between 0.3655 and 0.36635.

## Queries

1. Borsuk problem four dimensions five parts circumradius
2. five-part Borsuk partition squared circumradius
3. Borsuk number four dimensions
4. partition of a set of diameter one in R^4 into five sets of smaller diameter
5. Borsuk partition large circumradius contact points

Key papers whose citing works were listed: arXiv:2611.17375 (Chalmers), arXiv:2610.39078 (Arman, Bondarenko, Prymak, Radchenko).

## Channels

| Channel | Outcome |
|---|---|
| arXiv API, queries 1–5 | answered; no five-part result for general sets with squared circumradius below 0.36635 |
| OpenAlex with Semantic Scholar and Crossref fallback, queries 1–5 and citers of the two key papers | answered; relevant hits were Chalmers (preprint versions), Tolmachev, Bikeev (2023, circumradius and illumination); none in the range studied here |
| TheoremSearch, queries 1–5 | answered; no relevant theorem statement |
| zbMATH Open | four of five automated queries answered; one failed with HTTP 502 and was repeated by hand through the zbMATH API ("Borsuk four dimensions"): Chalmers, Arman–Bondarenko–Prymak, Tolmachev and older work on universal covers; nothing in the range studied here |
| Zenodo, queries 1–5, and the 25 newest records matching "Borsuk" | relevant records: Xiang, doi:10.5281/zenodo.25246007 (five parts for squared circumradius at most 0.30922 or at least 0.36635); Peng and Wu, doi:10.5281/zenodo.24895333 (version 3.0.0, large radius); Yu, doi:10.5281/zenodo.24773425 and 24700352 (five balls for squared circumradius at least 97/250 and 197/500); Yu, doi:10.5281/zenodo.25021397 (near-regular simplex); our earlier records doi:10.5281/zenodo.24829824 (small radius) and 25570324 (sets near a plane). None covers general sets with squared circumradius in [0.3655, 0.36635) |
| Hexagon repository (hexagonmath.org), searches "borsuk" and "circumradius" | eleven Borsuk records; the only four-dimensional circumradius result is Xiang 2612.02070v1 (14 December 2026, version 1 only), whose Proposition A.1 shows that his ordered rule cannot partition the full contact lens of one system at squared radius 0.3655 |
| GitHub repositories, forks and code (`gh search repos borsuk`, `gh search code` for the thresholds 0.3655, 731/2000, 7327/20000) | repositories xccElephant/borsuk-4d-bounds (Xiang's code, 14 December 2026), zxcipo753/borsuk4d-five-partition (Peng and Wu, version 3.1.0, 7 December 2026: r ≥ 0.373), LetianCheng-Math/borsuk-four-small-radius (Cheng, draft of 17 December 2026: r ≤ 0.30936); no code hits for the thresholds |
| Public notes Sager611/riemann, folder Borsuk, commit 3d5eabf4ce (23 December 2026) | read PROGRESS.md, TREE.md and dims/n4.md. They prove in Lean a five-part rule for four-contact configurations with r ≥ 0.365 (3 December 2026), record an audit of Xiang's paper (23 December 2026) and state the open window 0.30922 < r < 0.36635 after it; a note of 18 December 2026 treats one regular lens to depth 0.366373. No five-part statement for all sets with r in [0.3655, 0.36635) |
| Web search | the results were the papers and records above |

## Verdict

No earlier statement found of five pieces for all sets of diameter one in four dimensions with squared circumradius in [0.3655, 0.36635). The band [0.3655, 0.36635] lies inside the window that Xiang and the public notes list as open on 14–23 December 2026, and Xiang's Proposition A.1 shows that his rule alone does not reach 0.3655. A search that finds nothing does not show that a result is new; this is not a claim of priority.
