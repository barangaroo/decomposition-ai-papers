# Prior-work search for Version 2 (rate results), 2026-12-24

The search for Version 1 (Theorems 1–2, Corollary 3) is in `PRIOR_WORK_SWEEP_2026-12-15.md`. This log covers the statements added in Version 2: Theorems 11 and 14, Corollaries 12 and 13, Proposition 17 and Lemmas 15–22.

## Queries

Automated sweep, 2026-12-24, over arXiv, OpenAlex (with Semantic Scholar and Crossref fallbacks), TheoremSearch (theorem statements), zbMATH Open, Zenodo and GitHub (repositories, forks, code, issues and pull requests):

- dense forest visibility rate prescribed radii
- dense forest visibility lower bound thin shells
- uniformly discrete dense forest logarithmic visibility
- dense forest radial multiset
- sharp visibility function dense forest boxes of small volume
- Danzer set hitting boxes volume log width
- point set hitting every box of volume log(1/w)
- spiral set visibility rate

Citing works and later works of the first author were requested for: Adiceam–Tsokanos (arXiv:2111.01843), Alon (doi:10.1017/S0963548317000505), Kashkan (arXiv:2407.01633), Tevet (arXiv:2506.22863).

Searches by hand on the same day:

- arXiv API: `"dense forest(s)"` (all fields, newest first); forest AND visibility in mathematics categories; Danzer in mathematics categories; spiral AND Delone; visibility AND spiral AND forest; uniformly discrete AND visibility.
- Zenodo (relevance ranking): "dense forest" visibility; dense forests Danzer; spiral dense forest; visibility rate forest uniformly discrete.
- GitHub: repositories for "dense-forests", "spiral dense forest", "danzer forest lean"; forks of github.com/CoolRmal/dense-forests; issues and pull requests of google-deepmind/formal-conjectures for "dense forest" and "Danzer".
- Citing works (OpenAlex via a reference-lookup service): Kashkan, Mathematika 2025 (doi:10.1112/mtk.70013); Adiceam–Tsokanos 2022 (doi:10.2140/moscow.2022.11.149). Semantic Scholar citers of Alon 2018.

## Channels that failed

- arXiv API for four of the eight automated queries (HTTP 429 or time-out); the by-hand arXiv queries above replaced them.
- Later works of the first authors of arXiv:2407.01633 and arXiv:2506.22863 (HTTP 429). The anonymous OpenAlex budget was exhausted later in the day, and Semantic Scholar returned HTTP 429 for most citation lists; citing works of Kashkan's and of Adiceam–Tsokanos's papers were obtained through the reference-lookup service instead.

## Relevant hits and verdicts

| Work | What it states | Bearing on Version 2 |
|---|---|---|
| github.com/CoolRmal/dense-forests (commit 5e92974, 2026-12-07; no later commits on 2026-12-24; no forks) | A uniformly discrete set with counts in all boxes of volume at least C log(2+1/w), visibility O(ε^(1−d) log(2/ε)); a uniformly discrete spiral set with the same visibility | The spiral case of Corollary 12(a) is contained in it (credited). The coarse construction of Proposition 17 has an analogue there for a fixed start (credited). No statement about prescribed radii other than n^(1/d), resolution of shell counts, or lower bounds. |
| Kashkan, arXiv:2407.01633v3, Thm 1.1 | A dense forest (not uniformly discrete) with V(ε) = O(ε^(1−d) log(1/ε)) | Different question; cited in Table 1 since Version 1. |
| Kashkan, PhD thesis (Toronto, 2025) | Asks for uniform separation with logarithmic visibility | Cited since Version 1. |
| Tsokanos, arXiv:2111.02773v1 | Deterministic dense forests with visibility slightly above ε^(1−d) log(1/ε) (statement as displayed by the theorem-search service; paper not reread for Version 2) | No prescribed radii, no lower bounds; not relevant to the new statements. |
| Adiceam–Solomon–Weiss, arXiv:1907.03501v2 | Unions of lattices and cut-and-project sets as dense forests, with visibility bounds | Not relevant to the new statements. |
| Adiceam–Tsokanos, Higher dimensional spiral Delone sets (2022) | Delone property of spiral sets | Not about visibility rates. |
| Dettmann–Georgiou, Sunflower hard disk graphs (2023); Sushida–Yamagishi, arXiv:2612.03388 | Spiral lattices in physics and geometry | Not relevant. |
| google-deepmind/formal-conjectures PR 11213 (open, 2026-12-22) | Formalisation of Danzer's problem | Not about visibility rates or radii. |
| Version 1 of this record (doi:10.5281/zenodo.25229758) | Theorems 1–2 | Our own earlier version. |

All other hits were unrelated (forestry, remote sensing, robotics, graph visibility).

## Verdict

We found no earlier statement relating the resolution of shell counts of a radial multiset to the visibility rate of a set with those radii, and no earlier lower-bound construction of this kind. The logarithmic visibility of a uniformly discrete spiral set (a special case of Corollary 12(a)) was stated earlier in the repository above and is credited. This is not a claim of priority.
