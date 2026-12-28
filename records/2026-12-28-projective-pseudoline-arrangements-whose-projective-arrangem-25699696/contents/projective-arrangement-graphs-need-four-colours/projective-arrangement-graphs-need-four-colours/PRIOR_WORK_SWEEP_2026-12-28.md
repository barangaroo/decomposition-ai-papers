# Literature search, 28 December 2026

Question: is every projective arrangement graph of a simple arrangement of n >= 7 pseudolines 3-colourable
(equivalently, does every simple arrangement of n >= 7 great-pseudocircles have an antipodal 3-colouring;
Chiu, Felsner, Scheucher, Schröder, Steiner, Vogtenhuber, arXiv:2205.08181v1, Conjecture 17(c); Roch,
dissertation, TU Berlin 2026, doi:10.14279/depositonce-25298, Conjecture 3)?

## Channels and queries
Automated sweep (28 December 2026): arXiv, OpenAlex (with Semantic Scholar and Crossref fallbacks), TheoremSearch,
zbMATH Open, Zenodo, DataCite (figshare and other repositories), GitHub code, issues and pull requests, and the
web. Queries:
- "antipodal 3-coloring great-pseudocircle arrangement"
- "projective arrangement graph 3-colorable pseudolines"
- "chromatic number arrangement graph great circles three colorable"
- "Felsner Hurtado Noy Streinu conjecture 3-colorable great circles"
- "coloring projective pseudoline arrangement crossings 4-regular"
- Works citing arXiv:2205.08181, doi:10.1016/j.ejc.2023.103839, doi:10.1016/j.dam.2006.04.006 and arXiv:2402.12564.

Manual searches the same day: web search, Semantic Scholar citation lists of arXiv:2205.08181 (6 citing records) and
of doi:10.1016/j.dam.2006.04.006 (25 citing records), arXiv full-text listing searches, and the Zenodo record pages.

## Relevant findings
- J. W. G. Seamons, Zenodo, 2026-09-26, doi:10.5281/zenodo.22969049 (version 1 only): refutes the conjecture with
  26 great circles (215 triangles plus one pentagon; alpha <= 108). One example; no claim about other n. This record
  was found by web search; the automated Zenodo channel did not return it.
- Chiu et al., arXiv:2205.08181v1: Lemma 5 (triangles and one pentagon in one face class of a 4-regular planar graph
  give alpha < |V|/3); Theorem 2 (triangle-saturated great-pseudocircle arrangements are 3-colourable, via a cubic
  premedial graph); conjectures based on experiments with small arrangements (range not stated).
- J. Blanc, arXiv:0801.2845v2: Theorem 2 (maximum number of triangles in projective arrangements by n mod 6),
  Lemma 3.0.8 (n = 2 mod 6: equality forces five unused segments bounding a pentagon), Lemma 4.0.9 and Corollary
  4.0.10 (doubling), Corollary 5.0.13 (bound reached for n = 24*2^t+2), Theorem 3 (not reached for n = 8, 14, 20; 12
  not saturated). No colourings.
- R. Parpalak and D. Utkin, arXiv:2604.22035 and arXiv:2607.29236 with their code and data repository: straight-line
  triangle-maximal series, enumeration of triangle-maximal arrangements (2324 projective classes for 26 pseudolines
  with a pentagon), first-hit examples up to 80 pseudolines. No colourings.
- I. Cahit, arXiv:math/0408363 (2004): claims every great-circle arrangement graph is 3-colourable (ordinary, not
  antipodal); later literature (Chiu et al.) treats the great-circle conjecture as open. Not about antipodal colourings.
- Citing works of the above found by the automated channels (sweeping non-piercing curves, Koester graphs, colouring
  problems on pseudoline arrangements, pseudoline arrangement graphs and eccentricities, unavoidable arrangements of
  pseudocircles, long dual paths, coloring and guarding arrangements): read by title and abstract; none treats the
  antipodal or projective 3-colouring question.

## Verdict
The conjecture was refuted by Seamons. Not found anywhere: the statement that every triangle-maximal arrangement
with n = 2 mod 6 is a counterexample, the infinite family n = 24*2^t+2, and an exhaustive verification with an
explicit range (7 <= n <= 11). These are short consequences of Seamons and Blanc (the first two) or a computation
(the third); no priority is claimed.
