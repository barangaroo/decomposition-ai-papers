# Projective pseudoline arrangements whose projective arrangement graphs need four colours: infinitely many, and none with 7 to 11 pseudolines

Aditya Reddy Pullagurla (decomposition.ai), 28 December 2026, doi:10.5281/zenodo.25699696. Preprint, not peer reviewed.

The projective arrangement graph of a simple arrangement of n pseudolines in the projective plane has the
crossings as vertices, two crossings adjacent when cyclically consecutive along a pseudoline. Its proper
3-colourings are the antipodal 3-colourings of the corresponding great-pseudocircle arrangement. Chiu, Felsner,
Scheucher, Schröder, Steiner and Vogtenhuber conjectured that they exist for every n ≥ 7 (arXiv:2205.08181v1,
Conjecture 17(c); Roch's dissertation, Conjecture 3). Seamons (Zenodo, doi:10.5281/zenodo.22969049) refuted this
with n = 26. This archive contains:

- Theorem 3: for n ≡ 2 (mod 3), every simple projective arrangement with at least (n(n−1)−5)/3 triangles has a
  graph that needs 4 colours. For n ≡ 2 (mod 6) these are exactly the triangle-maximal arrangements.
- Corollary 4: counterexamples exist for every n = 24·2^t + 2 (Theorem 3 with Blanc's Corollary 5.0.13). Explicit arrangements for
  n = 26, 50, 98, 194 are included.
- Theorem 5: every simple projective arrangement of 7 to 11 pseudolines is 3-colourable. This was checked by
  two independent exhaustive programs. The n = 5 arrangement and two of the four n = 6 arrangements need 4 colours.

Theorem 3 and Corollary 4 are immediate consequences of Seamons' observation and of Blanc's Lemma 3.0.8 (the pentagon at equality) and Corollary 5.0.13 (existence for n = 24·2^t + 2) in arXiv:0801.2845v2.

## Contents

- `paper/`: the paper (PDF and Markdown source), the script that draws Figure 1 (needs matplotlib; not needed for verification) and a Pandoc filter.
- `verify/`: quick checks. Python 3.9 or later, standard library only. `words/` holds the explicit arrangements as wiring-diagram words.
- `enumeration/`: the two heavy exhaustive programs for n = 9, 10, 11 and their recorded outputs (see `enumeration/README.md`).
- `logs/`: output of the quick checks, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-28.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## How to verify

Run in `verify/`. Total time: under 60 seconds on an Apple Silicon Mac (single thread; observed times are in `logs/`).

| Command | Last line of output |
|---|---|
| `python3 witness26.py` | `WITNESS OK: 26 great circles, 2600 triple determinants nonzero (min 865000); both parametrisations give the same graph: 325 vertices, 650 edges, 215 edge-disjoint 3-cycles, remaining 5 edges a 5-cycle; alpha <= 108 < 325/3` |
| `python3 doubling.py` | `DOUBLING OK: rebuilt n = 26 (215 3-cycles), 50 (815 3-cycles), 98 (3167 3-cycles), 194 (12479 3-cycles); each word is a simple arrangement with a 5-cycle as the remaining edges; identical to the shipped words/` |
| `python3 recount.py` | `RECOUNT OK: n = 26, 50, 98, 194; in each, the 3-cycles are edge-disjoint, reach (n(n-1)-5)/3, and the remaining 5 edges form a 5-cycle` |
| `python3 small.py` | `SMALL OK: commutation classes 2, 8, 62, 908, 24698 and projective classes 1, 1, 4, 11, 135 for n = 4..8; non-3-colourable classes 0, 1, 2, 0, 0; for n = 6 they are the saturated arrangement (triangle graph cubic on 10 vertices with girth 5, i.e. the Petersen graph) and one whose graph has 7 3-cycles` |
| `python3 stress.py` | `STRESS OK: 86 of 86 attacks caught (Lemma 2 exhaustive on C5 and n=5; the even-leftover variant refuted on 56 wiring words (1 projective class) of 8 pseudolines with 16 triangles; 16 corrupted certificates and 5 perturbed witnesses rejected; 6 programs refuse -O)` |

The coordinates of the 26 great circles are those of Seamons' Table 1, which round straight-line data of Parpalak
and Utkin (arXiv:2604.22035). Theorem 5 for n = 9, 10, 11 relies on `enumeration/` (hours of computation; outputs
recorded), not on the quick checks.

## Licence

Text and figures: CC BY 4.0. Code (`verify/`, `enumeration/`, `paper/figures/make_figures.py`, `paper/wrap_code.lua`): MIT (see `LICENSE`).

Text and code were produced with substantial help from AI systems (Claude; the second enumeration program was written with Google Antigravity); the author directed the work.
