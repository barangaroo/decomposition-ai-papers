# Infinitely many line arrangements whose arrangement graphs have odd chromatic number three

Aditya Reddy Pullagurla (decomposition.ai), 28 December 2026, doi:10.5281/zenodo.25692736. Preprint, not peer reviewed.

Theorem. For every integer t ≥ 1, replace each side line <x, e(θ_k)> = 1 of a regular (6t+3)-gon circumscribed
about the unit circle by the lines <x, e(θ_k)> = 1 + ε and <x, e(θ_k − δ)> = 1 − ε, with 0 < δ ≪ ε small and the
same turn −δ for every side (the twin lines then cross beyond all other crossings). The result is a simple arrangement of 12t+6 straight lines, and its arrangement
graph (crossings as vertices, adjacent when consecutive along a line) has odd chromatic number 3: it has a
proper 3-colouring in which every vertex sees some colour an odd number of times, and none with fewer colours.
This answers the second part of Conjecture 4 in S. M. Roch's dissertation (TU Berlin, 2026). The paper also shows
that simple projective arrangements of 4 or 5 pseudolines need five colours, and that the projective arrangement
graph of a simple arrangement of n ≥ 4 pseudolines cannot have odd chromatic number 3 when n ≡ 2 or 3 (mod 4).

## Contents

- `paper/`: the paper (PDF and Markdown source), the script that draws Figure 1 (needs matplotlib; not needed for verification) and a Pandoc filter.
- `verify/`: the programs. Python 3.9 or later, standard library only.
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-27.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## How to verify

Run in `verify/`. Total time: under 30 seconds on an Apple Silicon Mac (single thread; observed times are in `logs/`).

| Command | Last line of output |
|---|---|
| `python3 check.py` | `CHECK OK: word graph = Lemma 4 graph for t = 1..12; odd 3-colouring for t = 1..30 (up to 66795 vertices); 63 classes, the same map for t = 2..30 and on the bands of t = 1; Table 3 (typed and printed) matches all 21 rows` |
| `python3 geometry.py` | `GEOMETRY OK: the straight lines realize the order of Lemma 4 for m = 3, 9, 15, 21, 27, 33; smallest gap between consecutive crossings 1.84e-07; with the turn of L_0^1 reversed (m = 9) the crossing of L_0^0 and L_5^0 lies on two triangles` |
| `python3 small.py` | `SMALL OK: all 16 reduced words for n = 4 and all 768 for n = 5 give projective odd chromatic number 5 and Euclidean odd chromatic number 4; the doubled triangle (n = 6) has odd chromatic number 3` |
| `python3 stress.py` | `STRESS OK: criterion route agrees for t = 1..10; 171 mutations rejected; Proposition 3 holds for all 24 odd 3-colourings found on 47 distinct labelled 4-regular circulant graphs; 5 -O refusals` |

`check.py` checks the word against Lemma 4 for t ≤ 12. It checks the colouring for t ≤ 30, and the class table behind the proof's reduction to finitely many cases. The general case (all t) rests on Lemma 4 and the band argument, which are proved in the paper. `geometry.py` confirms Lemma 4 numerically (not certified) for straight lines with m = 3, 9, 15, 21, 27, 33, and shows that reversing the turn of one twin line creates two triangles at one crossing. `small.py` checks Proposition 2 exhaustively. `stress.py` checks Theorem 1 by a second route for t ≤ 10 and rejects corrupted inputs.

## Licence

Text and figures: CC BY 4.0. Code (`verify/`, `paper/figures/make_figures.py`, `paper/wrap_code.lua`): MIT (see `LICENSE`).

The construction and its colouring rule were found by Google Antigravity during a search directed by the author. Text, proofs and code were produced with substantial help from AI systems; the author directed the work.
