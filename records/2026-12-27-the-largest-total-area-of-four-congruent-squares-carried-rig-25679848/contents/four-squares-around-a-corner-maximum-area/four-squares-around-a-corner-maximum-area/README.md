# The largest total area of four congruent squares carried rigidly around a corner

Aditya Reddy Pullagurla (decomposition.ai), 27 December 2026, doi:10.5281/zenodo.25679848. Preprint, not peer reviewed.

Four congruent closed squares with pairwise disjoint interiors, held in some fixed arrangement, can be carried as one rigid
assembly around the corner of an L-shaped corridor of unit width only if their total area is at most (3+2*sqrt(2))/4 = 1.4571...
A staircase of four parallel squares attains this value (it is an optimal arrangement; we do not claim it is the only one). Equivalently, four unit squares in some fixed arrangement can turn the corner of a corridor of
width w if and only if w >= 4(sqrt(2)-1). The question was posed by M. Jaccon on MathOverflow (question 518136), who asked about three squares; the
question also pictures a four-square arrangement and describes it as conjectured optimal; Z. He proved
the case of three squares.

## Contents

- `paper/`: the paper (PDF and Markdown source) and the script that draws the figures (needs matplotlib; not needed for verification).
- `verify/`: the programs. Python 3.9 or later, standard library only, exact arithmetic.
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-27.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## How to verify

Run in `verify/`. Total time: under ten seconds on an Apple Silicon Mac (single thread; exact times are in `logs/`).

| Command | Last line of output |
|---|---|
| `python3 interpolate.py` | `INTERPOLATE OK: 1066 coefficients in Z[sqrt2], none negative, positive counts as in Table 3 for both cuts and both motion polynomials` |
| `python3 expand.py` | `EXPAND OK: direct expansion, every coefficient positive or zero, counts as in Table 3 for both cuts, 6 auxiliary inequalities and 1 identity` |
| `python3 constants.py` | `CONSTANTS OK: 12 exact facts about W = 4(sqrt2-1) and d = W-1` |
| `python3 motion.py` | `MOTION OK: staircase fits the corridor of width 4(sqrt2-1) at 2002 exact angles including pi/4 (equality there, witness (0,1/2)); area 4/W^2 = (3+2sqrt2)/4` |
| `python3 stress.py` | `STRESS OK: routes agree on 1066 coefficients, (1) at 2312 exact evaluations, 208 point constructions, 169 angle pairs, 12 mutations rejected, 6 -O refusals` |

`interpolate.py` and `expand.py` are two independent certificates of the polynomial inequalities (Lemmas 4 and 8 of the paper);
these are the only parts of the proof that rest on code. `constants.py` checks the numerical facts used in the proof.
`motion.py` and `stress.py` test the statements proved on paper at finitely many exact points and reject corrupted inputs.
`qsqrt2.py` is a helper module (exact arithmetic in Q(sqrt 2)).

## Licence

Text and figures: CC BY 4.0. Code (`verify/`, `paper/figures/make_figures.py`, `paper/wrap_code.lua`): MIT (see `LICENSE`).

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.
