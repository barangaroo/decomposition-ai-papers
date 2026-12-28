# Every polyomino with at least three cells can be singled out by packing exactly two copies

Aditya Reddy Pullagurla (decomposition.ai), 26 December 2026, doi:10.5281/zenodo.25656794. Preprint, not peer reviewed.

A frame F (a connected polyomino) identifies a polyomino P at count t if P is the only polyomino, of any size, whose
maximum number of disjoint copies in F is t. The paper proves:

1. The possible counts are 1, 2, 3, ... for P with one or two cells and 2, 3, 4, ... for P with k >= 3 cells, always with
   a frame of at most 100 t k^2 cells.
2. For every k >= 253 there is a k-cell polyomino without holes whose least identifying area is between k^(3/2)/25 and
   500 k^(3/2).
3. For straight bars and alternating staircases the least area at count t >= 2 is max{kt, (k-1)(t+1)}.
4. For monotone paths with a palindromic turn word the least area over all counts is 3(k-1).

## Contents

- `paper/`: the paper (PDF and Markdown source) and the script that draws the figures (needs matplotlib; not needed for verification).
- `verify/`: the programs. Python 3.9 or later, standard library only.
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-26.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## How to verify

Run in `verify/`. Total time: under two minutes on an Apple Silicon Mac (single thread; about 40 seconds when observed, varying with machine load; exact times are in `logs/`).

| Command | Last line of output |
|---|---|
| `python3 check.py` | `CHECK OK: 16 listed frames, every shape packing twice fits inside its target, only the target packs exactly twice` |
| `python3 audit.py 7` | `AUDIT OK: all shapes through order 7, 187 further crosses with arms through length 5` |
| `python3 counts.py 8` | `COUNTS OK: all shapes through order 8 at count 4, 13 selected shapes at counts 3, 5 and 9` |
| `python3 bands.py` | `BANDS OK: 40 parameter pairs, every translated deletion present, no target rectangle` |
| `python3 paths.py` | `PATHS OK: 340 bar and staircase cases (k=3..12, t=2..18), 1020 palindromes (k=3..18), wrong middle letter rejected 1016 times` |
| `python3 stress.py` | `STRESS OK: 16 listed frames and 7 constructed frames searched again, Lemma 2 on 1949 shapes, all 1818 frames through area 9, constants on 40 pairs, 16 mutations rejected, 6 -O refusals` |

Only `check.py` is part of a proof (Lemma 6). The others test finite cases of statements that are proved on paper.

To write out a frame: `python3 construct.py '###/#.#/###' 5 > frame.csv` (rows separated by slashes, `#` marks a cell; 5 is the count).

## Licence

Text and figures: CC BY 4.0. Code: MIT (see `LICENSE`).

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.
