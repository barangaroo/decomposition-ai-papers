# Every set of five cells in a 7 × 7 grid tiles the plane

Aditya Reddy Pullagurla (decomposition.ai), 27 December 2026, doi:10.5281/zenodo.25683891. Preprint, not peer reviewed.

Theorem. Every set X of five cells of a 7x7 grid tiles the plane by copies t + R X, where t is an integer vector and
R is one of the eight rotations and reflections of the square; the tiling can be taken periodic. The cells need not be
connected. The 1,906,884 five-element subsets of the grid form 73,413 classes, and `verify/tilings.txt` gives a
periodic tiling for one representative of each (computer-assisted).

The question whether every five-cell set tiles the plane, with the cells at arbitrary distances, and the version
without reflections are not decided here.

## Contents

- `paper/`: the paper (PDF and Markdown source) and the script that draws the figures (needs matplotlib; not needed for verification).
- `verify/tilings.txt`: the certificate, a header of comment lines and then one data line per class (format in its header and in Section 3.4 of the paper).
- `verify/`: the programs. Python 3.9 or later, standard library only; `torus.py` and `stress.py` also need a C++17 compiler (`c++`, `clang++` or `g++`, or set `CXX`).
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-27.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## How to verify

Run in `verify/`. Total time: under one minute on an Apple Silicon Mac (single thread; exact times are in `logs/`).

| Command | Last line of output |
|---|---|
| `python3 check.py` | `CHECK OK: 73413 classes covering all 1906884 five-cell subsets of the 7x7 grid, each listed tiling passes the coset test, largest index 60` |
| `python3 torus.py` | `TORUS OK: 73413 records, all 1906884 subsets congruent to a record, each torus covered exactly once (8559650 cells in total)` |
| `python3 stress.py` | `STRESS OK: Burnside count 73413, 6850 tilings rebuilt directly (4085 with a rescaled or rotated reduced shape, 1757025 torus cells), Lemma 2 against brute force on 300 random lattice draws, 39 mutations rejected, 4 -O refusals` |

`check.py` checks the classes and the coset test of Lemma 2 for every data line; with Lemmas 1 and 2 of the paper this proves
the theorem. `torus.py` checks every data line again without those lemmas, by covering a square torus with copies of the
original five cells. `stress.py` recounts the classes by Burnside's lemma, rebuilds a sample of 6850 tilings by a third
route in Python, runs the compiled torus check once on the whole file as a control, and rejects corrupted inputs.
The C++ program assumes `int` of at least 32 bits and `long long` of at least 64 bits, and uses `int_least64_t` for cell totals.

## Licence

Text, figures and data: CC BY 4.0. Code (`verify/`, `paper/figures/make_figures.py`, `paper/wrap_code.lua`): MIT (see `LICENSE`).

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.
