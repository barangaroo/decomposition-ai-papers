# Sublattice colourings of the Leech and E8 Voronoi cells avoiding one distance: verification files

Companion archive to the preprint `paper/leech-e8-cell-colourings.pdf` (not peer reviewed) by
Aditya Reddy Pullagurla, ORCID 0009-0005-2870-4637.

## What the paper proves
* Theorem 1: a coset colouring of the open Voronoi cells of the Leech lattice (resp. E8) by a
  full-rank sublattice that avoids some positive distance has index at least 7^12 (resp. 7^4);
  equality holds for the Eisenstein sublattice.
* Theorem 2: arbitrary colourings of the open cells that avoid the cell diameter 2R need at least
  7^12 colours on the Leech lattice; the E8 case (2401) is an earlier record, doi:10.5281/zenodo.24561586.
* Theorems 3 and 4: with exactly 7^{n/2} colours an avoided interval [2R, d] has d <= 2R sqrt(7/6);
  for coset colourings of index 7^{n/2} the avoided set is exactly [2R, g] with g <= 2R sqrt(7/6).
* Proposition 5: chi(R^29) <= 3125 * 7^12 = 43,254,022,503,125.

The proofs are complete in the paper. The scripts recheck the finite inequalities only.

## How to verify
    python3 verify/run_all.py

Python 3 standard library only (tested with Python 3.9). Do not use `python3 -O`: the checks are
assertions, and the scripts refuse to run with assertions disabled. Expected final line:
`ALL VERIFIERS EXITED 0`; the runner exits with code 1 if any script fails.

| script | checks | runtime (Apple laptop, 1 thread) |
|---|---|---|
| verify/check_shells.py | short-shell scalar products, exceptional witnesses, terminal shells (integer Gram data); rejects a perturbed witness | < 1 s |
| verify/verify_gram.py | written separately: all admissible integer Gram matrices of 2-3 vectors (positive semidefinite, no nonzero combination with coefficients in [-3,3] below the lattice minimum); Lemmas 3.1(b), 3.2, 3.3, 4.1, 5.1 and the numeric steps of Theorem 4; mutation test | < 1 s |
| verify/verify_r29.py | exact vertex enumeration giving diam V(B5) <= 3/2, shortest vector of B5, a sample of the separation bound for 5B5, the budget 6/7 + 9/64 = 447/448, the value 3125*7^12; mutation test (4B5 fails) | about 45 s |
| verify/verify_e8_explicit.py | all 199,920 nonzero E8 vectors of norm <= 14; Lemma 4.1 against all 240 roots with exact ranks; Lemma 5.1 for all 82,560 vectors of norm 14; mutation test | about 3 min |

All arithmetic is integer or `fractions.Fraction`. Every verdict line is printed after the
assertions it reports on; nothing is read from saved files.

Not checked by the scripts: the continuum overlap arguments, the sphere-packing theorems
(Viazovska; Cohn, Kumar, Miller, Radchenko and Viazovska), the Leech lattice itself, and the width
sqrt(7/6) of the Eisenstein colourings (Ivanov and Glushkova, arXiv:2609.20436v1, Cor. 4.5).

Logs of a run from a fresh unzip of this archive are in `logs/`.

## Licence
Text CC BY 4.0, code MIT (see LICENSE).
