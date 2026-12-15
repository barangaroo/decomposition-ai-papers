# Explicit upper bounds for Borsuk numbers in dimension 6 and in dimensions 11 to 24 (version 2)

Start with `paper/borsuk-explicit-bounds-v2.pdf`. It states and proves:

| n | 6 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| b(n) <= | 28 | 551 | 1105 | 2137 | 4067 | 5671 | 7825 | 10650 | 14513 | 19528 | 26146 | 35020 | 46789 | 61475 | 80285 |
| previous: Tolmachev, arXiv:2611.16775 (n <= 18); Schramm's formula, as in arXiv:2011.06398 eq. (1) (n >= 19) | 31 | 625 | 1245 | 2313 | 4977 | 7745 | 13729 | 24337 | 48673 | 91921 | 122623 | 162890 | 215555 | 284255 | 373658 |

For n = 14..24 the same numbers bound the illumination number of convex bodies of constant width.
The paper also gives bounds for s-fold covers (s = 2, 3, 10, 100; n = 14..24) and a five-piece
statement for a class of sets in R^4 with approximate quarter-turn symmetry.

## Changes from version 1

**Corrections (values that went up).** Version 1's bounds at n = 22, 23 used the densities 27.8839
(Λ22*) and 15.3218 (Λ23*), which Dutour Sikirić–Schürmann–Vallentin list as an estimate by Smith; we
could not check that argument. Version 2 uses densities proved in the paper (projection lemma in Section 4.6: the lattice
A22*, Θ < 44.395, and the projection of the Leech lattice along a minimal vector, Θ < 22.074):

| bound | version 1 (withdrawn, except 201133 for s = 100, n = 23, which is kept) | version 2 |
|---|---|---|
| b(22) | 46542 | 46789 |
| b(23) | 61234 | 61475 |
| b_s(22), s = 2, 3, 10, 100 | 49173, 51297, 63100, 157186 | 49291, 51409, 63194, 157255 |
| b_s(23), s = 2, 3, 10, 100 | 64569, 67254, 82183, 201133 | 64644, 67321, 82218, 201133 |

All other values are unchanged. At n = 14, 15, 18 version 1's exact programs used the inputs 8.7751,
10.9116 (lattices whose proofs were not in the record) and 21.10. The last was not a valid ceiling at
all: it is below the exact density 21.840949 of A18*. Version 2:

* `certificates/illumination/certify.py` and `multifold.py` use at n = 14, 15, 18 the published
  densities of L14^c, L15^c and A18* (Dutour Sikirić, Schürmann, Vallentin, arXiv:math/0601084v4,
  Table 2), rounded up to 8.8253, 11.005, 21.841, and at n = 22, 23 the proved ceilings 44.395, 22.074 with
  new eps and z. All other inputs are those of version 1.
* The stated b(22), b(23) include the version-1 lens margin 103/100; the multifold rows at n = 22, 23
  are exact first-mode program values without it.
* Version 1 multiplied the lens bound by 103/100 so that both computations certified one shared
  number; with that factor, the published densities and the same parameters the budgets would be
  4068, 5672, 14520 (n = 14, 15, 18). Version 2 drops the factor: each computation uses its own rigorous lens bound and
  asserts that its budget is at most the stated value.
* `gate/cleanroom_illumination.py`: only the inputs at n = 14, 15, 18, 22, 23 and the claimed values
  at n = 22, 23 were changed, to the version-2 values; it was rerun (`gate/cleanroom_illumination_multi.out`). The version-1
  output with the earlier inputs is kept as `gate/cleanroom_illumination_multi_v1inputs.out`.
* The paper now proves how the certificate in `certificates/lattice16/` bounds the covering radius
  of L16,7(1/2) (lemma in Section 4.6).
* The programs `forward.py`, `simplex.py`, `replay.py`, `lattice_check.py` of version 1, which
  evaluated the earlier inputs, were removed. They remain in version 1 of the record.
* The comparison at n = 19 now uses Schramm's bound 91921 (below Tolmachev's 97345).

## How to verify

```
python3 verify/verify.py          # standard library only; 6.5 to 8.5 min on an Apple M5 Max laptop, Python 3.9
python3 verify/verify.py --quick  # skips the 16-dimensional lattice; about 50 s
```
Expected last line: `ALL CHECKS PASSED (... s)`. Every comparison is an `assert`; a failure exits
non-zero. The output of the run on the packaged files is `logs/verify.log`.

Budgets printed for n = 14..24 (each at most the stated value):
first computation 4065 5668 7821 10631 14502 19509 26127 35001 46771 61457 80268;
independent computation 4064 5667 7820 10625 14496 19502 26120 34994 46764 61450 80261.
At n = 22, 23 the stated 46789 and 61475 are the budgets with the version-1 lens margin 103/100;
they are at least the printed budgets.

Optional clean-room checks (written by a reviewer without reading the programs above) need
`mpmath` (and `numpy`, `scipy` for the numerical sanity checks):
```
python3 gate/cleanroom_b6.py
python3 gate/cleanroom_cones.py [--numeric]
python3 gate/cleanroom_illumination.py multi   # all eleven budgets and all 44 multifold entries, published densities
python3 gate/cleanroom_illumination.py lit     # published densities with a search over eps: n=14 4063, 15 5667, 16 7840, 18 14492
python3 gate/cleanroom_four.py
python3 gate/numeric_b6_sanity.py
```
Their outputs are in `gate/*.out`. `cleanroom_illumination.py` prints `OK` or `EXCEEDS` for each
value; it is a review program and does not exit non-zero on `EXCEEDS`. `gate/commands.log` lists
the version-1 review run; `logs/gate_v2.log` lists the version-2 runs.

## Contents

| Path | What it is |
|---|---|
| `paper/` | the note (`.tex`, `.pdf`) |
| `certificates/b6-sites27.json` | 27 integer sites in Z^5, cut trees and mu = 1569/20000 for b(6) <= 28 |
| `certificates/check_b6_sites27.py`, `replay_b6_sites27.py` | two checkers for b(6) (`replay_b6_sites29.py` supplies helper functions only) |
| `certificates/check_cones.py`, `replay_cones.py`, `check_hyperstar.py`, `replay_hyperstar.py`, `unified_cones.py`, `hyperstar-data.json` | spherical coverings for b(11), b(12), b(13) |
| `certificates/four_quarter_turn.py` | exact inequalities of the 4D proposition |
| `certificates/illumination/` | n = 14..24: `certify.py` (two modes) and `multifold.py` (two modes) |
| `certificates/lattice16/` | Delaunay certificate of the lattice L16,7(1/2) (Theta = 12.78002424...) and four checkers |
| `verify/verify.py` | runs all of the above and compares every printed number with the paper |
| `gate/` | clean-room review programs and their outputs |
| `logs/verify.log` | run of `verify/verify.py` in a fresh unzip of this package |
| `logs/lab_reruns/` | outputs of the original lab runs re-run during the version-1 review (historical) |

## Notes on provenance

* `certificates/illumination/certify.py` of version 2 is self-contained; its cap, lens and
  recurrence routines are copied from the version-1 programs (`simplex.py`, `replay.py`,
  `certify.py`).
* `logs/lab_reruns/` holds version-1 outputs, including runs with the earlier inputs. Its
  illumination table (4314, 5975, ...) and the value 4273 at n = 14 come from an earlier manuscript
  and are not claimed here.
* Text and code were produced with substantial help from AI systems (Google Gemini, Anthropic
  Claude, OpenAI ChatGPT); the author directed the work.

License: see `LICENSE` (CC BY 4.0 for text and data, MIT for code).
