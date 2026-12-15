# The six-ball puffed cube K_R in R^3 has illumination number 4

For R > 1 let K_R be the intersection of the six closed balls of radius R centred at
±(R−1)e_i, i = 1, 2, 3. This package contains a short note and an exact verifier for:

**Theorem.** For every R > 1, c(K_R) = 4. The directions (−1, 0, −1/2), (1, 0, −1/2), (0, −1, 1/2),
(0, 1, 1/2) illuminate K_R. The same holds for every intersection of the six balls B(−s·m·e_i, R)
with 0 < m < R. (The lower bound c ≥ 4 holds for every convex body in R^3.)

Start with `paper/illumination-3d-puffed-cube.pdf` (5 pages, the proof is in Section 2).

## Contents

| Path | What it is |
|---|---|
| `paper/` | the note (`.tex`, `.pdf`) |
| `data/certificate.json` | the body, the four directions as exact rationals, the 26 possible active sets and the number of polyhedral pieces for each (846 in total) |
| `tools/export_certificate.py` | writes `data/certificate.json` |
| `verify/verify.py` | **exact** verifier, standard library only (Fractions over Q): polynomial identities, 846 Fourier–Motzkin infeasibility checks, two negative controls, comparison with `data/certificate.json` |
| `verify/numeric_crosscheck.py` | floating-point sanity check, **not a proof**: 88,020 sampled boundary points for each of 9 values of R |
| `verify/geometry_numbers.py` | floating-point computation of the angles and diameters quoted in Section 4 of the note |
| `logs/` | outputs of the three scripts; `logs/rerun_from_zip/` is a run from a fresh unpacking of this archive; `logs/gate/` are the original runs by the referee who wrote the exact verifier |

## How to verify

```
python3 verify/verify.py              # exact; about 1 s
python3 verify/numeric_crosscheck.py  # floating point, sanity only; about 25 s
python3 verify/geometry_numbers.py    # floating point
```
No packages are needed (Python 3.8 or later). Expected last line of `verify/verify.py`:
`ALL CHECKS PASSED`. Its two negative controls each print one line `UNLIT PIECE FOUND ...`;
that is expected, and both controls must report `True` (rejected).

## Notes on the floating-point script

- The column `campaign a_R/(sqrt5 R)` in `logs/numeric_crosscheck.log` is a formula from an earlier
  internal draft. It is **not** the exact minimum illumination margin (at R = 2 the sampled worst
  margin is 0.184001 while the formula gives 0.161167). The note makes no claim about the margin.
- At R = 1000 the script reports one active-set mismatch. It is a point within 8.0e−6 of an edge,
  where the script's distance tolerance (1e−6) and coordinate tolerance (1e−5) disagree. The exact
  verifier does not use tolerances.

## What this does not show

- Nothing about the Hadwiger–Boltyanski conjecture in R^3 or its equality case c(K) = 8.
- For R < 1.6899 the result also follows from the standard regular-simplex argument; the part not
  covered by that argument is R ≥ 1.6899.
- For 1 < R ≤ 2, K_R / R is a ball-polyhedron B[X] with diam X ≤ 1, so this answers Problem 11.7 of
  Bezdek–Lángi–Naszódi–Papez (Discrete Comput. Geom. 38, 2007) for this one symmetric family only;
  the problem remains open.
- The proof has not been refereed by a specialist outside the lab.

## Licence

Programs: MIT. Paper and data: CC BY 4.0. See `LICENSE`.

Programs and text were produced with substantial help from AI assistants, including Claude (Anthropic);
the author directed the work.
