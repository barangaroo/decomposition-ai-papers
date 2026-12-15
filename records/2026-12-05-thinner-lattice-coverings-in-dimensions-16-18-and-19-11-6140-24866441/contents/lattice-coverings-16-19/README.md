# Thinner lattice coverings in dimensions 16, 18 and 19

Computer-assisted, preprint, not peer reviewed. Paper: `paper/lattice-coverings-16-19.pdf` (source `.md`).

L_{n,m}(c) is the lattice Z^n + Z(1/m)(1,...,1) with quadratic form |x|^2 + c (x_1 + ... + x_n)^2.

| n | lattice | det G | covering radius mu^2 | lambda_1^2 (kissing) | Theta |
|---|---|---|---|---|---|
| 16 | L_{16,6}(4/5) | 23/60 | 23/15 | 9/5 (32) | 11.614025653752594... |
| 18 | L_{18,7}(5/4) | 47/98 | 1042817071/610276576 | 2 (306) | 14.732715752775763... |
| 19 | L_{19,7}(1083/2500) | 23077/122500 | 1842624983/1071875000 | 3583/2500 (38) | 18.464913640694808... |

Best lattice coverings we found in the literature (Garber, arXiv:2611.28562v2, Table 1): A_16* 15.310927,
A_18* 21.840949, A_19^10 21.229200.

## Contents

- `certs/*.json.gz`: one certificate per lattice (Gram matrix; orbit representatives of the Delaunay
  polytopes with vertices, a triangulation, and for every facet a neighbouring orbit with a lattice isometry).
- `verify/gate_verify.py`, `verify/gate_verify_par.py`: verifier written from the data layout only. Checks the Gram
  identity with L_{n,m}(c), the covering argument (Lemma 1 of the paper), the empty deepest sphere (Lemma 2) and a
  rational enclosure of Theta. Exits nonzero on any error.
- `verify/verify_delaunay_2.py`, `verify/verify_delaunay_2_par.py`: separately written verifier (empty sphere for every
  orbit by exact Fincke-Pohst, oriented boundary of each triangulation, facet-neighbour isometries, reachability).
  Exits nonzero on any error.
- `verify/run_all.py`: runs both on each certificate and asserts the exact values in the table above.
- `verify/mutate.py`: mutation helper (deletes one simplex); see `logs/mutation_d19.log`.
- `logs/`: logs of the run from a fresh unzip of this archive.

The fields `claimed_metrics`, `baseline_to_beat` and `notes` inside the certificates are informal annotations from
when the certificates were built and are not used as evidence; for attributions of earlier values see Section 2 of the paper.

## How to verify

Python 3 standard library only; all checks that enter the proof use exact integer / Fraction arithmetic.

    gunzip -k certs/*.gz
    python3 -I verify/run_all.py 4 19 16 18

Expected last line: `ALL STATED VALUES CONFIRMED for n = [19, 16, 18]`, exit code 0. Wall times on an Apple M5 Max
(4 worker processes, heavily loaded shared machine): n = 19 about 34 min and n = 16 about 33 min for both verifiers
together (fresh unzip, `logs/run_all_partial.log`); n = 18 about 1.5 h (earlier run on the identical certificate,
`logs/earlier_*_d18.log`; the fresh-unzip run for n = 18 had not finished when the archive was assembled). Uncompressed, the certificates take about 1 GB (d18: 641 MB).

## Licence

Text: CC BY 4.0. Code and data: MIT. See `LICENSE`.
